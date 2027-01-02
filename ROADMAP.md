# Roadmap

What is open, in the order that seems right. What was done is in the history, and what went
wrong in [`SOUNDNESS.md`](SOUNDNESS.md).

Each item says how to see that it is done.

## Where it stands

`cargo verif --all-functions` on 22 published crates that everybody knows, among them `base64`,
`heapless`, `httparse`, `memchr`, `semver` and `smallvec`, without a contract added to any:

| | functions |
| --- | --- |
| proved to be free of panics | 1862 |
| an input that panics, for a function that says nothing of it | 780 |
| not decided | 835 |

So about half of what such crates have is proved, and three of four are decided. A generic function
that is run for several types counts once for each. Most of the rest needs a method of a type
parameter, a pointer that came from elsewhere, or which elements of an array were written. The
reasons in the reports decide the order below.

On the 40 functions of [the comparison](docs/comparison.md), which have only what is modelled,
everything is decided. The gap is in what can be read and not in what can be proved.

## Reach

1. **What an `invariant` over a struct can say**: where a raw pointer in it leads, which `valid(p,
   n)` says of one function now. *Done when* `httparse`'s cursor and `fixedbitset`'s blocks are
   decided. Behind that: `valid` of a pointer that is found behind another one, and of one that is
   passed to a function without a body.

   And more of [what is found](docs/mir.md#where-none-is-written) without one: for `arrayvec`,
   `heapless` and `smallvec` nothing is yet, as each has a function that is not understood and could
   break it. In the way are a `Drain` that has a raw pointer to what it empties, a loop that writes
   to `spare` room through a pointer, a length of a type that is a parameter, and a clause about a
   field of a field. Where only a few functions are not understood, the report could say which
   clause the others keep. *Done when* `ArrayVec::push` is verified with nothing written.
2. **What the traits of the library promise of a type parameter**: that `cmp` is an order and `eq`
   goes with it, that `next` of an `ExactSizeIterator` comes as often as `len` says. Today a method
   of [code that the caller brings](docs/mir.md#code-that-the-caller-brings) can give anything, and
   a function that needs more is `incomplete`. With it, a function that is given and passed on to an
   iterator: `xs.iter().any(f)`.
3. **More of a type parameter with [few types](docs/mir.md#a-type-parameter-with-few-types).** A
   private trait with an `impl` for whatever has another one.
   *Done when* `heapless::Vec::push` is decided.
4. **Time that grows with the length of a function, and no faster.** That is so of checks in a row,
   which mostly follow from what the function requires and what was tested last. Where a question
   needs arithmetic with more than that, the path that leads to it is still read from the start,
   and a loop brings many of those: 64 loops in a row take 0.4 seconds, and 128 of them 1.5. *Done
   when* twice as many take twice as long.
5. **More of texts.** What a format with a width writes, and `{:?}` of a text or a list, a `Debug`
   that somebody wrote for what is in an `Option` or a list, what is printed as a `Box<dyn
   Display>`, `to_uppercase`, a `split` by a text that is not a constant, `collect` of characters
   into a `String`, and that a number of more than 8 bits comes back from its text:
   `x.to_string().parse() == Ok(x)`. *Done when* `percent-encoding` and `semver` are decided.
6. **More of [cells](docs/mir.md#cell-and-refcell) and of [`Rc`](docs/mir.md#rc-arc-and-weak).**
   Cells in a slice, a `Vec` or a `static`, a clone of a `Vec` of them, `Cell::from_mut`,
   `UnsafeCell::get` and `OnceCell`. The same goes for an atomic in a slice that a function has a
   `&mut` to. In a loop that writes in one cell of two that can be one, what is in the other is not
   found out, and neither is what has been pushed so far on a `Vec` in a `RefCell`. A raw pointer
   into a cell that the function made is not followed. That a private `RefCell` is not borrowed
   between two calls is an invariant that nobody finds yet, and one that nobody can write. Of `Rc`
   there are left a loop that drops those in a `Vec` of any length, recursion over a list of them,
   which goes as deep as the limit, a pointer into one, and what goes wrong only when two nodes of
   one list are the same: that is found, and then `incomplete`, since what follows of it for the
   rest of the list is not said. Neither is it known, after other code ran, that there are still as
   many `Rc`s as the function has itself.
7. **What a sort leaves as it was**: that each element is there as often as before, so that a sum or
   a count stays the same, and that a stable one keeps the order of equal ones. With it, `dedup`,
   which has no model, a closure for a sort or a search that calls what the caller brings
   (`xs.sort_by_key(|x| f(x))`), and the `sum` of a `[T]`.
8. **More of lists and trees**, by loops and by [functions that call
   themselves](docs/mir.md#recursion). Their size has no name, so `--linear` finds no bound over one
   and a contract cannot say how many are in it. What an iterator gives is not known where its
   closure calls the function that it is in (`kids.iter().map(|k| k.size()).sum()`). A `&mut dyn
   FnMut` cannot be handed on, and two functions that call each other have no `decreases` for both.
9. **What threads and interrupt handlers agree on**, for firmware: that an atomic only grows, or
   that a `static` is only used in a critical section. Today an atomic can have any value each
   time.
10. **More of floating point.** `mul_add`, which rounds once, the sum of any number of them, and
    `sin` and the like as numbers in a range that holds on every platform.
11. **More words in a contract**: `then` of an `Ordering`, `u32::from_le_bytes`, and the operators
    and `default` of a type of the crate.
12. **Running time of what is in a sequence**: `v.iter().map(|x| x.len()).sum()` as a size, for a
    function that goes over all the elements of all the elements, and a bound with a logarithm.
    *Done when* `--linear` finds one for a `&[Vec<u8>]`, and `steps: 2 * s.len().ilog2()` is
    decided for a binary search.
13. **More invariants, guessed.** What the contract says of all elements is guessed of those that a
    loop is done with, and what it says of `n` of the rounds that there were. Open is what it does
    not say: that all are zero, where only their order is promised, or that what is in front of `i`
    is less than what is behind, for a sort. So are a slice that gets shorter at both ends, a clause
    that has no value for some number of rounds, as `n * (n - 1) / 2` has none for none, the sum of
    `i * i` over `1..=n`, for which the time runs out where a `while` is proved, the loops of a
    function that is called, and a fact with an `or`: that nothing changed yet or `x` is one of the
    elements. *Done when* an insertion sort is proved with nothing written in it. Of loops over
    iterators, those are open that go over a `zip` or a `skip` of a `filter` whose closure can be
    noticed, that take a `map` with such a closure from behind, that go in steps and divide by the
    step, that step through what they were given as a `StepBy`, and that take items from an iterator
    whose closure changes what it has captured by `move`. And nobody guesses what a function gives:
    that a caller of [many large ones](docs/mir.md#a-function-that-calls-many-others) may count on
    more than that they return, an `ensures` has to say. *Done when* `parse_duration` of `humantime`
    is decided, which divides by what a helper gives and never is 0.
14. **The rest of what a macro can make**: a `$p:pat` or `$s:stmt`, a macro that is called by a
    path, and one that is defined in a body. A contract on one of those is reported as not checked,
    and so is one over a loop of a macro that names a variable of which there are two. Closures that
    a repetition in a macro writes into one function print alike in the MIR, and a function that
    calls one is `incomplete`.
15. **Vectors of floating point, of 512 bits and of other processors.** AVX2 and what is below it
    are there for whole numbers. `_mm_add_ps` and the like are the operations of a `f32` four times,
    and the ones for NEON are those for x86 with other names. *Done when* the searches of `memchr`
    are decided on ARM as they are on x86.

16. **More of values that `unsafe` code moves.** A loop that takes one element after the other out
    of a `ManuallyDrop<Vec<T>>`, or out of a `Vec` whose length was set to 0, for which it would
    have to be known that all in front of `i` are gone and none behind it. The first of two `Vec`s,
    once `ptr::read` made the second one of it. A `ptr::copy` of many boxes, a sort of a part of a
    slice, a copy of an `Rc` or of a cell of which one is forgotten, `mem::take` of an `Option` that
    was copied, and a struct whose invariant says of a row and of one of its elements that they are
    `written`. Clones of a `Vec<T>`, an array or an `Option<T>` of which there is a copy, with `T:
    Clone`. Of a reference that is made of a raw pointer in one round of a loop and used in a later
    one, only that it leads to something which nobody freed or moved in between. *Done when* an
    `into_iter` that somebody wrote for their own `Vec<T>` is proved.
17. **More of a [workspace](docs/mir.md#several-crates).** Where a crate gives a trait of the library
    another name, near its root, rustc prints every use of the trait by that name in the crates that
    are built with it, and nothing is known of it there, though the `pub use` is read. A crate with
    an item that is called like another crate is left out as a whole, and only the paths that could
    be of both would have to be. What a crate that is not of the workspace does is never read, but
    its source is there too.
18. **A method by the path of its trait.** A contract can say `s.t()`, but not `Tr::t(s)` or
    `<S as Tr>::t(s)`, which is what Rust has for where `t` can be of two.
19. **More of [tables](docs/mir.md#hashmap-btreemap-and-the-sets-of-both).** That what was put in a
    `HashMap` is there afterwards, and how many are in it. To go over one, `collect` and `extend`
    into one, a clone, `map[key]`, `range`, `and_modify`, a `match` on an `Entry`, and a key or a
    value with an `Ord` or a `Drop` of the crate. Then to take a lock, `set` and `get_or_init` of a
    `OnceLock` and a `LazyLock`: who has the lock already waits for ever, so what is missing is that
    nobody here has it. *Done when* a table that interns names is decided.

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
- **Threads in general**, and a logic for the ownership of memory. Item 9 has the part that
  firmware needs.
- **Qualification.** [What is there](docs/qualification.md) helps whoever wants to begin, and the
  rest is not something that a project can do for itself.
