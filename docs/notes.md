# What was learnt the hard way

Part of the [`verif` README](../README.md). Each of these cost a wrong answer or a lost day. The
wrong answers themselves are in [`SOUNDNESS.md`](../SOUNDNESS.md).

## How a proof comes out false

**The path was empty.** `false => anything` is true. A precondition that nothing satisfies, an
`assume` that cannot hold, a callee that never returns, a bound that a number of this width cannot
reach: behind each of them everything is proved. So what is assumed is asked for an input first,
and a report says when there is none.

**Something was dropped without a word.** A buffer that was full, a write to a place that was not
understood, a clause with a typo, a contract whose function was not found. Each time what was left
looked complete. A count that stops at a limit is no count: the type has to say that it stopped.
A clause that cannot be read is an error, however small it is.

**A name stood for the wrong thing.** Two functions called `f` in two modules, a trait method
beside one of the type, a constant inside another function, a crate's own `Vec`, `Range` or
`wrapping_add`. A name is matched by its whole path, and two candidates are a refusal. What the
crate declares comes before what is known of the standard library. Where rustc prints two things
alike, the crate is refused: a type of its own called `u8`, or a module `u8` with a `MAX`, which
prints like 255 does.

**A number was read with another type.** `0xFF` as decimal, `-1` for a `u8` as 255, `128` for an
`i8` as −128, `!0` as whatever width was at hand. A literal gets its type the way Rust gives it
one, and what has two readings is refused.

**A handle outlived what it named.** Terms are numbers in an arena, and after a reset the number
is somebody else's. The generation is part of the handle, since a table beside it is written over
by the same reset.

**A loop or a call changed more than was said.** Writes through a reference, through a reference
to a reference, by a callee, by a destructor. What a loop can change is therefore found by running
one round and looking, and never by going through its statements.

**A candidate was taken for an input.** The engine finds one with the facts it was given. When the
facts did not fit any more, the list of what the question is about came out empty, and an empty
list looks like "nothing is left to check". An input is reported only after everything that the
question depends on was written out, and only by the code that did it.

## How a test says nothing

**It passes without looking.** A test that returns early without a compiler, one whose function
was dropped by the reader, one that compares a term with itself. Count what was checked, and fail
when it is none.

**Another check gets there first.** A test for one refusal that is refused for another reason
passes with its subject deleted. Delete the subject and see.

**The oracle is the same code.** Two evaluators that share a constructor agree on its mistake. Two
engines agree when the second is never reached at the size of the test. Rust, a run, z3 and the
compiler's data are different code.

**A bound is copied from the code.** Then it moves with the mistake. Work it out from what the
bound means, and test one below, at it, and one above.

**The programs are too tame.** Random programs whose shifts are always small find nothing about
large ones. What found the most were programs in pairs, the true contract beside one that is off
by one input, over whole features and not over one.

**The generator does not use what is wrong.** 1300 random chains of iterators found nothing, and
each of them was used once. An iterator that is used again, and a closure that counts how often it
ran, showed four mistakes at once. When a generator goes quiet, ask what its programs never do.

**"It looks proved" is the claim to test.** The first SAT solver decided more than it does now,
because it was wrong. When a change makes much more provable, look for what it makes provable
that is false.

## Things that are fast, and things that are not

- A fact that nobody asked about costs as much as one that helps. Facts about the numbers a
  property is first looked at with had got into every path. Without them there was room for the
  proof that a sorted slice stays sorted when a filter goes over it.
- Two quantifiers that say the same of the same range should be one. They are compared by what they
  say of one fixed number.
- Whether a path is dead is asked at every branch, and it needs no more than a quick answer. What
  is proved on the path is asked with everything. Merging two sorted slices went from 26 seconds
  to under three with that.
- A transitive relation is told by pairs of the elements that a question is about. As a quantifier
  inside a quantifier it makes new elements with every step.
- `x * y > MAX` is `x > MAX / y`, and neither is good for the solver. Products are set aside, and
  a query learns about one only when an input goes against it.
- A budget for steps is no budget for the depth of the stack, for memory or for time. Each needs
  its own, and each ends in `Unknown`.

## What `rustc` prints

The MIR is text for people, and it changes. What differed between 1.85 and the nightly so far:

- the length of a slice: `Len((*_1))`, later `PtrMetadata(copy _1)`;
- a constant: its value, or a body in braces that computes it;
- the message of a `panic!`: a literal, a constant called `f::promoted[0]`, or a template in
  bytes; and for `todo!()` and `unreachable!()` a function without an argument;
- the deref of a `Box`: a cast, or a field of a field with an alignment check behind it;
- a copy of a reference: `copy`, `deref_copy`, `no_retag copy`;
- what a closure takes with it: `|| { s.a = 1; s.b = 2 }` is `{closure@…} { s: move _6 }`, where
  `move _7` is nowhere, and from 1.100 on `{ s__a: move _6, s__b: move _7 }`. The body says how
  many parts there are, so it can be seen that one is missing;
- paths: `RangeInclusive<u32>` with its module or without. Left to itself
  rustc prints a type by the shortest path that is unique in all the crates there are, so a name
  gets longer when another crate declares a second one. `-Ztrim-diagnostic-paths=no` has it print
  every path whole.
  What it depends on directly counts as well: in a crate with `#![no_std]` a bare `Vec` is that of
  a dependency.

`-Zunpretty=mir` alone prints a function that was optimized a little. A verifier wants
`-Zmir-opt-level=0`: `unsafe { *p.add(4); }` behind the end of an array was proved, for there was
nothing left of it, and so a `const { assert!(N > 0) }` is only seen there.

An `assert` prints the case that goes on, with a `!` where that is the false one. A checked
operation returns a pair without a type of its own. `const {}` blocks and tuple structs that are
used as functions are printed a second time, marked `MIR FOR CTFE`. Generic code is printed once,
and a call to a method of a type parameter says only the trait.

## Other tools, when comparing

- Kani runs a loop up to its `unwind`, and "successful" is then about inputs up to that size. The
  comparison counts those apart.
- Verus wants an invariant, a `decreases` and often a lemma, and is exact with them. A program that
  it "cannot prove" is usually one where the invariant was missing. Write the proof before you
  write the table.
- A tool that is not installed has no result. It is neither a failure nor a zero.
- Time a tool the second time it runs, on a machine that does nothing else, and say so.

## Releases

- `cargo publish` looks a path dependency up on crates.io, so `verif-arithmetic` has to be there
  first.
- A crate has to have its own `LICENSE` and `README.md` in its directory.
- Something that a script writes into the crate's directory makes the next `cargo publish` refuse.
- After an upload the version can be missing from the index for a minute. That is no failure.
