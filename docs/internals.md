# How it works

Part of the [`verif` README](../README.md). This is the way from a function to a verdict, and
the reasons for it. The modules say more, each at its top.

```text
source ──► spec ─────► contracts ──► contract ─┐
  │                                            ▼
  └─ rustc ─► MIR ──► parse ──► link ──► exec ──► formulas ──► smt ──► verdict
```

## From source to formulas

**The MIR is what is verified.** That is the form of a function in which `rustc` has made every
overflow check, every index check and every drop explicit, and from which it goes on to machine
code. It is read as text, which any `rustc` prints, so there is no compiler to install and
nothing of the compiler to link. The price is that the text changes between versions. What is
not understood becomes an unknown statement and leaves the function `incomplete`, and
`tools/mir-oracle` compares what was understood with the compiler's own data.

It is read as it is before anything is optimized. By default `rustc` prints it some passes later,
also for a debug build, and by then a function has lost what nothing comes of: where a variable
ends, or a read through a raw pointer whose value is not used. That read can be what is wrong.

**The source has the rest**: contracts, the names and order of fields, the numbers of variants,
which trait an `impl` is of. `src/mir/spec/` reads it with Rust's own tokens, follows the modules of
the crate, leaves out what a `#[cfg]` leaves out, and expands the `macro_rules!` macros of the crate
wherever an item can be, among statements too. Which rule of a macro is taken depends on where the
compiler's parser says that an expression or a type ends, so `src/mir/spec/fragment.rs` follows that
parser, and a macro is not expanded where it would need more of it than is there. Of the macros of
other crates it knows `cfg_if!` and `cfg_select!`, whose arms it reads as if a `#[cfg]` stood over
them. It does that only when nothing in the crate gives the name to another macro, and no `use
other::*` or `#[macro_use]` could: that is known at the end, and if it is not so the crate is read
once more without them. A type that cannot be read for certain is one about which nothing is known.
The dump prints what is in the `impl`s that a macro makes under one name, for they are all in one
place. It goes through the crate in the order that the reader does, so where both have as many of
them, the first is the first.

**Several crates are one program.** `cargo verif` leaves a dump beside each library, and `rustc` says
which libraries it read (`-Zbinary-dep-depinfo`), so there is no guess about what belongs together.
The sources become one tree, in which each crate is a module with the name of the crate
(`src/mir/spec/joined.rs`), and `src/mir/link/joined.rs` gives every path in every dump the name
that the item has in that tree. A dump names what is its own from its root, and the rest by a path
that everybody can use. A type has the name there that a `pub use` gives it, and a function the one
that it was declared with. So some paths can be of two items. Such a path gets a name that nothing
has, and a crate that has a name in common with another one at its root is not joined at all.

What is in a crate that was not joined is only a name, and an item can have several. Whether two
names are of one item has three answers: yes, no and that it is not certain. An `impl` is run where
the answer is yes, and only a no rules another one out. An alias can have any name too, so an
`impl Tr for x::Byte` can be the one for a `u8`.

**A generic function is run as it is written, or once for each type that it can have.** What is true
of it with a type of which nothing is known is true for all of them, and most of the time that is
enough. That the crate has an `impl<U: Copy> Tr for U` does not say what a `T: Tr` does:
`src/mir/exec/promised.rs` reads in the bounds for which types the caller settles the `impl`, and
for those none is looked up. A call of a method of the trait is one of code that is not here:
`src/mir/exec/brought.rs` gives any value for the result and for what is behind each `&mut` that the
call passes. It is right to change no more, because a value of a type that is not known holds
nothing that is known, and because what could lead further is looked for and refused. Two kinds of
values look alike in that: a function that the caller gave, and one of the crate that was lost track
of. The second must not be taken for the first, so one that comes with an argument is a value of its
own, `Value::Brought`. A trait can promise more of a method than any value, and an input that needs
a value which one gave is no counterexample for that reason. If the trait cannot be named outside of
the crate, `src/mir/exec/closed.rs` puts each type that has it in the place of the parameter. Which
types those are must not be guessed: one that is missed is a false proof. Whether a trait can be
named is read in the source, through each `pub use`. That no `impl` was overlooked is what the dump
says, for it has a body for everything that an `impl` has to have, whoever wrote that `impl`: a
macro of the crate, a procedural one or a `derive`. Only where a trait asks for nothing does all of
the source have to be understood.

**A function is run with unknown inputs.** `src/mir/exec/` holds for each variable a value with
the shape of its type, whose numbers are formulas, and for each path the conditions that it
took. Where the MIR asserts something, the question to the engine is whether the path can get
there with the assertion false. Each path is followed on its own first, which keeps the formulas
small. When there are too many, as after ten `if`s in a row, the function is run again and paths
that meet are joined into one, so that there is one for each block and not twice as many for
each `if`. A reference can lead to one of several places then, and a write through it is one to
each of them that leaves the place as it is where the reference does not lead there. They can be in
one another, or the same, so each is looked at after the write to the one before it.

**Memory is a tree of places.** A reference is the place that it points at, and a write goes to
that place. Two `&mut` to one place cannot be alive at once in Rust, and that is what makes this
right for what the function makes itself. A reference that comes from elsewhere, out of a
contract or an earlier round of a loop, could point at something in sight, and then nothing is
known of it.

**A `Box` owns a place.** As long as nothing but the box leads to what it owns, that is a part
of its value. Once a raw pointer is made to it, or rustc copies the box, which is how it
reads through one, what it owns gets a place of its own on the heap, and the box is a
pointer to it from then on. So a pointer goes on leading there when the box is moved, swapped or
returned, and to nowhere when it is freed. The buffer of a `Vec` is treated alike: another one
takes its place when the `Vec` may have grown.

**What is in a sequence is what was done to it.** `src/mir/exec/value.rs` keeps the elements that a
slice came with, a list of writes, and what was moved, put in or left out since then. An element is
read by going back through that until it is found. A `Vec::insert`, or a write on one side of an
`if`, refers to what was there before two or three times, so forty of them in a row are 2^40 ways
back and still only forty steps of a history. Everything that goes through it therefore goes to each
step once for each index that it is asked for, and an index is written in one form, or `(x - 1) + 1`
would be another one than `x`. When a slice is one of two parts of the same sequence, it is one part
whose ends are chosen, and not two that every write has to go to.

**A table is looked up by halves.** `RANK[b]` is one of 256 numbers. Written as one `if` after the
other, a comparison of two of them takes the solver far longer than with `b < 128` first, then `b <
64`, and so on. The part that knows about sums does not go into it at all, and takes from it only
what the least and the largest of the numbers are.

**What is freed is freed where a condition holds.** A box can go into a closure that `map` calls
for a `Some` and drops for a `None`, so each place on the heap has two conditions: when it is
freed for certain, and when it can be. What a function of the library drops is written down with
the function: the values that it does not give back, the closures and iterators that it is given,
and what these hold. Of a value that nothing is known of, the type says whether it can own
something, and if so then anything on the heap can be freed with it.

**A name is looked up and not searched for.** Every call, every type and every constant is found
in the source by a name, so going over all items for each of them takes four times as long for a
crate of twice the size. `src/mir/spec/index.rs` has the items by every end of their paths, which
is what `rustc` prints, and the `impl`s by their trait and by the kind of their type. What is under
a name is a first choice, and is compared in full. `src/mir/link/` does the same for the bodies of
the dump.

**What a method declares in its body gets the path of its declaration.** rustc prints a constant in
there as `V::<T>::f::K`, with the arguments that the type has around `f`, and one in a method of a
trait as `<V<T> as Tr>::f::K`. Read by its two ends, the one is the `K` of `V`. So before the dump
is read `src/mir/link/nested.rs` puts `impl#3::f::K` there, as the source reader calls it. What
could be the item of two of them, or was made by a macro that nobody read, gets a path that no item
has.

**A raw pointer is a place and how far it was moved from there.** It counts in elements, or in the
bytes of them after a cast. What it was made to reach goes with it, so that one from `split_at_mut`
does not lead into the other half. Its address is a number of which only what Rust promises is
known: not null, a multiple of the alignment, and as far from another one in the same place as they
are apart. How far a field is from another one is only known where `repr(C)` says it, so an input
that has them in some order is no counterexample. Neither is one at which something is that rustc
could align to more, and does: such a place is a multiple of what its type asks for at least, and
whoever asks for more gets no answer. Behind the elements of a `Vec` is the room that it has left,
in which nothing was written. With the place goes whether anything may be written there: nothing if
the way went over a `&`, unless there is a cell, which is not known of a type parameter.

**The same bytes as another type are a step on the way to a place.** `src/mir/exec/sight.rs` takes a
type apart into so many values of one type with nothing between them, where `repr(C)` or an array
promises it. When the number of parts of one of two types is a multiple of that of the other, a row
of the one is a row of the other. The path to a place that is looked at like this has a
`Step::Seen` in it. A read takes the parts out of what is there and puts the other type together,
and a write goes the same way back, so that two pointers of different types to one place see what
the other one wrote.

**A raw pointer that is given leads to a row of its own.** `src/mir/exec/given.rs` reads each
`valid(p, n)` of the precondition before anything else does, and makes `p` a place in a sequence of
some length, of which the clause then says that it is at least `n`. Where the clause may also be
false, as in `p.is_null() || valid(p, 1)`, the pointer is either that place or a number that leads
nowhere, by a bit that nobody knows. Whoever looks through it has to show that it is not the
number, and goes on with the place. Two rows are apart if one of them is behind a `*mut`. Two that
are behind a `*const` need not be, and nothing depends on it as long as nobody writes there or
frees what is there: a function that does is undecided.

**What was never written is no value.** A place that a loop changes has an arbitrary value at its
head, and for a number that is one of all that there are. A `MaybeUninit` can also have none. So
`src/mir/exec/unwritten.rs` compares what is there after a round with the arbitrary value: where
something was never written that the arbitrary one has, the loop is read again with nothing in that
place. The other way round, a pointer to a `MaybeUninit` can be made of one to an ordinary value.
The place it leads to is remembered, and the function is undecided if something is put there that
may not have been written, by whichever pointer. A copy of bytes has to have been written where it
goes to a place that is no `MaybeUninit`.

Of a row of them it is known for each element whether it was written, as a sequence of bits beside
the one with the elements, and `written(xs[..n])` is a property of the first `n` of these. A loop
that fills the row is guessed to have written all before or all from one of its numbers on
(`filled.rs`). What is behind a `Vec` is no element of it. It is kept with the buffer, and the guess
is that it was written from where the loop began up to where it is. Whoever makes the buffer another
one, or shorter, takes that with it.

**What an atomic has is asked anew each time.** `src/mir/exec/models/atomic.rs` gives each `load`
and each `fetch_add` a value that nothing is known of. That is right for a proof whoever else
writes there. A counterexample could need a value that nobody writes, and for an atomic in a
`static` that can be told from the one it starts with: a failure that needs another one, or that
comes after a write, is reported as undecided. As long as nobody else has a way to an atomic, it is
a cell like that of a `Cell` (`src/mir/exec/cells.rs`).

**What there can be in a `static` is found out before any function is checked**, for those that
nobody else can write to. Each body of the dump that names the `static` may only have it as what
`load` and `store` are called on, and each that has a `store` is run by itself, for all that it can
be given, until it gets there (`src/mir/exec/held.rs`). What it has then is one function or one
number on each path, and the features of the processor that were asked for on the way are those of
every later `load` that finds it. The address of the `static` must not be anywhere else: not
returned, in no constant and in no closure.

**A reference to what is gone is an error by itself.** Safe code cannot have one. Where a function
of the crate looks through a raw pointer, or makes a reference of something with `transmute`, each
reference that is copied, returned or given away is asked whether what it leads to was freed
(`src/mir/exec/loose.rs`). One that leads into a `Vec` or a `Box` goes with what is in there, which
is somewhere else as soon as the variable is moved from, dropped, or given to something that can
write to it. Of a reference that a call gave back, or that is left of an earlier round of a loop, it
is not known where it leads. It is only known to be one of the places that whoever made it could get
at, so when one of those is gone, or something may have left it since, the answer is that it is not
known.

**Each buffer has one owner.** A `Vec` or a `Box` that is copied by `ptr::read` or moved out under
a raw pointer is another owner of the same buffer, and the first one is none any more. Reading it
through that one gives nothing that is known, and freeing it again is an error, as it is in the
program. What a value owns is looked for in all that is in it, and of a sequence in the elements
that it has still, and not in one that was cut off or written over. Many paths can lead to one
place, as down a list whose end was looked for, so each place is looked at once
(`src/mir/exec/owned.rs`).

**So has a value of which nothing is known.** A `T` that is copied by `ptr::read` can be dropped
twice, and nothing in it says that it is the same one. So a value gets a name as soon as such a copy
is made of it: a place on the heap that nobody can point to, which both of them own from then on
(`src/mir/exec/copies.rs`). Who drops one of them has freed that place. The elements of a row get
their names by where they came from, and two of them are the same when they are the same element of
the same input. Where a value cannot be given a name, as an `Rc`, a cell and what is in a sequence
of any length after a loop, it is noted what types of owners there are copies of, and whoever drops
one of those is not known to do right. What the function returns, what it leaves behind the
references that it got, and what it gives to code that is not here, may not own anything twice.

Three things own something and do not look like it. What the invariant of a struct says is
`written(…)` is owned by the struct, though it is in a `MaybeUninit`. What is behind the end of a
`Vec`, where `set_len` left it, is owned by nobody, and its own again when the length is set back,
so a loop may not count on it unless each round leaves it alone. And a value that code which is not
here has seen can be another one afterwards, as there may be a cell in it: it gets a new name then,
what it owned before may be gone, and with it every copy that was made before.

**The size of a type parameter is a number like any other.** What is known of it is that the
alignment is a power of two, that the size is a multiple of it, and that it has room for its
fields. So `size_of::<T>()` can be 0, and code that divides by it is found out.

**A loop with an invariant is not run.** One round is, from a state in which everything that a
round can change is arbitrary. What it can change is found by running it: a place that is
different afterwards is made arbitrary as well, until no other one is. So nothing has to be
listed, and a write through three references and a `push` is found as an assignment is.

**An invariant that nobody wrote is guessed and then proved.** `src/mir/exec/infer.rs` takes the
numbers that a loop changes and everything simple that could be true of them: that one only goes up,
is less than another one or at most as much, is never the same as another one, goes as fast, gets
what another one loses, shares with another one what a third one does, goes by a multiple of what it
is moved by, or stops at a constant that the function compares something with. That two of them
together are not more than a third one, and that one, or the sum of two that the function adds, is
a place in a text between two of its characters, are such guesses as well (`joint.rs`): a parser goes
over the bytes of a `&str` and cuts it where it stopped. The number in a
`Some` is one as well, for as long as it is there, and so is the one that `enumerate` gives next.
How many elements are in front of a raw pointer is such a number, so that `while p < end` stays
inside of the slice. A slice has two, how long it is and how much is in front of it, for a loop that
makes it shorter: `rest = &rest[1..]`. Where such a variable leads is kept as any part of the
sequence that it was in, when every round leaves it in there, and forgotten when one does not
(`span.rs`). All that are true at the start are assumed for one round, the ones that it breaks are
dropped, and so on until it breaks none. What is left holds in every round, by induction, and
nothing has to be believed. A guess can only save work, so little is put into each: one that is hard
to decide, as those about a checksum are, is dropped too. And what a loop inside of another one
broke is not tried again in the next round of the outer one, which knows less than the last. Without
that the rounds of loops inside of each other multiply. A function with such a loop counts as proved
only when the loop is also shown to end, since nobody said that it need not. A search that begins
again one place further ends as well: either the place moves on, or it stays and what is compared
there does.

**A loop over a list ends when there is less of it.** `src/mir/exec/trees.rs` counts the structs and
enums that a value is made of. Every value has so many, for what owns something was made after it.
To show that a round leaves fewer, the value from before it is taken apart as far as somebody looked
into it, and so is the one after it. What is the same input on both sides is left out, and one enum
more has to be left over from before. Where a choice between two values hangs on a number, both are
gone through. What a `&` leads to counts only where the variable itself is the reference: further
in there can be a way back.

**A `&mut` that a loop moves leads to one of the places that it was made of.** After some rounds of
`at = &mut node.next` nobody can say to which, so all of those places are arbitrary, and what is
behind it is too (`src/mir/exec/lent.rs`). Which places these are is found like what a loop changes,
by going round until there is no new one. That the two are one place is forgotten, and that is right
because nothing reads the one while the other is in use. Only a raw pointer can, so a write through
the `&mut` makes the places arbitrary again.

**A cell is a place of its own, and its value says which one.** A `&Cell<T>`, a struct with a cell
in it and a `Ref` lead to the same place, `Slot::Cell`, so no copy of what is in it is left that a
write does not reach (`src/mir/exec/cells.rs`). Two places can be one cell, though: two arguments,
or one that other code gave back. Which can be is said by where each comes from and by its type, and
for two that can there is a variable that says whether they are. A write in the one is then one in
the other where the variable is true. After code that is not here ran, what is in a cell that it can
get at is not known, and is made up when it is read next. So that no such cell is missed, everything
that such code was given is gone through, and what is in the cells there as well. It is only a
counterexample if the made up value can be there: what a closure left is, what a method of a trait
left may not be. And as nothing here knows how `a.x` and `b.x` come to be one cell, a counterexample
has to hold with the two apart. While the function has a `Ref`, what is in the cell stays as it is,
so those that it has are counted beside it.

**An `Rc` is a `&` to what the library keeps for it**: two cells that say how many there are, and
the value (`src/mir/exec/models/shared.rs`). So what holds of a cell holds of the counts, who can
have changed one included, and that two `Rc`s are one is the same variable for all that is in them.
How many there are when the function is called is any number that is not less than what it can see.
When one goes away that somebody else gave, the last one may go with it, and then more `Rc`s go that
are in it, without an end and without a trace. Instead of following that, `Recount` keeps under
which condition it happened. The counts are what they were where it did not. Where it did they can
be anything, and a counterexample may not hang on that. After other code ran, a counterexample says
that this left every count as it was. So it has to be known what each was, that of an `Rc` included
which the function changed by way of another one that is the same.

**What gets less with each call of a function to itself is guessed and then proved**, in
`src/mir/exec/induction.rs`: each number and each length, the distance or the sum of two, or an
argument that is a tree. With one of them the function is run as if a `decreases` clause named it.
What was shown is kept once for the whole run of `verif`, and it is all that a caller of the
function gets to know: it ends, does not panic, takes no longer than a bound that was found, and may
have written whatever its arguments lead to. When it does call itself in one place only and a caller
needs more than that, it is run after all, as deep as it takes to go through the digits of a number.

**A caller of large functions is proved by what was shown of each of them.** The paths of one call
after another multiply, so a function with ten calls of a helper with a loop had more than there is
time for, and one more call below doubled that. `below.rs` counts the blocks of all that is called
below a function. Where running it all stops for want of paths or of time, or could only do so, each
call of one that has a loop or many blocks is answered by what was shown of that one alone, with its
own contract, as a call of a function to itself is. Each of these is proved once for the whole run
of `verif`, so what a function needs grows with its own text and not with all that is below it.
Only a proof counts, for what goes wrong may do so only for something that the helper never gives.
It also counts the ways from the start of each function to its end. Where there are more of them than
can be followed one by one, paths that come to one block go on as one from the first attempt on.

What a helper is not known to do to what it was given a `&mut` to must not be more than it can do.
`untouched.rs` goes through its body, and through those that it passes the reference on to, for the
fields that it assigns to, borrows or gives away. The others are as they were. That is only said of
a struct with no pointer in it but `&`, for through another one there can be a second way to a
field, and not where the reference gets anywhere that is not followed.

**What a contract says of all elements is guessed of those that the loop is done with.** A loop that
fills a slice up to `i` has made `(0..a.len()).all(|k| a[k] == v)` true of the first `i`, so the
guess is the clause with `i` in the place of its end (`said.rs`). Where a loop comes from behind it
is the clause from `i` on, and where one element is compared with the next one, or with the one as
far from the other end, the guess has these too. For what a loop looks for the guess is that it was
not there yet. What is returned at the end stands for `ret`, as far as it is built, and what the
contract compares with `old(..)` is as it was wherever the loop did not come to. A clause that is
true all the time is guessed as it is. These guesses are proved like the others, and only the
contract that somebody wrote says what to guess. A round in which one of them is wrong costs a
question or two, and it is dropped.

**Numbers that go together are one unknown.** In a round of `while i < j { …; i += 1; j -= 1; }` the
one index goes as far as the other. That is not guessed but seen: `tied.rs` looks how far each
number went from the head of the loop to its end, and whether one of these ways is always the same
multiple of another one. At the head there is then no `j` but only `j0 - (i - i0)`, and what is
asked about the elements at both places is about `i` alone. The multiple can be a variable that the
loop leaves as it is, the width of a row for the place where the row begins. Of a number that is not
tied to another one it is known how much it can grow in a round, from what it is made of: a sum of
bytes by 255, so that a thousand of them fit into 32 bits.

**What is returned for `n` is what there is after `n` rounds.** That is so of a loop that adds up,
so `ret == n * (n + 1) / 2` is guessed with the number of rounds so far in the place of `n`, or with
what the rounds that are left would add. Who writes the contract has written the invariant with it.

A guess gets very little work at first, since most of them are wrong and there are many. One that is
too hard for that stays for one more round, for what is wrong of the others makes the question hard
as often as not. Then one that comes from the contract gets thirty times as much: there are few, and
the proof hangs on them. Each condition of it is asked about on its own, which is easier than all of
them at once.

**An iterator at the head of a loop is the one before it some items later.** A loop asks it for one
item after the other, so all that is in it went on together: both sides of a `zip`, what an
`enumerate` counts and what it counts it for, what a `take` has left. `src/mir/exec/later.rs` says
what it is `k` items later, or without `k` in front and `n` behind where a loop takes from both
ends, and that for any `k` and `n` is what there is at the head. After a round it has to be one of
those again, by numbers that can be read off it. Where it is not, because the loop put another one
there, nothing is known of it. A `filter` goes past more items than it gives, so there `k` is how
far it is, and how many it gave is at most that.

**The first input that something is wrong for is the result.** Whatever else there is to find, no
proof comes of the run any more, so it ends there, and panics are looked at before the paths that go
on, which finds the shorter input first. The path that leaves a loop goes on before the one that
goes round again, and every second block is one of the path that went round the least. A loop with
three ways through it has more paths of nine rounds than there is time for, and the ones of two
rounds are done long before. What the contract promises is asked about each path as soon as it
returns, and not when all of them did. A run can take back what it found, where it tries one way
and then another. So it is not remembered that something was found, but looked up in the report
whether it is still there.

**An invariant of a struct comes with the value, and not with the function.** Inputs are made when
something looks at them, and `src/mir/exec/invariant.rs` gives each its invariant then. So one that
is three references deep has it, and one in an `Option` has it only where the `Option` is not
empty: with `len < CAP` and a `CAP` of 0 there is no value, and an empty slice of them must not say
that `CAP` is not 0. Who made a value decides whether it has one. The caller did, or a call that is
answered by a contract; a loop that made everything arbitrary did not, and there it is a guess like
the others.

At the end every value that others can get at is looked at twice: as it is, and then again after
everything that can be written through what is given out was made arbitrary. A `&mut` to a field is
found by that and not by what its type looks like. Only the fields that are `pub` can be set by
somebody else, so for a way that goes through a private one the answer is not a counterexample.

**One that nobody wrote is what is left of many.** `src/mir/verify/search.rs` takes all that it can
think of for the invariant of a struct, runs what could break it as if it had been written, and
strikes out what does not hold, until nothing has to go. What is left was assumed of what each
function was given while it was shown of what it leaves, and that is all that an invariant asks for.
What to begin with does not matter for that, so it can be guessed from the names of the fields. The
functions that make a value and are given none go first, because they strike out the most.

It has to be more careful with panics than one that is written. That one is believed as long as no
function panics, and each is shown not to. Here some may, and are not verified; so at every place
where a panic can begin it is asked what others could see if it was caught. A loop of which it is
not known whether it ends does no harm: a function that does not return leaves nothing behind. Code
that is not modelled and called without `unsafe` can do to a struct only what its crate lets it, so
its result is taken to be anything instead of giving up. All of that depends on `Machine::careful`,
and a function with an `unsafe` block or a macro of another crate in it is not that.

What does not depend on the clauses is worked out once for the crate: which function of the dump is
which of the source (`link::Pairs`), and which bodies have which structs in their hands
(`touches::Bodies`). So twice as many structs take twice as long.

**The number of steps is a variable of the program** that the program does not have. It is in the
memory of each path, and a call, a round and a function of the library add to it. For a loop
there is no number of rounds to add up, so `src/mir/exec/steps.rs` looks for something that gets
less with each: a number on its way down, how far one is from where it stops, what an iterator
has left, or the sum of two of these. If a round takes at most `c` steps for each that it goes
down, all rounds together take at most `c` times as many as it went down by. That is also why a
loop in a loop can be linear, when the inner one moves the same number on. A number that is only
known to be at most something can prove a bound and cannot refute one. To refute it, the function
is run on inputs of a few sizes, round by round.

**Elements and quantifiers** do not exist in the engine. An element of an input is a variable
of its own, and "all elements from `i` to `j` are below 10" is a variable too. With each query go
the facts that make them what they are, for the indices that the query is about: equal indices
have equal elements, a property of a range holds for the indices in it, and where it does not
hold there is one that shows it. An input that is found may break a property somewhere that
nobody asked about, so before it is reported it is looked for again with every element there, up
to 32 of them.

Where there are many elements, there are many more pairs of them. That equal indices have equal
elements is said of all pairs when there are at most 512. Otherwise it is said of none at first,
and then of those that the input that was found gets wrong (`agree.rs`). A proof without some of
the facts is a proof, and an input that gets none of them wrong needs none of them.

**A `str` is UTF-8**, and so is a `String`. The query is told of each byte it is about that it is
in one whole character, which takes at most the three bytes before it and the three behind it
(`text.rs`). That is all there is to know: two characters that share a byte are the same one, so
whatever is found for a few bytes is part of some text. A `String` that a loop changes is still
one as long as only the methods of `String` change it.

`chars` is a walk over the bytes that leaves out those where no character begins, so all that is
known of a `filter` is known of it: `chars().count()` is a count of bytes, and `chars().all(…)` a
property of each. The position of what `find` gives is a variable, with the facts that the pattern
is there and is nowhere in front of it. `split` and what is like it keeps how far it is and what it
looks for, and each piece ends at the next hit (`pieces.rs`). A property that only characters of
ASCII have tells of every byte that it is one of ASCII, since there is nothing left for a byte in
the middle of a character to go on with. In a contract the same models are run, as a function of
the crate is that a clause calls, so they mean there what they mean in the code.

**Sums and counts** are treated alike. What `n` terms add up to is a variable, and the facts are
that no terms add up to nothing, that one term more adds that term, and that two sums of the same
terms are equal. A count is the sum of a one for each item that counts.

**An iterator over any number of items** is not run either. What it gives at a position is worked
out from the position, through its closures. Then `any` is that not every item fails, `max` an
item that no other is above, and what a `filter` leaves at `k` is the item with `k` in front of
it that were left. This needs closures that only compute something, which is found out by running
each and looking at the memory afterwards.

Where closures write or panic it matters which items are asked for, and the documentation does
not always say. `std` may ask what is inside of a `zip` or a `skip` once more than it has to, or
not, and from the back it asks a longer one for items that nobody gets. What is not documented has
to make no difference, or the function is refused.

**An iterator that the crate wrote is run, and so is all that the library does with it.** Nothing
can be said there of the item at a position before the others were asked for. So `src/mir/link/` has
in `library.mir` the bodies of the methods that come with `Iterator` and of the `next` of each
adapter, in the MIR that `rustc` prints, which `tools/library/bodies.py` writes, and
`src/mir/exec/library.rs` says which of them a call is about. They are followed like functions of
the crate: their loops are cut, what is true in them is guessed, and their steps are counted. An
adapter over such an iterator is a struct (`walkers.rs`) whose fields are what the library keeps, by
what its documentation says. The same bodies stand in where an iterator over a sequence gets a
closure that leaves something for the next item. What the library may do in one way or in another is
not in a body. Which of its own methods it calls is one of those things, and it only shows where the
crate has written one, so there the call is refused. The same file has `==` of an `Option` and of a
`Box`, for what has a `PartialEq` that somebody wrote, and `retain`, for elements with a destructor.
How far `eq` goes over what is only lent is another, and it changed between two versions of Rust.
What `take` and `enumerate` have counted once there was no item is a third: it shows where the
iterator goes on after that, so from there on it is any number that it can be.

**An iterator that somebody else made** (`adapted.rs`) has to be one that there can be, or else a
counterexample is of something that no program does. Each part of one can mostly be anything,
whatever the others are. Where that is not so, what goes with it is assumed: that nothing comes
after the end that a `peekable` saw, and that what it saw of a `CharIndices` is right in front of
what is left. And where it is not worked out what goes together, the parts are named as guesses, so
that a proof holds, since it is about more than there is, and a counterexample does not.

**What a closure took** is dropped by whoever lets go of the closure, and nothing in the MIR says
so when that is a function of the library or a `call_once`. `src/mir/exec/closures.rs` runs those
drops where the closure is called by the crate. Of a function of the library it is not documented
when it lets go, so one that is given a closure with a destructor in it is refused, unless that is
code which came with a type. A closure that counts for itself, `move |_| { n += 1; n }`, has to be
in one place for all of its calls. It is put there when an iterator is made of it, and where a
model has no such place a call that leaves the closure other than it was is refused.

**A sort** of a few elements is not run, since how the library does it is not documented. What
it leaves is one of the orders that the elements can be in, chosen by the comparisons, and those
have to be an order: for a closure that is asked about any three elements. Where two are equal an
unstable sort may leave either first, and so both are looked at.

Of any number of them a first attempt follows four lengths, to find what goes wrong. Another one
makes a new sequence, of which `exec/arranged.rs` says where each element was: element `i` was at
a fresh `p(i)`, and where a query is about an old element `k`, it is now at a fresh `q(k)`. An
element that was read because of `p` is not asked for again, or the two would go round and round.
That `p` and `q` are each other's inverse is not said. So what is found with such a sequence can be
one that no sort leaves, and it is not reported as a counterexample.

**A floating point number** is the word with its bits, and an operation a formula over them, in
`src/float.rs`. What Rust leaves open is a variable: which NaN comes out of a calculation, and
which zero of `max` of two. In a contract, or in a closure that is asked about every element,
there is nobody to choose, so there a result that depends on it is refused.

## Deciding a formula

`src/smt/` answers whether a formula over words of 1 to 128 bits is true for every input.

1. **While a term is made** a few rules apply. Constants are computed, `p && !p` is false, equal
   terms are one term. Most checks that a guard in the code makes superfluous end here, since
   the guard and the check are the same term. With `std` a term also knows from where to where it
   can be, from what its operands can be (`rooms.rs`): a counter that was counted up 500 times is
   at most 500, and nobody has to go through the 500 additions to see that it fits.
2. **What single terms can be**, where all that the question says is true, is looked at next
   (`usual.rs`). What the function requires is in every question about it, so what each term can be
   under that is computed once and kept. What else is said adds to it, the last first, about the
   terms that it says it of. Most checks of a long function end here, and one near its end takes no
   longer than one at its beginning.
3. **Before a search** the equations in the premise are used up: with `n == xs.len()` one of the
   two is replaced, and `x < 4` leaves two bits of `x`. Sums of products are compared as
   polynomials.
4. **Arithmetic** is done with whole numbers (`linear/`). A word is a sum of numbers that are not
   known, and where it can wrap, one of these says how often. What the premise says are sums that
   are at most zero: `i < n` is `i - n + 1`. Each number has a room, from the least to the most,
   which one such sum after another makes smaller. A product of sums is the sum of the products,
   so the upper half of `a * b` that is made of four smaller ones is seen to be that, as long as
   nothing reaches 2 to the 127th. There is no number for 2 to the 128th, so a difference of that
   many bits is kept as what it is without it, and a comparison asks first whether that is below
   zero. Then the simplex method takes them all
   together, first for one case and then for the other where a number can be one of two. When
   they contradict each other the sum of them that shows it is computed again, so no answer
   depends on the search. When they do not, the point that was found is a guess at an input.
   What a product is of is not seen by any of that: `n < k` and `k <= n + 1` leave one number for
   `k`, but `k * k` is another one than `(n + 1) * (n + 1)`. So a question with such a product is
   asked again once it is made smaller, and one case after another where the product is of something
   chosen by an `if` (`cases.rs`).
5. **Every input is tried** where up to sixteen bits are left and the formula is not too long.
   Nothing about it can be hard then, not a division and not the rounding of a `f64`.
6. **Products and quotients are set aside.** Each is at first any number with a few properties,
   such as being below the product of the bounds. An input that is found is computed, and where
   a product is wrong, a true fact that it breaks is added and the search goes on. Most proofs
   about code need that a product is one number, and not which.
7. **A decision diagram** is made of the rest. It is one and the same for equal functions, so a
   true formula ends as the constant. It is fast for sums, comparisons and masks.
8. **A SAT solver** with clause learning takes over when the diagram grows too large. It gets
   the same circuits, which are written once. Its first try is what these give for one input, all
   zeros, so that it begins with values that belong together. The clauses that a literal watches
   are side by side in memory, each with another of its literals: where that one is true the
   clause need not be read. It starts over when what it learns gets worse, and after a
   while when it does not get better, and now and then it tries the other value of everything
   first. Where products are set aside, that way and the one with all circuits take turns, each
   four times as long as the last: which of the two ends is not known before.

Most questions of the frontend are whether a path can be taken, and the next one is about the same
path and a little more. The answers to those are kept, and an input that was found for one is
tried on the next before anything is searched (`recall.rs`). What a term is for one input stays the
same, so only what is new in the question is computed. Where it is none, the condition that
fails is followed down to a variable, that is changed, and the formula is computed again, a few
times over (`nearby.rs`). Of the paths of a long function hardly any needs more than that.

Most of what is known on a path has nothing to do with its last condition. So the question is taken
apart first (`src/mir/exec/parted.rs`): conditions that are about the same input, or about elements
of the same sequence, are in one part. Each part is asked about once, and where one cannot be, all
of it cannot. Whether a path can be taken at all is given up after so many steps, and then it is
followed: what is asked about on the way is mostly easier.

Of what may go wrong a few conditions are asked about before the whole path is
(`src/mir/exec/few.rs`): those about the elements that this is about, with what is known of each
element of theirs. They are some of the conditions, so what they rule out cannot be, and where they do
not, the whole is asked. Whether a loop goes on is not searched for long where an invariant is looked
for next. It is asked again where none is found.

What two paths have in common is kept on the outside when they go on as one: `p && (a || b)`, and
not `(p && a) || (p && b)`. Else nothing would be known for certain after the first `if`.

Every table has a fixed size and every loop a bound. At the bound the answer is `Unknown`, and
never a guess. An input that is found is put into the formula with ordinary arithmetic before
anybody sees it.

A handle to a term knows the arena and the time it is from. After `with_fresh` starts over, or in
another thread, it stands for nothing, and a question about it is `Unknown`.

## Programs as data

`src/wp/` has a second way to get to formulas, for a program that is written as a value: an
algorithm that is planned, or one in another language. It needs no compiler and no `std`.

```rust
use verif::prelude::*;
use verif::wp::{Established, Stmt, verify};

verif::smt::with_fresh(|| {
    // i, s := 0, 0; while i < n { i, s := i + 1, s + 2 }
    let (i, s, n) = (var(8), var(8), var(8));
    let zero = word(0, 8);
    let start = Stmt::AssignMany { binds: &[(i, zero), (s, zero)] };
    let step = Stmt::AssignMany { binds: &[(i, i + 1u32), (s, s + 2u32)] };
    let count = Stmt::While {
        cond: i.lt(n),
        invariant: i.le(n) & s.eq(i + i),
        variant: Some(n - i),
        body: &step,
    };
    let program = Stmt::Seq { first: &start, second: &count };
    let report = verify(&program, n.lt_val(100), s.eq(n + n));
    assert_eq!(report.establishes(), Established::Total);
});
```

It goes backwards from what has to be true at the end. A loop and a call forget what they write
and leave what the invariant or the contract says. `Total` is said only if every claim was
proved and everything ends: a loop without a `variant`, or a call of a procedure that has one,
makes it `Partial`.

`mem` adds an array with addresses that are formulas, `quant` ranges that are written out, and
`smtscript` prints any question as SMT-LIB 2, so that another solver can be asked the same.

## Proofs without a formula

`exhaustive` tries every input of a function with one or two small arguments, which is a proof as
well, and one that uses the compiled function. `proof` has theorems that are types: a program
that needs the proof of a false one does not compile. A `Certificate` is the proof of a formula
as a value, which only the solver can make.

## Why there are no dependencies

What a proof rests on has to be small enough to be read, and a solver in another language, with its
own build, is not. The engine is a few thousand lines of Rust, and safe but for the lock around its
arena in a build without `std`. The price is that it is not as strong as z3 or CBMC on hard
arithmetic. [The comparison](comparison.md) has the numbers.
