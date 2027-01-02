# Guide

Part of the [`verif` README](../README.md).

- [Writing a contract](#writing-a-contract)
- [What a clause can say](#what-a-clause-can-say)
- [Loops](#loops)
- [Calls](#calls)
- [Running time](#running-time)
- [Reading a report](#reading-a-report)
- [When it does not decide](#when-it-does-not-decide)
- [The standard library](#the-standard-library)
- [What is not modelled](#what-is-not-modelled)

Every example here is checked by the tests.

## Writing a contract

A contract stands above a function, in its documentation or in a `spec!` block:

```rust
/// Scale a reading to a percentage.
///
/// requires: reading <= full && full > 0 && full <= 4095
/// ensures: ret <= 100
/// ensures: reading < full || ret == 100
pub fn percent(reading: u32, full: u32) -> u32 {
    reading * 100 / full
}

spec! {
    requires: reading <= full && full > 0 && full <= 4095,
    ensures: ret <= 100,
}
pub fn percent_again(reading: u32, full: u32) -> u32 {
    reading * 100 / full
}
```

The two are read alike. `spec!` comes with `use verif::prelude::*;` and expands to nothing;
its clauses have to be Rust that parses, and an editor treats them so. The comment needs no
dependency and shows up in the documentation.

| clause | says |
| --- | --- |
| `requires` | what the callers have to make sure of. It is assumed inside, and checked where a call is answered by the contract. |
| `ensures` | what is true when the function returns. `ret` is what it returns. |
| `invariant`, `variant`, `unwind` | something of a [loop](#loops) |
| `invariant` over a `struct`, `breaks` | what is [always true of a struct](#what-is-always-true-of-a-struct), and who may leave it for a while |
| `decreases` | what gets smaller with each [recursive call](#recursion) |
| `steps` | how many [steps](#running-time) the function takes at most |
| `panics_if` | for which input the function [may panic](#a-panic-that-is-meant) |

Several clauses of one kind all have to hold. A function that cannot panic is shown not to,
whether its contract says something about it or not, so `ensures: true` asks for just that.
`cargo verif --all-functions` asks it of all functions, those that a macro or a `#[derive(…)]` makes
too. A derived `eq` of a struct can panic where the `PartialEq` of one of its fields does.

A contract inside a `macro_rules!` macro is one for each function that the macro makes, and
what the macro is given is in it:

```rust
macro_rules! capped {
    ($name:ident, $t:ty, $max:expr) => {
        pub struct $name($t);
        impl $name {
            spec! {
                requires: x <= $max,
                ensures: ret.0 == x,
            }
            pub fn new(x: $t) -> Self {
                assert!(x <= $max);
                $name(x)
            }
        }
    };
}
capped!(Percent, u8, 100);
capped!(Reading, u16, 4095);
```

This checks `Percent::new` and `Reading::new`. It has to be a `spec!` block, as Rust replaces no
`$max` in documentation. The same goes for a macro that is called in the body of a function, with
the functions and the loops that it makes there. A macro of another crate is not expanded, and a
contract that is in there is reported as not checked. Nor is it known what one makes of an item that
it is over, as `#[name]` or over the module: which fields and variants a type has, or what an alias
or an import is for.
`cfg_if::cfg_if!` and `cfg_select!` are known: what is in the arm that this build has is read like
the rest of the crate.

A clause that cannot be read makes the function `skipped`, which is a failure. So does a word
that is nearly a clause, such as `ensuers:`. A contract that `rustc` would find wrong, had it
been code, is refused: `ret == 300` for a `u8`, or a comparison of a `u8` with a `u16`.

## What a clause can say

A clause is a Rust expression of type `bool`, with Rust's precedence and types, over the
arguments, `ret`, and the constants and functions of the crate.

```rust
pub struct Window { pub from: usize, pub to: usize }

/// Move a window by one, as long as it stays inside.
///
/// requires: w.from <= w.to && w.to <= n
/// ensures: w.to - w.from == old(w.to) - old(w.from)
/// ensures: ret == (old(w.to) < n)
/// ensures: if ret { w.from == old(w.from) + 1 } else { w.from == old(w.from) }
pub fn step(w: &mut Window, n: usize) -> bool {
    let room = w.to < n;
    if room {
        w.from += 1;
        w.to += 1;
    }
    room
}

/// requires: xs.len() < 1000
/// ensures: match ret {
///     Some(i) => i < xs.len() && xs[i] == 0 && xs[..i].iter().all(|x| *x != 0),
///     None => !xs.contains(&0),
/// }
/// invariant: i <= xs.len() && (0..i).all(|k| xs[k] != 0)
/// variant: xs.len() - i
pub fn terminator(xs: &[u8]) -> Option<usize> {
    let mut i = 0;
    while i < xs.len() {
        if xs[i] == 0 {
            return Some(i);
        }
        i += 1;
    }
    None
}
```

- **A reference is what it points at.** `c` and `*c` are one thing for a `c: &mut u16`, and so are
  `b`, `*b` and `**b` for a `b: &Box<u8>`. One more `*` is refused, as it is by `rustc`. In
  `ensures`, an argument that is a `&mut` has the value from the end, and `old(…)` the one
  from the start.
- **Quantifiers** are `all`, `any` and `contains` of a range or a sequence, with `rev`, `zip`,
  `enumerate` and the like in between, and the bounds do not have to be known:
  `(0..xs.len()).all(|k| xs[k] < 10)`, `xs.windows(2).all(|w| w[0] <= w[1])`, `xs.is_sorted()`.
- **A sequence** is compared as a whole: `ret == [1, 2, 3]`, `xs[..n] == ys[..n]`,
  `*xs == *old(xs)`.
- **A text** has the methods that it has in the code: `s.contains(':')`, `s.find("//")`,
  `s.starts_with('a')`, `s.trim()`, `s.split_once('=')`, `s.is_ascii()`, `s.is_char_boundary(i)`,
  `s.len()`, `s.bytes()` and `s.chars().all(|c| c != ' ')`. `s[i..j]` has to begin and end between
  two characters, or the clause means nothing.
- **Variants** are taken apart with `match`, `matches!`, or a closure:
  `ret.is_some_and(|x| x < 10)`. `ret.Ok == 3` is short for a result that is `Ok(3)`.
- **Literals** are Rust's: `0xFF_u8`, `1e-3_f64`, `'a'`, `b'a'`, `"text"`, `b"bytes"`.
- **`valid(p, n)`** in a `requires` says that a raw pointer leads to `n` values:
  [below](#a-pointer-that-a-function-is-given).
- **`written(xs[..n])`** says that these elements of a row of `MaybeUninit` were written:
  [below](#how-much-of-a-row-was-written).
- **`==`** of a type of the crate is the code of its `PartialEq`: what `#[derive]` makes compares
  the parts, and what somebody wrote is run, within an `Option`, a tuple or a sequence as well. It
  is refused where it can panic, writes something, or has a `!=` of its own.
- **Orders**: `a < b`, `ret == a.cmp(&b)`, `a.cmp(&b).is_lt()`. What `#[derive]` orders goes by its
  parts, and an enum by its discriminants first. An order that somebody wrote is run for `<` and
  `cmp`, if both say the same. `max`, `sort` and `binary_search` do not take one, because nothing
  says that it is an order.
- **`as`** of an enum with no fields is its discriminant: `ret == level as u8`.
- **`sum`, `count`, `min`, `max`, `position`** of an iterator are numbers as in Rust, with no
  bound on how many items there are: `ret == xs.iter().filter(|x| **x > t).count()`.
- **Functions** of the crate that only compute something can be called, and so can the
  integer methods [below](#the-standard-library).
- **A closure** or a function that a variable holds is called by the name of the variable:
  `(0..i).all(|k| more(xs[k]))` for a `more: impl Fn(u8) -> bool`. It may write nothing. What it
  does is known where the function is run for somebody who calls it, and on its own the function is
  `incomplete` or `skipped`.
- **`x.clone()`** is the value of `x`, or what the type's own `Clone` makes of it where somebody
  wrote one. Within an `Option`, a tuple or a sequence such a type has to be named part by part.
- **Arithmetic** is that of the types. Where the code would panic, the clause does not hold:
  `ret == (a + b) / 2` fails for two large `u32`, and `ret as u64 == (a as u64 + b as u64) / 2`
  says what was meant. An element that may not be there has no value either, so say that it is:
  `ret.is_empty() || ret[0] == 7`.

## Loops

For a loop that nothing is said about, `verif` looks for what is true in every round: that a
number only gets larger, that it stays below the length of a slice, that a `Vec` has as many
elements as there were rounds, that a buffer was written as far as the loop came. What it finds it
proves, and that the loop ends as well. So many loops need nothing:

```rust
/// ensures: ret <= s.len()
pub fn position(s: &[u32], x: u32) -> usize {
    let mut i = 0;
    while i < s.len() {
        if s[i] == x {
            return i;
        }
        i += 1;
    }
    i
}

/// ensures: ret.len() <= s.len() && (ret.is_empty() || ret[0] != b' ')
pub fn trimmed(mut s: &[u8]) -> &[u8] {
    while let [b' ', rest @ ..] = s {
        s = rest;
    }
    s
}

/// ensures: ret.len() == s.len()
pub fn doubled(s: &[u32]) -> Vec<u32> {
    let mut out = Vec::new();
    for x in s {
        out.push(x.wrapping_mul(2));
    }
    out
}
```

A loop over a list or down a tree ends because there is less of it in each round, and what is
written through the `&mut` that it moves is written to one of the places where that was led to:

```rust
pub struct Node {
    value: u32,
    next: Option<Box<Node>>,
}

/// ensures: true
pub fn push_back(list: &mut Option<Box<Node>>, value: u32) {
    let mut at = list;
    while let Some(node) = at {
        at = &mut node.next;
    }
    *at = Some(Box::new(Node { value, next: None }));
}
```

What a loop goes over can be put together with `zip`, `chain`, `enumerate`, `rev`, `skip`, `take`,
`step_by`, `map`, `filter`, `filter_map`, `take_while` and `skip_while`, and it can take from both
ends. All that is in there goes on together, so `x` below is the element at `i`, and `y` the one
that is as far from the end:

```rust
/// ensures: true
pub fn both_ways(a: &[u32], b: &[u32]) {
    for (i, (x, y)) in a.iter().zip(b.iter().rev()).enumerate() {
        assert!(*x == a[i] && *y == b[b.len() - 1 - i]);
    }
}
```

Where that is not enough the loop is run, up to nine times, or to the end of an iterator that has at
most 32 items more, and then given up. That is a proof where the precondition limits how often it
runs, and `unwind: 40` raises the limit. A loop that fills the table of a `const` or a `static` is
run to its end, as rustc did. Of others:

```rust
/// requires: n <= 12
/// unwind: 20
/// ensures: ret == 1 << n
pub fn power(n: u32) -> u32 {
    let mut p = 1u32;
    for _ in 0..n {
        p *= 2;
    }
    p
}
```

Otherwise give an invariant: something that is true whenever the loop asks
whether to go on. Everything the loop can change is forgotten, except for what the invariant
says about it. It is checked where the loop starts and after one time around, and at the end
it is all that is known.

```rust
/// requires: xs.len() <= 1_000_000
/// ensures: ret == xs.iter().map(|x| *x as u32).sum::<u32>()
pub fn total(xs: &[u8]) -> u32 {
    let mut sum = 0u32;
    spec! { invariant: sum == xs[..i].iter().map(|x| *x as u32).sum::<u32>() }
    for (i, x) in xs.iter().enumerate() {
        sum += *x as u32;
    }
    sum
}

/// ensures: ret.len() == xs.len() && (0..xs.len()).all(|k| ret[k] == !xs[k])
pub fn inverted(xs: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    spec! {
        invariant: i <= xs.len() && out.len() == i && (0..i).all(|k| out[k] == !xs[k]),
        variant: xs.len() - i,
    }
    while i < xs.len() {
        out.push(!xs[i]);
        i += 1;
    }
    out
}
```

The block stands right before the loop. An `invariant` in the contract of the function is for
its first loop. In a `for` loop over a range or over `enumerate()`, the variable stands for the
next value, so it is one past the last at the end.

Look first whether there is anything to write. What the function promises of all elements is
[tried](internals.md) of those that a loop is done with, and what it needs besides is mostly how two
numbers compare. None of these needs an invariant:

```rust
/// ensures: a.iter().all(|x| *x != v) == ret.is_none()
/// ensures: ret.is_none_or(|i| i < a.len() && a[i] == v && a[..i].iter().all(|x| *x != v))
pub fn find(a: &[u32], v: u32) -> Option<usize> {
    let mut i = 0;
    while i < a.len() {
        if a[i] == v {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// requires: a.is_sorted()
/// ensures: match ret {
///     Ok(i) => i < a.len() && a[i] == v,
///     Err(i) => i <= a.len() && (0..i).all(|k| a[k] < v) && (i..a.len()).all(|k| a[k] > v),
/// }
pub fn search(a: &[u32], v: u32) -> Result<usize, usize> {
    let (mut lo, mut hi) = (0, a.len());
    while lo < hi {
        let m = lo + (hi - lo) / 2;
        if a[m] == v {
            return Ok(m);
        }
        if a[m] < v { lo = m + 1 } else { hi = m }
    }
    Err(lo)
}

/// ensures: ret <= a.len() && (0..ret).all(|k| a[k] < p) && (ret..a.len()).all(|k| a[k] >= p)
pub fn partition(a: &mut [u32], p: u32) -> usize {
    let mut m = 0;
    for i in 0..a.len() {
        if a[i] < p {
            a.swap(i, m);
            m += 1;
        }
    }
    m
}
```

The same goes for a number that is returned. What the contract says of `n` is tried with the number
of rounds that there were, and a second index, a sum or the length of a `Vec` is followed by how far
it goes in each round:

```rust
/// requires: n <= 40000
/// ensures: ret == n * (n + 1) / 2
pub fn sum_to(n: u32) -> u32 {
    let mut s = 0;
    for i in 1..=n { s += i; }
    s
}

/// requires: m.len() == w * h && w < 60000 && h < 60000
pub fn clear(m: &mut [u8], w: usize, h: usize) {
    let mut at = 0;
    for _ in 0..h {
        for x in 0..w { m[at + x] = 0; }
        at += w;
    }
}

/// requires: xs.len() <= 1000
/// ensures: ret.len() == 2 * xs.len()
pub fn halves(xs: &[u8]) -> Vec<u8> {
    let mut v = Vec::new();
    for b in xs { v.push(b >> 4); v.push(b & 15); }
    v
}
```

What is not found like this is an invariant that the contract does not say: that the elements are
all zero, for a promise that they are sorted.

Often the loop can be left out. An iterator needs no invariant, however many items it has, as
long as its closures only compute something:

```rust
/// ensures: ret.len() == xs.iter().filter(|x| **x >= low).count()
/// ensures: ret.iter().all(|x| *x >= low && xs.contains(x))
pub fn at_least(xs: &[u16], low: u16) -> Vec<u16> {
    xs.iter().copied().filter(|x| *x >= low).collect()
}

/// requires: xs.is_sorted()
/// ensures: ret.is_none_or(|x| xs.iter().all(|y| *y <= x))
pub fn largest(xs: &[i32]) -> Option<i32> {
    xs.last().copied()
}

/// ensures: ret.0.iter().all(|x| *x != b' ') && ret.1.iter().all(|x| *x != b' ')
/// ensures: ret.0.len() + ret.1.len() <= text.len()
pub fn two_words(text: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let mut rest = text.iter().copied();
    let first = rest.by_ref().take_while(|x| *x != b' ').collect();
    let second = rest.take_while(|x| *x != b' ').collect();
    (first, second)
}
```

That holds for an iterator of the crate as well. Its `next` is run, and so is what the library does
with it, as the loop that it is. What the closures leave from one item to the next is found like in
any other loop:

```rust
pub struct Fields<'a>(&'a [u8]);

impl<'a> Iterator for Fields<'a> {
    type Item = &'a [u8];
    fn next(&mut self) -> Option<&'a [u8]> {
        let (n, rest) = self.0.split_first()?;
        let (field, rest) = rest.split_at_checked(*n as usize)?;
        self.0 = rest;
        Some(field)
    }
}

/// ensures: ret.len() <= bytes.len()
pub fn firsts(bytes: &[u8]) -> Vec<u8> {
    Fields(bytes).filter(|field| field.len() > 1).map(|field| field[0]).collect()
}

/// ensures: ret.is_none_or(|n| n <= 1000)
pub fn total(bytes: &[u8]) -> Option<usize> {
    Fields(bytes).try_fold(0, |all, field| Some(all + field.len()).filter(|n| *n <= 1000))
}
```

A `variant` is a number that gets smaller each time around and so shows that the loop ends.
`for` loops do, and so do those where something simple is seen to get less. For another loop with
an `invariant` and without a `variant`, what the function promises is true *if* it returns, and the
report says so: `verified (…), if the loop at src/lib.rs:12:5 ends`.

## Calls

A function of the crate is run where it is called, with the values that it is called with. So
it needs no contract for its callers to be proved, and a contract that it has is not used.

A function without a body is known by its contract. Its precondition is checked at the call,
and what it `ensures` is believed:

```rust
unsafe extern "C" {
    /// requires: channel < 8
    /// ensures: ret <= 4095
    fn adc_read(channel: u8) -> u16;
}

/// ensures: ret <= 4095 * 8
pub fn sum_of_all() -> u16 {
    let mut sum = 0;
    for channel in 0..8 {
        sum += unsafe { adc_read(channel) };
    }
    sum
}
```

That is the way to say something of a function in a crate of somebody else as well: a wrapper of
yours whose body is not in the build, or a trait. One in another crate of [the
workspace](#several-crates) is run like one of the crate.

The contract of a method in a trait is a promise of every type that implements it. Each `impl`
is checked against it, and a call through `&dyn Trait` or a type parameter relies on it:

```rust
pub trait Sensor {
    /// ensures: ret <= 1000
    fn read(&self) -> u16;
}

pub struct Fixed(pub u16);

impl Sensor for Fixed {
    fn read(&self) -> u16 {
        self.0.min(1000)
    }
}

/// ensures: ret <= 2000
pub fn both(a: &dyn Sensor, b: &dyn Sensor) -> u16 {
    a.read() + b.read()
}
```

### Several crates

`cargo verif` compiles the crates of a workspace one after another, and leaves what it read of each
beside its library. A crate is checked together with all of those that it is built with: what they
have is run where this one calls it.

What another crate says of its own, in an `invariant:` or in the contract of a trait, is taken to be
true here and is checked with that crate. So all of them have to be checked, and the report has a
line for it: ``what `m` says of its own is checked there, not here``. With `--format json` they are
in the list `relies_on`.

A crate is left out where it cannot be told for certain which item a name in the MIR is for. Then
what it does is not known, as for any crate from elsewhere, and a line ``not read with this crate``
says why. The list `apart` has the same. It is so for a crate

- of the 2015 edition, or for which overflow is checked and for the other one it is not;
- that has a file or a module that was not read, or a macro or an attribute of a third crate which
  could make an item;
- that has an item at its root with the name of a crate, or of a type or a constant that a function
  has as a parameter.

And where a crate has a module `m` and is built with a crate `m`, `m::f` is not known: rustc prints
the same for both.

An `impl` of a trait of a crate that is left out may owe what the trait says, and where that crate is
checked it is taken to keep it. So each method with the name of one that has a contract there is
`NOT CHECKED` here, unless it is certainly of another trait.

### What a name in a contract is

No compiler sees a contract, so Verif looks up what is meant as Rust would. A method, a constant or a
field that is private elsewhere is passed over, and so is a method of a trait that is not in scope
where the contract is. A method that takes the value goes before one that takes a reference, the
type's own before that of a trait, and both before those of what the type derefs to.

A type is the one that Rust finds from there, by an import, by `Self` or in the module, and a type
parameter hides one of its name. A variant goes before a constant of that name.

Where it is not certain which one Rust would take, the contract is not read and says so: ``cannot
read contract `ret == s.t()`: `t` is not for everybody, and something else can be meant here``. A
contract cannot call a method by the path of its trait, as in `Tr::t(s)`.

### A type parameter with few types

A trait that code outside of the crate cannot name has all of its `impl`s in the crate. A generic
function that asks for it is checked once for each of them, with the body that the `impl` has, and
nothing has to be said about the trait:

```rust
mod sealed {
    pub trait Width: Copy {
        const MAX: u32;
        fn wide(self) -> u32;
    }

    impl Width for u8 {
        const MAX: u32 = 255;
        fn wide(self) -> u32 {
            self as u32
        }
    }

    impl Width for u16 {
        const MAX: u32 = 65_535;
        fn wide(self) -> u32 {
            self as u32
        }
    }
}

/// ensures: ret == a.wide() + b.wide() && ret <= 2 * W::MAX
pub fn total<W: sealed::Width>(a: W, b: W) -> u32 {
    a.wide() + b.wide()
}
```

A contract calls the methods of the trait and names its constants as the function does: `a.wide()`
is that of `Width`, whatever else a type has that is called so. Rust asks `&S` for a method before
it asks `S`: where a trait has an `impl` for a reference or a `Box` too, `s.m()` is refused unless
it is certain which of them is meant. A method that the trait provides is checked for each type that
does not have its own. The report says for which type something is wrong: ``with `W` = `u16`: …``.

That needs every type to be known for certain. A trait that is `pub` all the way up, or that is
exported again by a `pub use`, has types that nobody here has seen, and so has one with an
`impl<T: Other> Tr for T`. What is asked of the parameter besides, as in `W: Width + Hash`, is
looked up for each type, and where it is not certain that the type has it, a counterexample is
reported as undecided. More than 64 ways to choose the types are not tried.

### Code that the caller brings

Every other method of a type parameter is code that nobody has here, and so are what is behind a
`dyn Trait` and a closure or function that is an argument. What is shown of a function holds
whatever such code does: it can give back any value of its type, each time another one, and leave
any behind each `&mut` that it is given.

```rust
/// ensures: ret <= 200
pub fn capped<F: Fn(u8) -> u8>(f: F, x: u8) -> u8 {
    f(x).min(200)
}

/// ensures: ret.len() == xs.len() && xs.len() == old(xs.len())
pub fn both<T: Clone>(xs: &mut [T], change: impl Fn(&mut [T])) -> Vec<T> {
    change(xs);
    xs.to_vec()
}
```

An `impl<U: Copy> Tr for U` in the crate does not say what the methods of a `T: Tr` or a `dyn Tr`
do: the type can have the trait by another `impl`, here or in a crate that uses this one. It does
for a `T: Copy`, where nothing but the `impl` gives it the trait, and where a trait that nobody else
can name has no other.

Only that it does not panic is for whoever brings it to see to. A proof that needs it says of what:

```text
  capped      verified (1 obligation(s), 0 panic(s) ruled out), as long as `f` and the drop of `F`
              do not panic
```

A constant of a type parameter, `T::SIZE`, can be any one of its type as well, and the same one
wherever it is read. What the trait gives it is not what every type has. A contract can name it, so
`requires: T::SIZE > 0` says what a function needs of it.

A closure promises nothing, so what goes wrong for a value that one gives is a counterexample:
`f(..) = 255`. A trait may promise something in its documentation. Where it hangs on what one of its
methods gives, the function is `incomplete`, and an `ensures` over the method, in a trait of the
crate, is the way to say it.

A `&dyn Tr` that the function made itself of a reference does what the type behind it does:
in `let d: &dyn Sensor = &Fixed(7)`, `d.read()` is the one of `Fixed`.

It keeps [what is always true of a struct](#what-is-always-true-of-a-struct), as the rest of the
crate does, so it may only be given a value for which that holds.

A function of the library that compares does it by such code: `contains`, `starts_with`,
`ends_with`, `is_sorted`, `max` and `min`, a search and a sort of a `[T]`, and those that take a
closure where the function was given it. How often they ask, and in which order, the library does not
say, so no more is known than what holds for any answers: a slice has as many elements after a sort
as before, nothing is in an empty one, and one that starts with another is not shorter. Where a
search ends is not known at all. The library says so of a slice that is not in order, and whether
one is cannot be known here.

Such code can reach what it is given and nothing else. A call that gives it a raw pointer, or a
closure or a function of the crate, is refused: that one would be run in there. How long it takes is
for whoever brings it to say, so [each call of it is one step](#running-time).

### Sorting

A sort of any number of elements puts them in order, and they are the ones that were there before:

```rust
/// ensures: s.is_sorted() && old(s).iter().all(|x| s[0] <= *x)
pub fn in_order(s: &mut Vec<u32>) {
    s.sort();
}

/// requires: xs.iter().all(|x| !x.is_nan())
/// ensures: ret.is_none() || xs.iter().any(|x| Some(*x) == ret)
pub fn median(xs: &[f64]) -> Option<f64> {
    let mut all = xs.to_vec();
    all.sort_by(|a, b| a.partial_cmp(b).unwrap());
    all.get(all.len() / 2).copied()
}
```

A closure has to put any three of the elements in order and to panic for none of them. Without the
`requires`, `median` is refuted with a NaN.

Of up to eight elements it is known which one is where. Of more it is known that each is one of
those that were there, that each that was there is still there, and that the next one is not less.
How often one is there is not known, and neither is which of two equal ones comes first. So what goes
wrong only for more is `incomplete`, as is what needs more than that to be shown: that the sum is
the same, or that two sorts in a row leave what one does.

How long a sort takes the library says as `O(n log n)`, and that is no number. So a function that
sorts a slice of any length has no bound on its [steps](#running-time), and none that is linear.

### A function that calls many others

A call of a function of the crate is run like the rest, so nothing has to be written over a helper
for its callers to know what it does. Where that makes more paths than are followed, each large
function that is called, one with a loop or with many blocks, is proved once by itself, with its own
contract, and its callers are told what was shown: that it ends and does not panic, what its
contract says and how long it takes. So this is proved, though the seven calls have more paths
together than anybody can go through:

```rust
fn field(s: &[u8], at: usize) -> Result<usize, u8> {
    let mut i = at;
    while i < s.len() {
        match s[i] {
            b'0'..=b'9' | b'.' => i += 1,
            b'\\' if i + 1 < s.len() => i += 2,
            b',' | b' ' => return Ok(i + 1),
            c => return Err(c),
        }
    }
    Ok(i)
}

/// ensures: true
pub fn record(s: &[u8]) -> Result<usize, u8> {
    let name = field(s, 0)?;
    let from = field(s, name)?;
    let to = field(s, from)?;
    let price = field(s, to)?;
    let tax = field(s, price)?;
    let sum = field(s, tax)?;
    field(s, sum)
}
```

What the function gives is anything then that its contract does not rule out, and so is what it can
write. Of a struct behind a `&mut` that is only the fields that it can write to: a scanner that a
method moves on still goes over the same text. A `struct` has [what is always true of
it](#what-is-always-true-of-a-struct) afterwards. A caller that needs more than that is
`incomplete`, and an `ensures` over the helper says it.

### A panic that is meant

A function that gives what an index leads to panics for one that leads nowhere. That is what its
documentation says, as it does of `v[i]`. Its callers have an index that they got from the same
place, and to show that in each of them would take a contract over every one. `panics_if:` says it
once:

```rust
pub struct Arena<T> {
    items: Vec<T>,
}

#[derive(Clone, Copy)]
pub struct Id(u32);

impl<T> Arena<T> {
    /// Gives what was put there.
    ///
    /// panics_if: id.0 as usize >= self.items.len()
    pub fn get(&self, id: Id) -> &T {
        &self.items[id.0 as usize]
    }
}

pub fn sum(a: &Arena<u8>, x: Id, y: Id) -> u16 {
    u16::from(*a.get(x)) + u16::from(*a.get(y))
}
```

`Arena::get` is shown to panic for no other input. `sum` is `verified (…), as long as `Arena::get`
does not panic`: nothing else goes wrong in it, and whether both are of this arena is for whoever
calls it. Where a function makes sure of that itself, as with an `if`, the report does not say so.

Only the inputs are meant that the clause is true for. For any other a panic in `Arena::get` is one
like all others, as where a closure that the caller gives it divides by zero. And where the clause is
true for all that the caller can give it at some place, the call is a mistake, and the caller is
`FAILED`.

- It is the function with the clause that the report names, and not the one that it calls and that
  panics for it. With `--format json` the name is in the list `as_long_as`.
- Of several clauses each is a reason to panic. What the function `ensures` is true where it returns.
- It is no `requires`, which every caller has to show. To say that an input is a mistake that no
  caller makes, and to have that checked, write `requires`.
- A panic in a clause of a contract makes it meaningless, whatever function it is in.
- In a trait it is for every `impl`, each of which is checked, and a call through a `dyn` or a type
  parameter is good as long as the method does not panic.
- It cannot be over a function with a `decreases:`, or one that runs code which the caller brings:
  when that panics is not for this function to say.

### Recursion

A function that calls itself needs nothing written over it when something gets smaller with each
call that `verif` can find: a number, the length of a slice, the distance of two numbers, the sum of
two of these, or how much of a list or a tree there is left:

```rust
pub struct Tree {
    value: u32,
    left: Option<Box<Tree>>,
    right: Option<Box<Tree>>,
}

impl Tree {
    /// ensures: true
    pub fn insert(&mut self, value: u32) {
        let side = if value < self.value { &mut self.left } else { &mut self.right };
        match side {
            Some(tree) => tree.insert(value),
            None => *side = Some(Box::new(Tree { value, left: None, right: None })),
        }
    }
}

/// ensures: true
pub fn sum(s: &[u8]) -> u32 {
    match s {
        [] => 0,
        [first, rest @ ..] => sum(rest).wrapping_add(*first as u32),
    }
}
```

That shows that such a function ends and does not panic, and it is what a caller knows of it. What
it gives is anything then, and so are the places and the fields that it can write to. A `decreases`
clause and an `ensures` say
more. The call has the contract and not the body, there and in every caller:

```rust
/// decreases: b
/// ensures: ret <= a || b != 0 && ret <= b
pub fn gcd(a: u32, b: u32) -> u32 {
    if b == 0 { a } else { gcd(b, a % b) }
}

pub enum Expr {
    Number(u32),
    Sum(Box<Expr>, Box<Expr>),
}

/// decreases: e
/// ensures: ret % 2 == 0
pub fn twice(e: &Expr) -> u32 {
    match e {
        Expr::Number(n) => n.wrapping_mul(2),
        Expr::Sum(a, b) => twice(a).wrapping_add(twice(b)),
    }
}
```

The clause names a number that is not negative, or an argument that is a tree: of its boxes, and of
the elements of its `Vec`s, there have to be fewer in the call. What a `&` in a struct leads to is
not counted, since that can lead back to where it was.

Two functions that call each other are proved where one of them is smaller in its own call through
the other. A call whose arguments did not get smaller is run, and a function can be in eight of its
own.

## What is always true of a struct

An `invariant` over a `struct` is true of every value of it that a function is given, so that no
method has to require it:

```rust
/// invariant: self.len <= CAP
pub struct Stack<const CAP: usize> {
    items: [u32; CAP],
    len: usize,
}

impl<const CAP: usize> Stack<CAP> {
    pub fn new() -> Self {
        Stack { items: [0; CAP], len: 0 }
    }

    /// ensures: ret == (old(self.len) < CAP)
    pub fn push(&mut self, x: u32) -> bool {
        if self.len == CAP {
            return false;
        }
        self.items[self.len] = x;
        self.len += 1;
        true
    }

    /// ensures: ret.len() == self.len
    pub fn as_slice(&self) -> &[u32] {
        &self.items[..self.len]
    }
}

/// requires: CAP <= 1000
/// ensures: ret <= CAP * 2
pub fn both<const CAP: usize>(a: &Stack<CAP>, b: Option<&Stack<CAP>>) -> usize {
    a.len + b.map_or(0, |b| b.len)
}
```

In return, every function has to keep it. Whatever makes such a value or can change one of the
fields that it is about is checked, with a contract or without: `new` and `push` above, and also a
function that a macro or a `#[derive(…)]` makes, a constant, one that is given a
`Vec<Stack<4>>`, and one that has a value made or changed by code that does not know the struct: a
generic function with `unsafe` in it, or one in another language. The invariant has to hold

- of what the function returns, and of what is behind each `&mut` and raw pointer that it was
  given, however deep it is in there;
- whatever is written later through a `&mut` that the function gives out. A method that returns
  `&mut self.len` is refuted, and one that returns `&mut self.items` is not.

In the middle of a function it need not hold. A private function that is only called there says
so, with the name of the struct. It is run where it is called, so it owes nothing, and on its own it
gets nothing either:

```rust
/// invariant: self.used <= self.room
pub struct Budget {
    used: u32,
    room: u32,
}

impl Budget {
    /// breaks: Budget
    /// requires: self.used <= u32::MAX - n
    fn take(&mut self, n: u32) {
        self.used += n;
    }

    /// ensures: ret == (old(self.used) as u64 + n as u64 <= self.room as u64)
    pub fn try_take(&mut self, n: u32) -> bool {
        if n > self.room - self.used {
            return false;
        }
        self.take(n);
        true
    }
}
```

What else there is to know:

- No field that it is about may be `pub`, since code outside the crate could set it to anything.
  `pub(crate)` is fine.
- No trait of another crate may say that any bytes are such a value, as `unsafe impl bytemuck::Pod`
  does. Code outside the crate could make one that no function here has made. A macro of another
  crate could write that too, so none may be given the name of the struct or of a type that has one
  in it.
- It is about the value alone, with its methods and constants: `self.ok()`, `Self::MAX`. What a
  `Cell`, an atomic or a raw pointer leads to can change behind its back and is refused.
- A loop that changes the struct needs nothing written over it, if each round leaves the invariant
  as it was.
- What a clause calls that uses a raw pointer has to be defined there, as `self.as_slice()` is where
  the invariant says that enough was written. Where that cannot be shown, the function is
  `incomplete`.
- A value that goes where it cannot be followed, such as into a `RefCell` that the function was
  given or a closure that is returned, makes the function `incomplete`.
- It holds between calls as long as none of them panics. After a panic that was caught, a struct
  can be left as it was in the middle of a function.
- With `--function` or the name of a file, the report says which functions were not checked that
  could break it.

### Where none is written

There is no `Ring` with a `len` of more than `N`, and where nobody says so that is found out:

```rust
pub struct Ring<const N: usize> {
    cells: [u8; N],
    head: usize,
    len: usize,
}

impl<const N: usize> Ring<N> {
    pub fn new() -> Self {
        Ring { cells: [0; N], head: 0, len: 0 }
    }

    /// ensures: ret == (old(self.len) < N)
    pub fn push(&mut self, x: u8) -> bool {
        if self.len == N {
            return false;
        }
        self.cells[(self.head + self.len) % N] = x;
        self.len += 1;
        true
    }

    /// ensures: ret.is_none() == (old(self.len) == 0)
    pub fn pop(&mut self) -> Option<u8> {
        if self.len == 0 {
            return None;
        }
        let x = self.cells[self.head];
        self.head = if self.head + 1 == N { 0 } else { self.head + 1 };
        self.len -= 1;
        Some(x)
    }

    /// ensures: ret + self.len == N
    pub fn free(&self) -> usize {
        N - self.len
    }
}
```

Where a function is not verified that is given a struct, or that gives one to code that is not here
as `&mut`, clauses are guessed of the fields that are
not `pub` and that hold a number without a sign or a row of elements: that a number is at most as
large as a row is long, or smaller, or as another number at most, or not 0, that a row is as long as
another one, that a number is a place in a text between two of its characters, and of a
`[MaybeUninit<T>; N]` how much of it was written. They are taken to be true
wherever such a value is, as an `invariant` that is written would be. Those that some function does
not keep are struck out, until each that is left is kept by all that could break one. The report
says which these are:

```text
  every `Ring` has `self.len <= self.cells.len()`, `self.head < self.cells.len() || self.head == 0`: all that can change one keeps it
```

- It is true after a panic that somebody caught as well. Of a struct with a method that does
  `self.lo += n; self.hi += n;` it is not found that `self.lo <= self.hi`, for the second of these
  can overflow when the first is done. If `hi` goes first, it is.
- An `unsafe` function that does not keep it whatever it is given, such as a `set_len`, leaves it to
  those who call it. The report names it, and the calls in the crate are checked.
- It is true of what a function of the crate gives to another one, too, and not only of what it
  leaves. One that makes a `Ring { len: 9, .. }` only to ask it for `free()` is enough for a clause
  to be struck out.
- A private function that is only called while the struct is not as it has to be is run where it is
  called, as if it said `breaks`. On its own it is run on a struct with anything in it.
- Nothing is found where one of the functions that could break it is not understood, or where
  nothing in the crate makes such a struct. Then an `invariant` that is written says which of them
  it is.
- To a struct with an `invariant` nothing is added.
- The search takes no longer than all that was done before it, or than one function may take. With
  `--no-search` there is none.

## Running time

`steps` is a bound on how long a function runs, for every input there is. A **step** is one
round of a loop, one call of a function that has a body or a contract in the crate, or one
element that a function of the library goes over. What happens between two steps is at most the
text of the program, once, so a function whose steps are linear takes linear time.

```rust
/// steps: s.len()
pub fn sum(s: &[u32]) -> u32 {
    let mut t = 0u32;
    for x in s {
        t = t.wrapping_add(*x);
    }
    t
}

/// steps: a as usize + b as usize + 1
pub fn common(a: u32, b: u32) -> u32 {
    let (mut a, mut b) = (a, b);
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// requires: s.len() <= 1000
/// steps: s.len() * s.len() + 2 * s.len()
pub fn unique(s: &[u32]) -> Vec<u32> {
    let mut v: Vec<u32> = Vec::new();
    spec! {
        invariant: i <= s.len() && v.len() <= i,
        invariant: steps() <= i * s.len() + i,
    }
    for i in 0..s.len() {
        if !v.contains(&s[i]) {
            v.push(s[i]);
        }
    }
    v
}
```

With `steps: 4 * s.len()` the last one fails, for the search through `v` is a loop as well,
though none is written there: `s.len() = 12`, with twelve elements that take longer. Time that
hides in a closure, a clone, a comparison of two slices, `remove(0)` or the drop of a
`Vec<String>` is found in the same way. That is so wherever it is dropped: by `ok_or(v)`, which has
no use for it, with the closure that took it along, or by `v.into_iter().take(1)`, which leaves the
rest.

`cargo verif --linear` asks it of each function that it checks, with nothing written at all. It
looks for a bound that is linear in the lengths and the numbers that the function is given, and in
how many items its iterators have left, and proves it:

```text
  sum      verified (0 obligation(s), 0 panic(s) ruled out), steps() <= 2 * s.len() + 16
  pairs    incomplete (1 reason(s))
      - no bound on its steps was found that is linear in `s.len()`; with s.len() = 5 it can take
        more than 2 * s.len() + 16
```

A function that has a reason to take longer says so with a `steps` of its own, and is measured
by that. With `--all-functions` it is every function of the crate, with what a `derive` or
another macro wrote. A generic function that is checked [for each of a few
types](#a-type-parameter-with-few-types) has a bound for each, if there is none for all of them.

What the number means:

- The bound is computed without overflow, and has to be a number that is not negative.
- `steps()` is the number itself. It can be compared with a number, in an `ensures` and in an
  `invariant` of a loop, where it counts from the start of the function. An invariant about it is
  needed where a round of the loop does not take a constant number of steps.
- A library function counts for as many elements as it looks at when it takes longest: `contains`
  for all of them, a binary search for 64. For one whose cost is not known here no bound is
  proved. How often a sort compares is not said by the library. For up to 64 elements it is taken
  to be no more than each with each, and a bound that is less than that is `incomplete`.
- A function of a text counts for each byte that it looks at, and for each call of a closure that
  it is given: `find`, `trim`, `parse`, `chars().count()`. `next` of a `split` counts for the piece
  that it gives, so a loop over all of them is linear. `format!` counts for what it writes.
- To print a number counts for nothing, and a text or a `Vec` for what is in it. A `fmt` of the
  crate is run, and its rounds are counted. What a `Formatter` writes to came with it, so each call
  of a method of one that a function is given is a step besides, and so is `write!` to a `W: Write`
  that the caller brings. `write!` to a writer of the crate is followed where its text is known, and
  has no number of steps otherwise.
- `next` and `nth` of a `filter`, and of what else leaves items out, count for all that they go
  over, also where they find none and a `chain` goes on with its second part. So does a `step_by`,
  for the item that it gives and those in front of it, unless it is a slice or a range that it
  steps through.
- What an iterator is asked for and does not give counts as well: `x.iter().map(f).zip(y).rev()`
  calls `f` for all of `x`, however short `y` is, and `map(f).take(2).next_back()` for all but one.
- A call of [code that the caller brings](#code-that-the-caller-brings) is one step, whatever it
  does, and the report says of what that is so:

  ```text
    any         verified (1 obligation(s), 0 panic(s) ruled out), steps() <= 2 * s.len() + 1, where
                each call of `f` is one step
  ```

  So the number says how often a function calls what it is given. That is `f(x)`, a `clone`, an
  `==` or an `add` of a `T`, and `next` of an iterator. A method that has a body in its trait, as
  `count` has, goes on for as long as that does, and is not known. Nor is it known how often such
  code calls a closure or a function of the crate that it is given in turn. A `T` that is dropped is
  nothing by itself, and one step for each in a `Vec<T>`.
- `push` counts for nothing, and neither does allocating. A `Vec` moves its elements when it
  grows, which is as much work as the elements that were added, all of them together.
- Whatever the types say is a constant: copying a `[u8; 4096]` is one thing to do. In
  `[u8; N]` it is `N` steps to fill it.
- A loop that is not shown to end has no number of steps, whatever it is compared with.
- It says nothing of caches, of memory, or of seconds.

## `unsafe` code

A raw pointer that a function makes is followed: into a variable, an array, a slice, a `Vec` with
the room behind its elements, or what a `Box` owns. Each use of one is checked, and one that Rust
calls undefined is reported like a panic is, with an input:

```rust
/// requires: xs.len() > 0
/// ensures: ret == xs[xs.len() - 1]
pub fn last(xs: &[u32]) -> u32 {
    let p = xs.as_ptr();
    unsafe { *p.add(xs.len()).sub(1) }
}
```

Without the `requires` this is `FAILED: undefined behaviour: a raw pointer is moved out of what it
points into — xs.len() = 0`.
What is checked is that a pointer

- stays in what it was made from, or right behind it, as `add`, `sub` and `offset` ask for;
- is used only for what is there: not behind the end, not in what was freed or has moved, and not
  where nothing was written yet. The same goes for a reference that was made of one, unless it is to
  no bytes at all, as `&[]` is;
- is not written through if it was made of a `&`, or of a variable that is not `mut`;
- is aligned where it has to be, also in a `#[repr(packed)]` struct;
- frees nothing twice. What `ptr::read`, `ptr::copy`, `assume_init_read` or `from_raw_parts` make
  owns the same as what it was made of, so only one of the two may be dropped, returned or given to
  other code, and the other one has to be forgotten or written over. A `T` can be a `Box`, so the
  same goes for it unless it is `Copy`. A safe function has to leave each value that it was lent
  with one owner. An `unsafe` one need not, as whoever calls it has to know what it does. Code that
  only sees one of the two can change a cell in it, and then the other one is of what is not there
  any more. So `f(&x)` between `let y = ptr::read(&x)` and `mem::forget(x)` has no proof for any
  `T`. Of a copy of an `Rc` or of a cell, and where a loop does not leave each value with one owner
  in every round, the function is `incomplete`;
- makes no reference that lives longer than what it leads to. Neither does `mem::transmute`. Such a
  reference may not be used, copied, returned or given to anybody. Where one is left behind a
  pointer or in a cell, or a call that is not followed could have looked at one, the function is
  `incomplete`. So it is with a raw pointer that is made of what such a call gave or what a round of
  a loop left, where nobody can tell which place that leads to, and with such a reference that is
  made to live longer, where one of the places can be in a cell or an `Rc`;
- goes to `copy_nonoverlapping` only with places that do not overlap;
- leaves no place without a value that has to have one, as a `*mut T` that is cast to a
  `*mut MaybeUninit<T>` can.

`as_ptr`, `as_mut_ptr`, `add`, `sub`, `offset`, `wrapping_add`, `offset_from`, `cast`, `read`,
`write`, `read_unaligned`, `write_unaligned`, `copy`, `write_bytes`, `ptr::swap`, `ptr::replace`,
`mem::transmute_copy`,
`slice::from_raw_parts`, `Vec::set_len`, `Vec::from_raw_parts`, `Box::into_raw`, `Box::from_raw`,
`drop_in_place`, and `MaybeUninit`, `ManuallyDrop` and `NonNull` are modelled. An integer is read
as others of another size out of the bytes that it has in memory, in the order of the target.

A `#[repr(C)]` or `#[repr(transparent)]` struct whose fields are all of one type is those fields in
a row, and a pointer to it can be cast to one to an array, to its first field, or to another struct
that begins like it. A pointer to a slice of them can go to the parts, and the other way round:

```rust
#[repr(C)]
pub struct Rgb {
    pub r: u8,
    pub g: u8,
    pub b: u8,
}

/// ensures: ret.len() == bytes.len() / 3
/// ensures: (0..ret.len()).all(|i| ret[i].g == bytes[3 * i + 1])
pub fn pixels(bytes: &[u8]) -> &[Rgb] {
    unsafe { core::slice::from_raw_parts(bytes.as_ptr().cast(), bytes.len() / 3) }
}
```

Numbers of the same size are also seen as each other: a `u16` as an `i16`, an `f32` as a `u32`. What
Rust promises nothing of is not looked into: a struct without `repr(C)`, one with a gap, an owner,
and what would have to be a valid `bool` or `char`.

`mem::transmute` makes a number, a `bool`, a `char` or an enum without fields of the bytes of
another one, and what is no value of the type is reported: `transmute::<u8, bool>(x)` needs an
`x < 2`. Between types that differ only in a lifetime or in what `MaybeUninit` and `ManuallyDrop`
wrap, the value stays what it is, and between types that are laid out alike it has the same parts.
So have numbers that are of another size, as in `transmute::<[u8; 4], u32>(x)`.
Any other `transmute`, and a read of a field of a `union`, leaves the function `incomplete`.

A clause can compare raw pointers, and use `is_null()`, `add(n)`, `sub(n)`, `offset_from(q)`,
`p as usize`, `xs.as_ptr()` and `v.capacity()`.

### How much of a row was written

Reading a `MaybeUninit` that nobody wrote is undefined, and nothing in its type says whether
somebody did. `written(x)` in a clause says so of one, or of each element of an array or a slice of
them. In the `invariant` of a struct it is what a vector in an array hangs on:

```rust
use std::mem::MaybeUninit;

/// invariant: self.len <= CAP
/// invariant: written(self.items[..self.len])
pub struct ArrayVec<T, const CAP: usize> {
    len: usize,
    items: [MaybeUninit<T>; CAP],
}

impl<T, const CAP: usize> ArrayVec<T, CAP> {
    /// ensures: ret.is_ok() == (old(self.len) < CAP)
    pub fn push(&mut self, x: T) -> Result<(), T> {
        if self.len == CAP {
            return Err(x);
        }
        self.items[self.len].write(x);
        self.len += 1;
        Ok(())
    }

    /// ensures: ret.is_some() == (old(self.len) > 0)
    pub fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        Some(unsafe { self.items[self.len].assume_init_read() })
    }

    /// ensures: ret.len() == self.len
    pub fn as_slice(&self) -> &[T] {
        unsafe { std::slice::from_raw_parts(self.items.as_ptr().cast(), self.len) }
    }
}
```

That holds for each `T` and each `CAP`. A `push` that forgets to write is refuted, with `CAP = 1,
self.len = 0, written(self.items[0]) = false`. What is `written` there belongs to the struct. So a
`pop` that does not count down is `incomplete`, as the next one gives the same element once more. A
loop that fills such a row, or what is behind a `Vec` before a `set_len`, needs nothing written over
it when it goes from one end to the other.

Two `&` that a function is given can lead to one place, and where `std::ptr::eq(a, b)` holds, there
is one value in it. That is known of a whole number, `bool`, struct or enum, of the cells in it, and
of what the references in it lead to. Of parts of what the function is given, and of what raw
pointers lead to, it is not: what is only wrong because two of them have something in common is
`incomplete`.

### A pointer that a function is given

It is an address, which can be null, and can be compared with another one: that `NonNull::new(p)` is
`None` just where `p.is_null()` needs nothing said about `p`. Where it leads is not known until a
clause says so, and what reads there is `incomplete`. `valid(p, n)` in a `requires` means what the
documentation of `slice::from_raw_parts` asks for, and for a `*mut T` or a `NonNull<T>` what that of
`from_raw_parts_mut` does: `n` values in a row, all written, aligned, and reached by nobody else in
a way that would change them, or that would read what may be changed here. `*p` in a clause is the
value that is there.

```rust
/// requires: valid(p, n) && n > 0
/// ensures: ret == *p.add(n - 1)
pub unsafe fn last(p: *const u32, n: usize) -> u32 {
    unsafe { *p.add(n - 1) }
}

/// requires: out.is_null() || valid(out, 1)
/// ensures: out.is_null() || *out == x
pub unsafe fn answer(out: *mut u32, x: u32) {
    if !out.is_null() {
        unsafe { *out = x }
    }
}

pub struct Cursor {
    pub at: *const u8,
    pub end: *const u8,
}

impl Cursor {
    /// requires: valid(self.at, self.end.offset_from(self.at) as usize)
    /// ensures: ret.is_none() == (old(self.at) == self.end)
    pub unsafe fn next(&mut self) -> Option<u8> {
        if self.at == self.end {
            return None;
        }
        let byte = unsafe { *self.at };
        self.at = unsafe { self.at.add(1) };
        Some(byte)
    }
}
```

It is a condition for the caller to keep, as every `requires` is. A function of the crate that takes
a raw pointer is run where it is called, so what counts there is the pointer that it gets, and not
the clause. Two `*const` can lead to one place, so nothing may be written behind one, and a
function that does is `incomplete`. What is behind a `*mut` is apart from everything else.

### What the compiler is promised

`assert_unchecked(c)`, `unreachable_unchecked()`, and `unwrap_unchecked` of an `Option` or a
`Result` have to be shown to be right, as an `unwrap` has. What they promise is known from there on.

### What is not looked at

Not checked is that references are apart from each other, which a `&mut` made from a raw pointer
can break, and what a value of a type may be, such as that a `bool` is 0 or 1. Two cells of
different types are [taken to be apart](#cell-and-refcell) where no safe function gives out the one
as a part of the other.

## Floating point

`f32` and `f64` are computed as Rust does, bit by bit and with every rounding, and a clause is
about those numbers and not about the real ones:

```rust
pub struct Filter { pub mean: f32 }

impl Filter {
    /// requires: self.mean.abs() <= 1000.0 && x.abs() <= 1000.0
    /// ensures: self.mean.abs() <= 1000.0
    pub fn add(&mut self, x: f32) {
        self.mean += 0.125 * (x - self.mean);
    }
}

/// requires: raw <= 4095
/// ensures: (-50.0..=150.0).contains(&ret)
pub fn celsius(raw: u16) -> f32 {
    f32::from(raw) * (200.0 / 4095.0) - 50.0
}

/// ensures: ret <= 4095
pub fn duty(x: f32) -> u16 {
    (x.clamp(0.0, 1.0) * 4095.0).round() as u16
}
```

An argument can be a NaN or infinite. `x.clamp(0.0, 1.0)` is not between 0 and 1 for a NaN, so
that needs `requires: !x.is_nan()`.

Rust leaves two things open, and a proof holds whichever way they go. The one is the sign and the
payload of a NaN that is computed, the other which zero `max`, `min` and `clamp` give of `0.0` and
`-0.0`. A function whose result depends on one of them, by way of `to_bits` or
`is_sign_negative`, has a counterexample or is `incomplete`.

The operators, comparisons, `as`, `From`, `abs`, `signum`, `copysign`, `recip`, `sqrt`, `floor`,
`ceil`, `trunc`, `round`, `round_ties_even`, `fract`, `rem_euclid`, `min`, `max`, `clamp`,
`next_up`, `next_down`, `partial_cmp`, `total_cmp`, `is_nan` and its like, the conversions to and
from bits and bytes, and the constants of `f32`, `f64` and `consts` are modelled. `mul_add` is
not, nor is a function whose last digits Rust does not promise, such as `sin`, `exp` or `powi`.

A sum of many numbers, or a claim that two ways to compute something agree to the last bit, can be
too much for the engine. Limits in `requires` help here most of all.

## A `static`, and atomics

A `static` that nobody can write to has the value that it was given. An atomic can have any value
each time it is looked at, whether it is in a `static` or behind a `&`: another thread may have
written there since. So what is proved holds with any number of threads, and with an interrupt
handler between any two steps.

```rust
use std::sync::atomic::{AtomicU32, Ordering};

static NEXT: AtomicU32 = AtomicU32::new(0);
static DAYS: [u8; 3] = [31, 28, 31];

/// requires: slots > 0
/// ensures: ret < slots
pub fn next_slot(slots: u32) -> u32 {
    NEXT.fetch_add(1, Ordering::Relaxed) % slots
}

/// requires: month < 3
/// ensures: ret >= 28
pub fn days(month: usize) -> u8 {
    DAYS[month]
}
```

`load`, `store`, `swap`, `compare_exchange`, and `fetch_add` and the like are modelled, and an
`Ordering` that they panic for is found. What goes wrong only for another value than the one that
a `static` starts with is `incomplete`, and not a counterexample. A `static mut` and a cell in a
`static` are not modelled.

No other thread has an atomic that the function made, that it was given by value, or that it has a
`&mut` to. So what is in it is known, as in a variable, and a contract can say what `x.load(order)`
is. That ends where code that is not here is given a `&` to it.

```rust
use std::sync::atomic::{AtomicUsize, Ordering};

/// ensures: ret == words.len()
pub fn count(words: &[&str]) -> usize {
    let seen = AtomicUsize::new(0);
    words.iter().for_each(|_| {
        seen.fetch_add(1, Ordering::Relaxed);
    });
    seen.into_inner()
}

/// ensures: hits.load(Ordering::Relaxed) == 0
/// ensures: ret == old(hits.load(Ordering::Relaxed))
pub fn take(hits: &mut AtomicUsize) -> usize {
    std::mem::take(hits.get_mut())
}
```

Of a `static` that nobody outside the crate can name it is known what there can be in it, if all
that the crate does with it is to `load` it and to `store` a constant there, or one for each way
through a function. That is how code keeps what it found out about the processor: as a number for
it, or as a pointer to a function, `static FN: AtomicPtr<()> = AtomicPtr::new(detect as *mut ())`.
A contract has to hold with each of these. What needs a feature of the processor is there on others
too, if nothing asked for the feature before it was stored.

Whoever has an address can write there. So where a raw pointer to something was stored in an atomic,
or made a number with `as usize`, the function is `incomplete` from the next atomic on that others
have, and from the next call of code that is not here. `addr()` gives nothing away, and neither does
a pointer that nothing may be written through, as one that was made of a `&`.

## `Cell` and `RefCell`

Both are written behind a `&`, so a function can find something else in one than what it left there.
`verif` keeps track of who can have done that. A contract reads `c.get()` of a `Cell` of what is
`Copy`, and `*r.borrow()` of a `RefCell`, where `r.try_borrow().is_ok()` and
`r.try_borrow_mut().is_ok()` say who has borrowed it:

```rust
use std::cell::{Cell, RefCell};

pub struct Ids {
    next: Cell<u32>,
    given: RefCell<Vec<u32>>,
}

impl Ids {
    /// requires: self.next.get() < u32::MAX && self.given.try_borrow_mut().is_ok()
    /// ensures: ret == old(self.next.get()) && self.next.get() == ret + 1
    /// ensures: self.given.borrow().len() == old(self.given.borrow().len()) + 1
    /// steps: 1
    pub fn fresh(&self) -> u32 {
        let id = self.next.get();
        self.next.set(id + 1);
        self.given.borrow_mut().push(id);
        id
    }
}

/// ensures: ret == 1 || ret == 2
pub fn either(a: &Cell<u8>, b: &Cell<u8>) -> u8 {
    a.set(1);
    b.set(2);
    a.get()
}

/// requires: !std::ptr::eq(a, b)
/// ensures: ret == 1
pub fn the_first(a: &Cell<u8>, b: &Cell<u8>) -> u8 {
    a.set(1);
    b.set(2);
    a.get()
}
```

- **Two that a function is given can be one.** That `either` gives 1 is refuted with `` `a` and `b`
  are one = true ``. For a panic, `--emit-test` writes the call with one cell in both places.
  `std::ptr::eq` in a contract rules it out, or asks for it. For cells further down, as `a.x` and
  `b.x`, it takes more to make them one, so what goes wrong only then is `incomplete`.
- **[Code that the caller brings](#code-that-the-caller-brings) can write in each cell that it can
  get at**: those that the function was given, and one that it made itself once it was shown that,
  or once that was left where such code can find it, as in `out.set(Some(&c))`. A callee with a
  contract, or one that calls itself, can write in all that it is given.
- **What is in a `RefCell` stays as it is as long as the function has a `Ref` or a `RefMut` of it.**
  Where it panics, because it is borrowed already, a `requires` has to rule that out, or
  `try_borrow` has to ask.
- **A raw pointer to what is in a cell** is only followed where that stays there: in a cell behind
  a `&` that the function was given, with no `enum` and no other cell around it, and to read. In
  any other cell the value can be moved, freed or replaced before the pointer is used, so the
  function is `incomplete`. The same goes for a `&` that a `transmute` makes live longer.
- Loops need nothing written over them for most of what they do to a cell, as for a variable.
- Which cells can be one is said by their types, too. A `Cell<u8>` can be a part of a `Cell<[u8;
  4]>`, since `as_array_of_cells` gives those out, but not of a `Cell<Option<u8>>`. A `RefCell` is
  taken to be borrowed fewer than 2<sup>62</sup> times.
- The [`invariant:` of a struct](#what-is-always-true-of-a-struct) cannot be about what is in a
  cell.

An `UnsafeCell` can be made, and read by who has it alone: `new`, `get_mut` and `into_inner`. Its
`get` gives a raw pointer, and a function that calls it is `incomplete`.

Not known are a cell of a slice or a `Vec` that the function is given, one in a `static`,
`Cell::from_mut`, `as_ptr` and `OnceCell`. One in an `Rc` is a cell like any other.

## `Rc`, `Arc` and `Weak`

`verif` counts them. A contract can ask for `Rc::strong_count(&a)`, `Rc::weak_count(&a)` and
`Rc::ptr_eq(&a, &b)`, and for what is in one with `*a` or `a.field`:

```rust
use std::rc::{Rc, Weak};

pub struct Node {
    value: u32,
    parent: Weak<Node>,
}

/// ensures: ret == Rc::strong_count(parent)
pub fn child(parent: &Rc<Node>, value: u32) -> usize {
    let child = Node { value, parent: Rc::downgrade(parent) };
    child.parent.strong_count()
}

/// ensures: *ret == value && Rc::strong_count(&ret) == 1
pub fn alone(value: u32) -> Rc<u32> {
    let first = Rc::new(value);
    let second = first.clone();
    drop(first);
    second
}

/// requires: **at < 1000
/// ensures: ret == old(**at) + 1 && Rc::strong_count(at) == 1
pub fn more(at: &mut Rc<u32>) -> u32 {
    *Rc::make_mut(at) += 1;
    **at
}

/// requires: !Rc::ptr_eq(&a, &b)
/// ensures: ret == old(Rc::strong_count(&b))
pub fn the_other_stays(a: Rc<u8>, b: Rc<u8>) -> usize {
    drop(a);
    Rc::strong_count(&b)
}
```

- **How many there are of one that a function is given is not known.** There are as many as the
  function can see, and up to 2<sup>62</sup> others. A counterexample says how many it takes: `` how
  many other `Rc`s there are of `a` = 1 ``. `--emit-test` makes them with `clone` and forgets them.
- **Two that a function is given can be one**, as for [cells](#cell-and-refcell). Without its
  `requires`, `the_other_stays` is refuted that way.
- **What is in one is dropped with the last of them**, and its destructor runs there. Where a given
  one may be the last, what it has goes too, which can be another one that the function has: after
  `drop(p)` it is only known how many there are of `q` if `p` was not the last one, or if nothing
  that `p` has can lead to `q`. What hangs on the rest is `incomplete`.
- **[Code that the caller brings](#code-that-the-caller-brings) can keep an `Rc` that it is given**,
  and clone one that it is lent. Of an `Arc` that somebody else can have, how many there are can
  change at any time, so a contract cannot ask for that unless nobody else has one.
- **Two are equal if what is in them is.** A `PartialEq` that somebody wrote for that is run. Rust
  does not say whether an `Rc` of what is `Eq` is asked at all when it is compared with itself, so
  both ways have to be right. Whether `Vec::retain` drops one element before it asks about the next
  is not said either, and is `incomplete` where that shows.

There are `new`, `from`, `default`, `clone`, `downgrade`, `upgrade`, `get_mut`, `make_mut`,
`try_unwrap`, `into_inner` and `unwrap_or_clone`, for what has a size and for `Rc<[T]>`, `Rc<str>`
and `Rc<dyn Trait>`. Not known are `as_ptr`, `into_raw`, `from_raw` and `new_cyclic`, loops that
drop the `Rc`s in a `Vec` of any length, and [functions that call themselves](#recursion) on what is
behind an `Rc`.

## Reading a report

| | |
| --- | --- |
| `verified` | Every input that `requires` allows was covered, no panic can be reached, and every clause holds. |
| `FAILED: …` | An input for which something does not hold, with the line of the panic or the clause. The input was put into the formula again to check it. |
| `incomplete` | Something was not decided, and the reasons say what and where. The rest of the function was checked. |
| `skipped` | The contract could not be read, or the function needs something that is not modelled at all. |
| `NOT CHECKED` | There is a contract, but nothing was compiled that it is for. |
| `not in this build` | A `#[cfg]` leaves the function out. |

Only `verified` is a proof, and `cargo verif` exits with 0 only when everything is.

A counterexample names the arguments: `a = 2147483648, b = 0`. For a loop with an invariant it
is a state in the middle of the function, which may be one that no run gets to. Then the
invariant says too little. `--emit-test` writes the ones that panic as a `#[test]`.

A `verified` that ends in `as long as …` hangs on [code that the caller
brings](#code-that-the-caller-brings), or on a function that [says when it
panics](#a-panic-that-is-meant), and names it. With `--format json` it is the list `as_long_as`.
That of which each call is [one step](#running-time) is the list `one_step_each`. One that ends in
`if the loop at … ends` has a loop that [may go on for ever](#loops), and with JSON that is the list
`may_not_end`.

A line ``every `Stack` has …`` below the functions says what was [found to be true of a
struct](#where-none-is-written) and that a proof above rests on it. With JSON it is the list
`found`, and the functions that rest on it have the name of the struct in their list `given`.

One that ends in ``on a processor with `avx2` `` is for no other one: what is behind a
`#[target_feature]`, or a function of `core::arch` that not every machine has, was called, and
nothing in the function asked whether the processor has it. With JSON it is the list `processor`,
which is empty where `is_x86_feature_detected!` was asked before, where the function that is
checked has that `#[target_feature]` itself, and where the build is for such a machine
(`-C target-cpu`, `-C target-feature`).

A `requires` that no input satisfies is a failure and not a proof of everything, and so is a
callee that never returns if its contract is to be believed.

## When it does not decide

The engine decides words by their bits, and there are formulas that this is bad at: above all
the product or the quotient of two unknown numbers of 32 bits or more, when something has to be
known about its value. Each function gets ten seconds (`VERIF_TIME_BUDGET_MS` changes that),
and `incomplete` names the question that was not answered. What helps:

- Say in `requires` how large the numbers are. A product of two `u32` below 4096 is easy.
- Compute with a constant where there is one. Sums, comparisons, and products and quotients by
  constants are decided as arithmetic at any width: that `s / 3600`, `s / 60 % 60` and `s % 60`
  make `s` again takes no longer than that `i + 1 <= n`.
- Put the hard step in a function of its own, with a contract over fewer variables.
- Give an invariant instead of a high `unwind`, and an iterator instead of a loop.
- For `steps`, say in the `invariant` how many there were by then. What was found out about a
  loop is only what one round takes, times how often it can go round.

## The standard library

Its functions are not run, they are described here by what they are documented to do, panics
included. A call to one that is not on this list is `incomplete`.

- **Integers**: the operators and their traits; `wrapping_`, `checked_`, `saturating_` and
  `overflowing_` with `add`, `sub`, `mul`, `div`, `rem`, `neg`, `abs`, `shl`, `shr`, `pow`,
  `add_signed` and `add_unsigned` as far as they exist; `pow`, `abs`, `unsigned_abs`,
  `abs_diff`, `signum`, `div_euclid`, `rem_euclid`, `div_ceil`, `midpoint`, `ilog2`, `ilog10`,
  `next_multiple_of`, `is_multiple_of`, `is_power_of_two`, `next_power_of_two`, `count_ones`
  and the other counts, `rotate_left`, `rotate_right`, `swap_bytes`, `reverse_bits`, the
  conversions to and from bytes and byte orders, `min`, `max`, `clamp`, `cmp`, `is_negative`,
  `is_positive`, `cast_signed`, `cast_unsigned`, `From`, `Into`, `TryFrom` and `TryInto`.
- **`NonZero`**: `new`, `new_unchecked`, `get`, its comparisons, `leading_zeros`, `trailing_zeros`,
  `is_power_of_two`, `checked_add` and what is like it, `MIN`, `MAX`, and a number divided by one.
- **`f32` and `f64`**: what is listed [above](#floating-point).
- **`Duration`**: `new`, `from_secs` and its like, `as_secs`, `subsec_nanos`, `as_millis` and
  theirs, `+`, `-`, `*` and `/`, their `checked_` and `saturating_` forms, `abs_diff`, and its
  comparisons.
- **`Layout`** of `std::alloc`: `new`, `array`, `from_size_align`, `from_size_align_unchecked`,
  `size`, `align`, `pad_to_align`, `==`, and that each is aligned to a power of two and, with what
  it takes until the next one, no larger than `isize::MAX`. What `alloc` gives for one is not known.
- **`bool`, `u8` and `char`**: `to_digit`, `is_digit` and `from_digit` with a radix that is a
  constant, `len_utf8`, `encode_utf8`, `then`, `then_some`, and the `is_ascii_…` and
  `to_ascii_…` methods.
- **`Ordering`**: `is_lt` and its like, `reverse`, `then`, `then_with`.
- **`Default`** of whatever the library makes of numbers, texts and empty collections, and of a `Box`,
  an array and a tuple, whose parts are made by what the crate wrote for them, one after the other.
- **`Option` and `Result`**: `?`, `unwrap` and `expect` with their variants, `is_some` and the
  like, `map`, `map_err`, `map_or`, `and_then`, `or`, `or_else`, `xor`, `filter`, `ok`, `err`,
  `ok_or`, `take`, `take_if`, `replace`, `insert`, `get_or_insert`, `get_or_insert_with`, `zip`,
  `flatten`, `transpose`, `inspect`, `copied`, `cloned`, `as_ref`, `as_mut`, `as_deref`,
  `unwrap_unchecked`, `unwrap_err_unchecked`. What one of them does not give back is dropped.
- **`&str` and `String`** hold UTF-8, whatever is in them, and are cut only between two characters:
  a range that ends inside of one panics, and `get` gives `None`. `chars` and `char_indices`,
  forwards and backwards, `bytes`, `as_str`; `contains`, `starts_with`, `ends_with`, `find`,
  `rfind`, `strip_prefix`, `strip_suffix`, `split_once`, `rsplit_once` and the `trim` family, for a
  `char`, a few of them, a closure or a text; `split`, `rsplit`, `splitn`, `rsplitn`,
  `split_inclusive`, `split_terminator`, `lines`, `split_whitespace` and `split_ascii_whitespace`,
  piece by piece; `is_char_boundary`, `is_ascii`, `make_ascii_lowercase` and what is like it;
  `push`, `push_str`, `insert`, `insert_str`, `pop`, `remove`, `truncate`, `+` and `+=`;
  `from_utf8`, `parse` of an integer, a `bool` or a `char`, where one of 128 bits can be any. For
  `from_utf8_unchecked` it has to be shown that the bytes are UTF-8.
- **`format!`, `to_string`, and `write!`, `write_str` and `write_char` to a `String`**, with `{}`,
  `{name}` and `{0}`: the text of texts, characters, `bool`s and integers, and what the `Display` of
  a type of the crate writes. So too for `{:?}` of integers, `bool`s, and types with a `Debug` that
  somebody wrote or that is derived. What a width, a `#`, or `{:?}` of a text or a list makes of it
  can be any text, and what goes wrong only for some of those leaves a function `incomplete`. A
  `String` takes all that is written to it. So a `fmt` that gives an error makes one up, and then
  `format!`, `to_string` and `println!` panic, and `write!` gives that error. A width or a precision
  that is given as a number, as in `{:1$}`, panics for more than 65535. Versions of Rust that may do
  something else there leave it undecided.
- **`print!`, `println!`, `eprint!` and `eprintln!`** run the `fmt` of what they print. That the
  output can be written to is said in the verdict, because they panic where it cannot.
- **Slices, arrays, `&str`, `Vec`, `String`**: `len`, `is_empty`, indexing with a number or a range,
  `get`, `first`, `last`, `split_at`, `split_first`, `split_last`, `swap`, `fill`,
  `split_at_checked`, `first_chunk`, `last_chunk`, `split_first_chunk`, `split_last_chunk`,
  `contains`, `starts_with`, `ends_with`, `strip_prefix`, `strip_suffix`, `is_sorted`,
  `binary_search` and `partition_point` of what is known to be in order, `copy_from_slice`,
  `copy_within`, `swap_with_slice`, `reverse`, `rotate_left`, `rotate_right`, `chunks`,
  `chunks_exact`, `windows`, `concat`, `join` and `repeat` of a few, comparisons, and [`sort`,
  `sort_by`, `sort_by_key`](#sorting) and the unstable ones, `Reverse` in a key included; `new`,
  `with_capacity`, `vec![…]`, `push`, `pop`, `insert`, `remove`, `swap_remove`, `retain`,
  `truncate`, `clear`, `resize`, `append`, `split_off`, `drain`, `extend`, `extend_from_slice`,
  `push_str`, `to_vec`, `as_bytes`, `into_bytes`; `map`, `each_ref` and `array::from_fn`; and
  `From`, `TryFrom`, `AsRef` and `Borrow` between all of these and a `Box` of one, as in
  `s[4..8].try_into()`.
- **Iterators** over ranges and sequences: `for` loops, `next`, `next_back`, `rev`, `enumerate`,
  `zip`, `chain`, `skip`, `take`, `step_by`, `skip_while`, `take_while`, `map_while`, `map`,
  `filter`, `filter_map`, `flat_map`, `flatten`, `scan`, `inspect`, `peekable`, `fuse`, `cycle`,
  `copied`, `cloned`; `all`, `any`, `find`, `find_map`, `rfind`, `position`, `nth`, `count`, `last`,
  `sum`, `product`, `min`, `max` and those `_by` and `_by_key`, `reduce`, `fold`, `rfold`,
  `for_each`, `try_fold` and `try_for_each` for whatever `?` works on, `partition`, `unzip`, `eq`,
  `is_sorted`; and `collect` into a `Vec`, a `String`, or an `Option` or a `Result` of a `Vec`. The
  `sum` of floating point numbers is known of a few. An `Option` is an iterator as well, and so are
  `a..`, `iter::once`, `iter::empty`, `iter::zip`, `iter::repeat`, `iter::repeat_n`,
  `iter::repeat_with`, `iter::successors` and `iter::from_fn`. One of the crate can be anywhere
  among them. Where it has a `fold`, a `find` or a `size_hint` of its own, a method that may or may
  not ask for that is refused, since the library does not say what it asks. What `next` or a search
  leaves is still there, through `by_ref` or `for x in &mut it` too. `len`,
  `size_hint`, `as_slice`, `Chars::as_str`, `CharIndices::offset` and the `remainder` of
  `chunks_exact` say what is left, in a clause as well: `c.len() < old(c.len())`,
  `steps: 2 * old(self.chars.size_hint().1.unwrap()) + 1`.
- **An iterator that is given, or that is in a field**: a `Take<Skip<slice::Iter<'_, T>>>`, a
  `Peekable<Chars<'_>>`, a `Chain`, a `Zip`, an `Enumerate`, `CharIndices` and the others are any
  that somebody can have made and asked for something before. A `peekable` that has seen the end is
  at the end, one that has seen the item 4 of an `enumerate` goes on with 5, and that has not counted
  further than there can be items. A `StepBy` over a slice is not known. How many bytes `skip(n)`
  leaves out of a text is only known for an `n` in the program: for another one it can be any that
  `n` characters can have, and a mistake that depends on it is `incomplete`.
- **`Formatter`**: `write!`, `write_str`, `write_char`, `pad`, `pad_integral`, `debug_struct`,
  `debug_tuple`, `debug_list`, `debug_set` and `debug_map` with their entries, and how it was asked
  to print. The `Display`, `Debug` and so on of each value of the crate is run, and for one that is
  in an `Option`, a `Vec`, a table or the like it is run for any value of its type. It is the same
  with `Hash`. For a `fmt` that is
  checked by itself it is not known what was written before, nor whether a write works, and after an
  error the rest is not printed.
- **A `fmt::Write` of the crate**: `write!` calls its `write_str` and `write_char` any number of
  times and with anything. Each is run once on what the calls before can have left, which is any
  value that has [what is always true of it](#what-is-always-true-of-a-struct). What goes wrong for
  a text that `write!` may never write leaves the function `incomplete`.
- **What goes over the parts of a value**: `==`, `<`, `cmp`, `hash` and `{:?}` of an `Option`, a
  tuple, a sequence and the like. Where nothing but the library is in it, it does not panic, and
  with a type parameter in it it does what [such code](#code-that-the-caller-brings) does. A
  `PartialEq` of the crate that somebody wrote is run for what is in an `Option`, a `Box`, an `Rc`
  or an `Arc`. In a sequence it is refused, and so is a `Debug` that somebody wrote.
- **The vectors of x86-64**: what `core::arch::x86_64` has for an `__m128i` in SSE2, SSE3, SSSE3,
  SSE4.1, SSE4.2 and PCLMULQDQ, and for an `__m256i` in AVX and AVX2. That is loads and stores,
  arithmetic, comparisons, shifts, shuffles, blends and conversions, up to `_mm256_movemask_epi8`.
  A vector is its bits. Of floating point in vectors there are the casts and the bitwise functions,
  and AVX-512, `gather`, the string comparisons of SSE4.2 and NEON are not there. What a processor
  need not have is [in the verdict](#reading-a-report).
- **`Bound` and the ranges**: `start_bound`, `end_bound` and `contains` of `RangeBounds`, for each
  type of range and for two `Bound`s, and `as_ref`, `map`, `cloned` and `copied` of a `Bound`.
- **`Box`**, and `mem::swap`, `mem::replace`, `mem::take`, `mem::drop`, `mem::forget`,
  `mem::size_of` and `mem::align_of` of any type, `cmp::min`, `cmp::max`, `Default`, `Clone`,
  `PhantomData`, and the arguments of a `panic!`. Where rustc lays a type out as it likes, only
  what Rust promises of its size is taken to hold. A clause that is wrong with the size that rustc
  gives it now is refuted, and one that is only right because of it is `incomplete`. An enum can
  have its tag where a field has no value, so there it has one of two sizes, and what is refuted
  is wrong with both.

An array of `N` elements, where `N` is a parameter of the function or its type, is a sequence of
any length that Rust allows, and what is proved holds for each `N`.

rustc works a constant out for each `N` that is used, and does not compile the program where that
panics. So where a function reads `const { assert!(N > 0) }`, or a `const` of its type that asserts
the like, an `N` of 0 is none that it can have. Only what comes after knows that, and a function
that needs it and does not read one fails for `N = 0`.

What a `Vec` has while a `Drain` of it is there is not known, and never is if that is forgotten:
Rust says nothing of it either.

A function in the crate with one of these names is run, and is not taken for the one here.

### `HashMap`, `BTreeMap` and the sets of both

What is in one is not followed. What it gives is any value of the type, whether a key is there can
be either, and a counterexample that hangs on that is `incomplete`. So a function that uses a table
can be shown not to panic, whatever is in it, and not that it finds again what it put in.

The library hashes and compares the keys. Where the crate has the code for that, a `Hasher` in a
`BuildHasherDefault`, a `Hash` or a `PartialEq`, it is run for any key, and the methods of the
`Hasher` in any order. That code must not panic, and each of its loops needs what
[every loop](#loops) does. Two keys have to be equal exactly where they have the same numbers in
them: the library says that it can do anything, and panic, where equal keys have another hash. An
`Ord` of the crate is not known to be an order, so a `BTreeMap` with such keys is `incomplete`.

What is put in has to have the invariant of its type, and what is taken out has it. A value with an
invariant that is changed through a `&mut` out of a table is `incomplete`, and so is what hangs on a
raw pointer into one. An `Entry` does not say which table it is of, so in a program that looks
through raw pointers or has a `transmute` none is followed. What a table drops may run code that
came with a type parameter, or make an `Rc` or an `Arc` one less, and no `Drop` of the crate.

There are `new`, `default`, `from` an array, `with_hasher`, `with_capacity`,
`with_capacity_and_hasher`, `len`, `is_empty`, `capacity`, `reserve`, `shrink_to_fit`, `clear`,
`get`, `insert` and `remove` of all, `get_mut`, `get_key_value`, `contains_key`, `remove_entry` and
`entry` of a map, with `or_insert`, `or_insert_with` and `or_default` of what that gives, and
`contains`, `take` and `replace` of a set. Of those in order there are the first and the last as
well. To go over one is not modelled, and neither are `collect`, `extend`, `range` and `map[key]`.

### Functions that are not followed

Of these it is known that they come back, and nothing of what they give but its type. So a function
that calls one can be shown not to panic whatever it gives, and what hangs on that is `incomplete`:

- `thread::available_parallelism`, `fs::read` and `fs::read_to_string`.
- Of a `File` `open`, `create`, `create_new`, `set_len`, `sync_all` and `sync_data`, `write`,
  `write_all` and `flush`, `read` and `read_exact`, and `seek`, `rewind` and `stream_position`. What
  is read can be anything, and is written over what was there.
- `Rc::as_ptr` and `Arc::as_ptr`: an address, which another one can have later.
- `as_chunks` and `as_chunks_mut` of a slice of numbers. How many arrays there are is known, and how
  many elements are left.
- `new` and `default` of a `Mutex`, a `RwLock` and a `OnceLock`, `get_mut` and `into_inner`, which
  only who has it alone can call, and `get` and `take` of a `OnceLock`. The `PoisonError` that
  `get_mut` gives has the same `&mut` in it, for `into_inner`. To take a lock is not
  modelled, and neither is `get_or_init`: who has the lock already waits for ever or panics, and
  that can be whoever calls the function.

## What is not modelled

What a raw pointer leads to that a function is given, as long as no [`valid(p,
n)`](#a-pointer-that-a-function-is-given) says it, a pointer that is made of a number, `union`, an
atomic in a row of them that nobody else has, threads that a function starts, `async`, `VecDeque` and
the other collections, `UnsafeCell::get` and `OnceCell`, files and time, the text that a width or
`{:?}` of a text gives, `to_uppercase` and `to_lowercase`, a `static mut`, and inline assembly.

A function whose type parameter has the name of a type, as in `fn f<Item>()` beside a `struct Item`,
is not checked: the MIR has one name for both.

A function that never looks at such a value can still be checked. It can also drop one, as long as
nothing in it has a destructor that somebody wrote: that a `HashMap<u8, Vec<u8>>` or a `Mutex<u32>`
goes only frees it. And it can compare two values of `Path`, `IpAddr`, `ErrorKind` and
what is like them, and ask which variant one is: then both ways are gone, and what goes wrong in one
of them alone is `incomplete` and not a counterexample.

References are assumed to be valid and apart from each other, as Rust demands. `unsafe` code
that makes two of them to one place is not found out.
