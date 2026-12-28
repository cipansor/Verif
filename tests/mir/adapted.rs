//! Iterators of the library that a function is given or that a struct has in a field, of which
//! nobody knows how they were made or how often they were asked.
//!
//! The random programs ask one of a random type for a few items, and are run on many that were
//! made and asked before in many ways. What holds for all of those must not be refuted, and what
//! does not must not be proved.

use crate::support::{
    Dice, Files, SPEC, agrees, compile_and_run, none_is_proved, probe_opts, rustc, sorted, sweep,
};
use std::fmt::Write;
use verif::mir::verify::MirOptions;

#[test]
fn an_iterator_in_a_field_is_any_that_there_can_be() {
    sorted(
        r#"
use std::iter::{Chain, Cloned, Copied, Cycle, Enumerate, Peekable, Rev, Skip, StepBy, Take, Zip};
use std::slice::{Iter, IterMut};
use std::str::{Bytes, CharIndices, Chars};
pub struct Two<'a, T> { inner: Chain<Iter<'a, T>, Iter<'a, T>> }
impl<'a, T> Iterator for Two<'a, T> {
    type Item = &'a T;
    /// ensures: true
    fn next(&mut self) -> Option<&'a T> { self.inner.next() }
    /// ensures: true
    fn size_hint(&self) -> (usize, Option<usize>) { self.inner.size_hint() }
}
impl<T> DoubleEndedIterator for Two<'_, T> {
    /// ensures: true
    fn next_back(&mut self) -> Option<Self::Item> { self.inner.next_back() }
}
pub struct TwoMut<'a, T> { inner: Chain<IterMut<'a, T>, IterMut<'a, T>> }
impl<'a, T> Iterator for TwoMut<'a, T> {
    type Item = &'a mut T;
    /// ensures: true
    fn next(&mut self) -> Option<&'a mut T> { self.inner.next() }
}
pub struct Pairs<'a> { it: Zip<Iter<'a, u8>, Copied<Iter<'a, u8>>> }
impl Pairs<'_> {
    /// ensures: ret <= 510
    pub fn sum(&mut self) -> u16 {
        match self.it.next() { Some((a, b)) => *a as u16 + b as u16, None => 0 }
    }
    /// ensures: true
    pub fn sum8_cannot_prove_this(&mut self) -> u8 {
        match self.it.next() { Some((a, b)) => *a + b, None => 0 }
    }
}
pub struct Num<'a> { it: Enumerate<Rev<Iter<'a, u8>>> }
impl Num<'_> {
    /// ensures: true
    pub fn at(&mut self) -> Option<usize> { self.it.next().map(|(i, _)| i) }
    /// ensures: true
    pub fn after(&mut self) -> bool {
        let Some((i, _)) = self.it.next() else { return true };
        match self.it.next() { Some((j, _)) => { assert!(j == i + 1); true } None => false }
    }
    /// ensures: true
    pub fn is_early_cannot_prove_this(&mut self) {
        if let Some((i, _)) = self.it.next() { assert!(i < 1000); }
    }
}
pub struct Few<'a> { it: Take<Skip<Iter<'a, u8>>> }
impl Few<'_> {
    /// ensures: true
    pub fn go(&mut self) -> u32 {
        let mut t = 0u32;
        for x in &mut self.it { t ^= *x as u32; }
        assert!(self.it.next().is_none());
        t
    }
    /// ensures: true
    pub fn sum_cannot_prove_this(&mut self) -> u8 {
        let mut t = 0u8;
        for x in &mut self.it { t += *x; }
        t
    }
}
pub struct Lexer<'a> { chars: Peekable<Chars<'a>>, line: u32 }
impl Lexer<'_> {
    /// ensures: true
    pub fn space(&mut self) {
        while let Some(c) = self.chars.peek() {
            if !c.is_ascii_whitespace() { break; }
            self.chars.next();
        }
        assert!(self.chars.peek().is_none_or(|c| *c != ' '));
    }
    /// ensures: true
    pub fn digit(&mut self) -> Option<u32> {
        let d = self.chars.peek()?.to_digit(10)?;
        self.chars.next();
        assert!(d < 10);
        Some(d)
    }
    /// ensures: true
    pub fn first_cannot_prove_this(&mut self) -> u32 {
        match self.chars.peek() { Some('0') => panic!("zero"), _ => 1 }
    }
    /// ensures: true
    pub fn after_the_end(&mut self) {
        if self.chars.peek().is_none() {
            assert!(self.chars.next().is_none());
            assert!(self.chars.next().is_none());
        }
    }
    /// ensures: true
    pub fn after_one_cannot_prove_this(&mut self) {
        if self.chars.peek().is_some() {
            self.chars.next();
            assert!(self.chars.next().is_none());
        }
    }
    /// ensures: true
    pub fn lines_cannot_prove_this(&mut self) {
        if self.chars.next() == Some('\n') { self.line += 1; }
    }
}
pub struct Scan<'a> { src: &'a str, it: CharIndices<'a> }
impl Scan<'_> {
    /// ensures: true
    pub fn next(&mut self) -> Option<(usize, char)> { self.it.next() }
    /// ensures: true
    pub fn slice_cannot_prove_this(&mut self) -> &str {
        match self.it.next() { Some((i, _)) => &self.src[i..], None => "" }
    }
    /// ensures: true
    pub fn far(&mut self) {
        let Some((i, c)) = self.it.next() else { return };
        if let Some((j, _)) = self.it.next() { assert!(j == i + c.len_utf8()); }
    }
    /// ensures: true
    pub fn near_cannot_prove_this(&mut self) {
        let Some((i, _)) = self.it.next() else { return };
        if let Some((j, _)) = self.it.next() { assert!(j == i + 1); }
    }
}
pub struct By<'a> { it: Bytes<'a>, p: Peekable<Bytes<'a>>, pi: Peekable<CharIndices<'a>> }
impl By<'_> {
    /// ensures: true
    pub fn next(&mut self) -> Option<u8> { self.it.next() }
    /// ensures: ret
    pub fn is_x(&mut self) -> bool {
        match self.p.next_if(|b| *b == b'x') { Some(b) => b == b'x', None => true }
    }
    /// ensures: true
    pub fn above_cannot_prove_this(&mut self) {
        if let Some(b) = self.p.next_if(|b| *b > b'x') { assert!(b < 125); }
    }
    /// ensures: true
    pub fn at(&mut self) -> usize { match self.pi.peek() { Some((i, _)) => *i, None => 0 } }
    /// ensures: ret < 5
    pub fn at_cannot_prove_this(&mut self) -> usize {
        match self.pi.peek() { Some((i, _)) => *i, None => 0 }
    }
    /// ensures: true
    pub fn goes_on(&mut self) {
        let Some((i, c)) = self.pi.next() else { return };
        if let Some((j, _)) = self.pi.peek() { assert!(*j == i + c.len_utf8()); }
    }
}
pub struct Odd<'a> { it: StepBy<Iter<'a, u8>>, c: Cycle<Iter<'a, u8>>, cl: Cloned<Iter<'a, u32>> }
impl Odd<'_> {
    /// ensures: true
    pub fn steps_is_not_known(&mut self) -> bool { self.it.next().is_some() }
    /// ensures: true
    pub fn round(&mut self) -> bool { self.c.next().is_some() }
    /// ensures: true
    pub fn cloned(&mut self) -> Option<u32> { self.cl.next() }
}
"#,
    );
}

/// And it takes steps for as many items as there are, which a contract can ask it for.
#[test]
fn an_iterator_says_how_many_items_it_has() {
    sorted(
        r#"
use std::iter::{Chain, Copied, Enumerate, Map, Peekable, Rev, Skip, Take, Zip};
use std::slice::{Iter, IterMut};
use std::str::{Bytes, CharIndices, Chars};
/// steps: 2 * old(c.len()) + 1
pub fn some(c: &mut Iter<'_, u8>) -> bool {
    let mut n = false;
    while let Some(x) = c.next() { if *x != 0 { break; } n = !n; }
    n
}
/// steps: old(c.len()) / 2
pub fn some_cannot_prove_this(c: &mut Iter<'_, u8>) -> bool {
    let mut n = false;
    while let Some(x) = c.next() { if *x != 0 { break; } n = !n; }
    n
}
/// steps: 2 * old(c.as_str().len()) + 1
pub fn text(c: &mut Chars<'_>) -> bool {
    let mut n = false;
    while let Some(x) = c.next() { if x != ' ' { break; } n = !n; }
    n
}
/// ensures: old(c.len()) == 0 || c.len() == old(c.len()) - 1
pub fn one<'a>(c: &mut Iter<'a, u8>) -> Option<&'a u8> { c.next() }
/// ensures: c.len() == old(c.len()) - 1
pub fn one_cannot_prove_this<'a>(c: &mut Iter<'a, u8>) -> Option<&'a u8> { c.next() }
/// ensures: ret == c.len()
pub fn copied(c: Copied<Rev<Iter<'_, u16>>>) -> usize { c.len() }
/// ensures: ret == c.len().min(9)
pub fn few(c: Take<IterMut<'_, u16>>) -> usize { c.take(9).len() }
/// ensures: ret == c.len()
pub fn few_cannot_prove_this(c: Take<IterMut<'_, u16>>) -> usize { c.take(9).len() }
/// ensures: ret == c.len()
pub fn skipped(c: Skip<Enumerate<Iter<'_, u8>>>) -> usize { c.len() }
/// ensures: ret == c.len()
pub fn zipped(c: Zip<Bytes<'_>, Iter<'_, u8>>) -> usize { c.count() }
/// ensures: ret == c.len()
pub fn peeked(mut c: Peekable<Iter<'_, u8>>) -> usize { c.peek(); c.len() }
/// ensures: c.len() == old(c.len()) && ret.is_some() == (c.len() > 0)
pub fn peek<'a>(c: &mut Peekable<Copied<Iter<'a, u8>>>) -> Option<u8> { c.peek().copied() }
/// ensures: c.len() == old(c.len()) && ret.is_some()
pub fn peek_cannot_prove_this<'a>(c: &mut Peekable<Copied<Iter<'a, u8>>>) -> Option<u8> { c.peek().copied() }
/// ensures: ret == c.size_hint().0 && c.size_hint().1 == Some(c.as_str().len())
pub fn least(c: Chars<'_>) -> usize { c.size_hint().0 }
/// ensures: c.size_hint().0 <= c.size_hint().1.unwrap() && ret == (c.size_hint().0 == 0)
pub fn none(mut c: Peekable<CharIndices<'_>>) -> bool { c.next().is_none() }
/// ensures: c.size_hint().0 <= c.size_hint().1.unwrap() && ret == (c.size_hint().0 > 1)
pub fn two_cannot_prove_this(mut c: Peekable<Chars<'_>>) -> bool { c.next().is_some() }
/// ensures: ret == c.size_hint().0
pub fn both(c: Chain<Iter<'_, u8>, Iter<'_, u8>>) -> usize { c.count() }
/// ensures: ret == 1 + c.size_hint().0
pub fn both_cannot_prove_this(c: Chain<Iter<'_, u8>, Iter<'_, u8>>) -> usize { c.count() }
"#,
    );
    let source = r#"
use std::iter::*;
use std::{ops::Range, slice::Iter, str::Chars};
/// ensures: ret == c.len()
pub fn no_len_of_chars(c: Chars<'_>) -> usize { c.count() }
/// ensures: ret == c.len()
pub fn no_len_of_two(c: Chain<Iter<'_, u8>, Iter<'_, u8>>) -> usize { c.count() }
/// ensures: ret == c.count()
pub fn no_count(c: Iter<'_, u8>) -> usize { c.count() }
/// ensures: c.next().is_none() || ret
pub fn no_next(c: Iter<'_, u8>) -> bool { true }
pub struct Own(u8);
impl Iterator for Own { type Item = u8; fn next(&mut self) -> Option<u8> { None } }
/// ensures: c.size_hint().1.is_none()
pub fn no_hint(c: Take<Own>) -> bool { true }
"#;
    none_is_proved(source);
}

/// Loops over what is given, without an invariant.
#[test]
fn a_loop_over_a_given_iterator_ends() {
    sorted(
        r#"
use std::iter::*;
use std::{slice::Iter, str::Chars};
/// ensures: true
pub fn peek(c: &mut Peekable<Chars<'_>>) -> bool {
    let mut n = true;
    while let Some(x) = c.peek() { if !x.is_ascii_whitespace() { break; } c.next(); n = !n; }
    n
}
/// ensures: true
pub fn few(c: &mut Take<Skip<Iter<'_, u8>>>) -> u8 { let mut n = 0; for x in c { n ^= *x; } n }
/// ensures: true
pub fn both(c: Chain<Iter<'_, u8>, Iter<'_, u8>>) -> u8 { let mut n = 0; for x in c { n ^= *x; } n }
/// ensures: true
pub fn pairs(c: Zip<Iter<'_, u8>, Iter<'_, u8>>) -> u8 { let mut n = 0; for (x, y) in c { n ^= *x & *y; } n }
/// ensures: true
pub fn sum_cannot_prove_this(c: Take<Skip<Iter<'_, u8>>>) -> u8 { let mut n = 0; for x in c { n += *x; } n }
/// ensures: true
pub fn both_ways(c: &mut Peekable<Enumerate<Zip<Iter<'_, u8>, Iter<'_, u8>>>>) {
    let (Some((i, _)), Some((j, _))) = (c.next(), c.next_back()) else { return };
    assert!(i < j);
    if let Some((k, _)) = c.peek() { assert!(i + 1 == *k && *k < j); }
}
/// ensures: true
pub fn both_ways_cannot_prove_this(c: &mut Peekable<Enumerate<Zip<Iter<'_, u8>, Iter<'_, u8>>>>) {
    let (Some((i, _)), Some((j, _))) = (c.next(), c.next_back()) else { return };
    assert!(i + 1 < j);
}
/// ensures: true
pub fn backwards(c: &mut Peekable<Rev<Enumerate<Iter<'_, u8>>>>) {
    let Some((i, _)) = c.next() else { return };
    match c.peek() { Some((j, _)) => assert!(i == j + 1), None => {} }
}
/// ensures: true
pub fn backwards_cannot_prove_this(c: &mut Peekable<Rev<Enumerate<Iter<'_, u8>>>>) {
    let Some((i, _)) = c.next() else { return };
    match c.peek() { Some((j, _)) => assert!(i == j + 1), None => assert!(i == 0) }
}
/// ensures: true
pub fn two<'a>(c: &mut Enumerate<Chain<Iter<'a, u8>, Iter<'a, u8>>>) -> Option<usize> { c.next().map(|(i, _)| i) }
/// ensures: ret.is_some() == (s.as_bytes().len() > 0 && n == 0) || n > 0
pub fn skips(s: &str, n: usize) -> Option<char> { s.chars().skip(n).next() }
/// ensures: ret.is_none() || s.len() > n
pub fn has_more(s: &str, n: usize) -> Option<char> { s.chars().skip(n).next() }
/// ensures: ret.is_some() || s.len() <= 4 * n as usize
pub fn has_less(s: &str, n: u32) -> Option<char> { s.chars().rev().skip(n as usize).next() }
/// ensures: ret.is_some() || s.len() <= n
pub fn has_no_less_is_not_known(s: &str, n: usize) -> Option<char> { s.chars().skip(n).next() }
/// ensures: ret.is_none() || ret.unwrap() >= n
pub fn is_at(s: &str, n: usize) -> Option<usize> { s.char_indices().skip(n).next().map(|(i, _)| i) }
/// ensures: ret.is_none() || ret == Some(n)
pub fn counts(s: &str, n: usize) -> Option<usize> { s.chars().enumerate().skip(n).next().map(|(i, _)| i) }
/// ensures: ret.is_none() || ret == Some(n)
pub fn counts_is_not_known(s: &str, n: usize) -> Option<usize> { s.char_indices().skip(n).next().map(|(i, _)| i) }
/// ensures: true
pub fn stays_cannot_prove_this(c: &mut Peekable<Chars<'_>>) -> char {
    while let Some(x) = c.peek() { if !x.is_ascii_whitespace() { break; } c.next(); }
    c.next().unwrap()
}
"#,
    );
}

/// Without a word about it in the source, each has to be linear in how many items there are.
#[test]
fn a_linear_bound_is_found_for_what_is_left_of_an_iterator() {
    if rustc().is_none() {
        return;
    }
    let source = r#"
use std::iter::*;
use std::{slice::Iter, str::Chars};
pub fn one(c: &mut Iter<'_, u8>) -> u8 { let mut n = 0; for x in c { n ^= *x; } n }
pub fn text(c: Chars<'_>) -> bool { let mut n = true; for x in c { n = n != (x == 'a'); } n }
pub struct Lexer<'a> { chars: Peekable<Chars<'a>> }
impl Lexer<'_> {
    pub fn space(&mut self) {
        while let Some(c) = self.chars.peek() { if *c != ' ' { break; } self.chars.next(); }
    }
}
pub fn slow_pairs(a: Iter<'_, u8>) -> u8 {
    let mut n = 0;
    for x in a.clone() { for y in a.clone() { n ^= *x & *y; } }
    n
}
pub fn slow_rest(a: &mut Iter<'_, u8>) -> u8 {
    let mut n = 0;
    while let Some(x) = a.next() { for y in a.clone() { n ^= *x & *y; } }
    n
}
"#;
    let files = Files::new(&[("f.rs", &format!("{SPEC}{source}"))]);
    let opts = MirOptions { linear: true, all_functions: true, jobs: 4, ..probe_opts() };
    let report = files.verify("f.rs", &opts);
    let found: Vec<(&str, &str)> =
        report.bounds.iter().map(|(n, b)| (n.as_str(), b.most.as_str())).collect();
    let want = [
        ("one", "2 * old(c.len()) + 16"),
        ("space", "2 * old(self.chars.size_hint().1.unwrap()) + 16"),
        ("text", "2 * c.as_str().len() + 16"),
    ];
    assert_eq!(found, want, "{report}");
    for (name, o) in &report.outcomes {
        assert_eq!(o.is_verified(), !name.starts_with("slow"), "{name}: {o}");
    }
}

/// What a random iterator is, and what can be done with it.
#[derive(Clone)]
struct Kind {
    ty: String,
    /// How one is made of `s`, `r`, `t`, `u`, `n` and `m`.
    made: String,
    /// The number that stands for an item `x`.
    says: String,
    borrows: bool,
    back: bool,
    exact: bool,
    peeks: bool,
}

const NONE: u32 = 99_999;

impl Kind {
    /// One that goes over a slice or a text, of which there are two.
    fn base(dice: &mut Dice, second: bool) -> Kind {
        let (s, t) = if second { ("r", "u") } else { ("s", "t") };
        let (ty, made, says, exact) = match dice.roll(6) {
            0..=2 => ("Iter<'a, u8>", format!("{s}.iter()"), "*x as u32", true),
            3 => ("Bytes<'a>", format!("{t}.bytes()"), "x as u32", true),
            4 => ("Chars<'a>", format!("{t}.chars()"), "(x as u32).min(999)", false),
            _ => {
                let says = "x.0.min(6) as u32 * 1000 + (x.1 as u32).min(999)";
                ("CharIndices<'a>", format!("{t}.char_indices()"), says, false)
            }
        };
        Kind {
            ty: ty.into(),
            made,
            says: says.into(),
            borrows: ty.starts_with("Iter<"),
            back: true,
            exact,
            peeks: false,
        }
    }

    /// The same over the other slice and the other text.
    fn other(&self) -> Kind {
        let swap = |c: char| match c {
            's' => 'r',
            't' => 'u',
            c => c,
        };
        let mut made = String::new();
        for part in self.made.split_inclusive(['.', '(', ' ']) {
            let is_input = matches!(part, "s." | "t.");
            made.extend(part.chars().map(|c| if is_input { swap(c) } else { c }));
        }
        Kind { made, ..self.clone() }
    }

    fn wrapped(self, dice: &mut Dice) -> Kind {
        let Kind { ty, made, says, borrows, back, exact, peeks } = self;
        let both = back && exact;
        let same = Kind { ty, made, says, borrows, back, exact, peeks };
        match dice.roll(7) {
            0 if back => Kind {
                ty: format!("Rev<{}>", same.ty),
                made: format!("{}.rev()", same.made),
                ..same
            },
            1 if borrows => Kind {
                ty: format!("Copied<{}>", same.ty),
                made: format!("{}.copied()", same.made),
                says: same.says.replace("*x", "x"),
                borrows: false,
                ..same
            },
            2 => Kind {
                ty: format!("Enumerate<{}>", same.ty),
                made: format!("{}.enumerate()", same.made),
                says: format!(
                    "x.0.min(6) as u32 * 1000 + ({{ let x = x.1; {} }}) % 1000",
                    same.says
                ),
                borrows: false,
                back: both,
                ..same
            },
            3 => Kind {
                ty: format!("Take<{}>", same.ty),
                made: format!("{}.take(n)", same.made),
                back: both,
                ..same
            },
            4 => Kind {
                ty: format!("Skip<{}>", same.ty),
                made: format!("{}.skip(m)", same.made),
                back: both,
                ..same
            },
            // More than two long ones could have more items than a number can say.
            5 if !same.ty.contains("Chain") => Kind {
                ty: format!("Chain<{0}, {0}>", same.ty),
                made: format!("{}.chain({})", same.made, same.other().made),
                exact: false,
                ..same
            },
            6 => {
                let to = Kind::base(dice, true);
                Kind {
                    ty: format!("Zip<{}, {}>", same.ty, to.ty),
                    made: format!("{}.zip({})", same.made, to.made),
                    says: format!(
                        "({{ let x = x.0; {} }} + 3 * {{ let x = x.1; {} }}) % 1000",
                        same.says, to.says
                    ),
                    borrows: false,
                    back: both && to.exact,
                    exact: exact && to.exact,
                    peeks: false,
                }
            }
            _ => same,
        }
    }

    fn new(dice: &mut Dice) -> Kind {
        let mut kind = Kind::base(dice, false);
        for _ in 0..dice.roll(3) {
            kind = kind.wrapped(dice);
        }
        if dice.roll(3) == 0 {
            kind.ty = format!("Peekable<{}>", kind.ty);
            kind.made = format!("{}.peekable()", kind.made);
            kind.peeks = true;
        }
        kind
    }

    /// Something to ask it for, as a number.
    fn asked(&self, dice: &mut Dice) -> String {
        let says = |it: &str| format!("{it}.map_or({NONE}, |x| {})", self.says);
        match dice.roll(11) {
            0 | 1 if self.back => says("c.next_back()"),
            2 | 3 if self.peeks => says("c.peek().copied()"),
            4 => says("c.nth(1)"),
            5 if self.exact => "c.len().min(9) as u32".into(),
            6 => "c.size_hint().0.min(9) as u32".into(),
            7 => format!("c.size_hint().1.map_or({NONE}, |n| n.min(9) as u32)"),
            8 => says("c.last()").replace("c.last()", "c.by_ref().last()"),
            9 => "c.by_ref().take(3).count() as u32".into(),
            _ => says("c.next()"),
        }
    }
}

const SAYS: [&str; 20] = [
    "ret.0 == ret.1",
    "ret.0 != 99999 || ret.1 == 99999",
    "ret.1 != 99999 || ret.2 == 99999",
    "ret.0 == 99999 || ret.1 != 99999",
    "ret.0 < 1000",
    "ret.0 < 99999",
    "ret.0 <= 99999",
    "ret.0 <= ret.1",
    "ret.1 <= ret.2",
    "ret.0 < 1000 || ret.0 == 99999",
    "ret.0 < 7000 || ret.0 == 99999",
    "ret.2 < 7000 || ret.2 == 99999",
    "ret.0 != 1255",
    "ret.2 != 97",
    "(ret.0 == 99999) == (old(c.LEN) == 0)",
    "old(c.LEN) < 2 || ret.1 != 99999",
    "old(c.LEN) != 1 || ret.1 == 99999",
    "old(c.LEN) <= 3",
    "old(c.LEN) < 9 || ret.0 != 99999",
    "c.LEN <= old(c.LEN)",
];

/// Runs a function on iterators that are made of many slices and texts, and that were asked for some
/// items before.
const RUN: &str = r#"
use std::iter::*;
use std::{slice::Iter, str::{Bytes, CharIndices, Chars}};
type Input = (Vec<u8>, Vec<u8>, String, String, usize, usize, [usize; 2], bool);
fn inputs() -> Vec<Input> {
    let mut x = 1u64;
    let mut roll = |n: usize| {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (x >> 33) as usize % n
    };
    let made = (0..12000).map(|i| {
        let long = 1 + i % 16;
        let of: [Vec<usize>; 4] = std::array::from_fn(|_| { let n = if roll(2) == 0 { long } else { roll(long + 1) }; (0..n).map(|_| roll(6)).collect() });
        let bytes = |v: &[usize]| v.iter().map(|k| [0u8, 0, 97, 97, 128, 255][*k]).collect::<Vec<u8>>();
        let text = |v: &[usize]| v.iter().map(|k| ['\0', '\0', 'a', '\u{ff}', '\u{20ac}', '\u{10ffff}'][*k]).collect::<String>();
        let (n, m) = ([0, 1, 2, 3, 5, 20][roll(6)], [0, 0, 1, 2, 8][roll(5)]);
        let asked = [[0, 0, 1, 2, 7][roll(5)], [0, 0, 0, 1, 3][roll(5)]];
        (bytes(&of[0]), bytes(&of[1]), text(&of[2]), text(&of[3]), n, m, asked, roll(2) == 0)
    });
    made.collect()
}
fn each(mut run: impl FnMut(&[u8], &[u8], &str, &str, usize, usize, [usize; 2], bool)) {
    static ALL: std::sync::OnceLock<Vec<Input>> = std::sync::OnceLock::new();
    for (s, r, t, u, n, m, asked, peeked) in ALL.get_or_init(inputs) {
        run(s, r, t, u, *n, *m, *asked, *peeked);
    }
}
"#;

struct Program {
    kind: Kind,
    asks: [String; 3],
    says: String,
}

impl Program {
    fn new(dice: &mut Dice) -> Program {
        let kind = Kind::new(dice);
        let len = if kind.exact { "len()" } else { "size_hint().0" };
        let asks = std::array::from_fn(|_| kind.asked(dice));
        Program { asks, says: dice.pick(&SAYS).replace("LEN", len), kind }
    }

    fn text(&self, i: usize) -> String {
        let [a, b, d] = &self.asks;
        format!(
            "pub fn f{i}<'a>(c: &mut {}) -> (u32, u32, u32) {{ let a = {a}; let b = {b}; (a, b, {d}) }}\n",
            self.kind.ty
        )
    }

    /// Whether it says what is so for each that it is run on.
    fn call(&self, i: usize) -> String {
        let old = if self.kind.exact { "c.len()" } else { "c.size_hint().0" };
        let peek = if self.kind.peeks { "if peeked { c.peek(); }" } else { "" };
        let behind = if self.kind.back { "for _ in 0..asked[1] { c.next_back(); }" } else { "" };
        let made = &self.kind.made;
        format!(
            "let mut all = true;
            each(|s, r, t, u, n, m, asked, peeked| {{
                let mut c = {made};
                for _ in 0..asked[0] {{ c.next(); }}
                {behind}
                {peek}
                let old = {old};
                let ret = f{i}(&mut c);
                all &= {};
            }});
            print!(\"{{all}}\");\n",
            self.says.replace(&format!("old({old})"), "old")
        )
    }

    fn checked(&self, i: usize) -> String {
        format!("/// ensures: {}\n{}", self.says, self.text(i))
    }
}

/// What goes over some of an iterator that is still there, or over all of it, leaves the rest.
#[test]
fn what_is_left_of_a_lent_iterator_is_known() {
    sorted(
        r#"
use std::iter::*;
use std::slice::Iter;
use std::str::{CharIndices, Chars};
/// ensures: true
pub fn few(c: &mut Chars<'_>) { if c.by_ref().take(3).count() < 3 { assert!(c.next().is_none()); } }
/// ensures: true
pub fn few_cannot_prove_this(c: &mut Chars<'_>) {
    if c.by_ref().take(3).count() == 3 { assert!(c.next().is_none()); }
}
/// ensures: true
pub fn few_of_the_last(c: &mut Rev<CharIndices<'_>>) {
    let n = c.by_ref().take(2).count();
    if let Some((i, _)) = c.next() { assert!(n == 2 && i <= usize::MAX - 2); }
}
/// ensures: ret.is_some() || c.as_str().len() == 0
pub fn last(c: &mut Chars<'_>) -> Option<char> { c.by_ref().take(3).last() }
/// ensures: ret.is_none() || c.as_str().len() == 0
pub fn last_cannot_prove_this(c: &mut Chars<'_>) -> Option<char> { c.by_ref().take(3).last() }
/// ensures: c.len() == 0
pub fn emptied(c: &mut Iter<'_, u8>) { c.by_ref().last(); }
/// ensures: c.len() + 1 == old(c.len())
pub fn emptied_cannot_prove_this(c: &mut Iter<'_, u8>) { c.by_ref().last(); }
/// ensures: ret == s.len()
pub fn goes_on(s: &[u8]) -> usize { let mut c = s.iter().enumerate(); c.by_ref().count(); s.len() - c.len() }
/// ensures: ret < 256
pub fn peeked(c: &mut Peekable<Iter<'_, u8>>) -> u32 { c.peek().copied().map_or(9, |x| *x as u32) }
/// ensures: ret < 255
pub fn peeked_cannot_prove_this(c: &mut Peekable<Iter<'_, u8>>) -> u32 {
    c.peek().copied().map_or(9, |x| *x as u32)
}
/// ensures: ret == (**a == **b)
pub fn one_cannot_prove_this(a: &&u8, b: &&u8) -> bool {
    std::ptr::eq(Some(a).copied().unwrap(), Some(b).copied().unwrap())
}
/// ensures: *ret == **a
pub fn one<'a>(a: &&'a u8) -> &'a u8 { Some(a).copied().unwrap() }
/// ensures: c.len() <= old(c.len())
pub fn after_some(c: &mut Peekable<Iter<'_, u8>>) { c.by_ref().take(3).count(); }
/// ensures: old(c.size_hint().0) < 2 || ret.is_some()
pub fn at_the_end(c: &mut Peekable<Chars<'_>>) -> Option<char> {
    let last = c.by_ref().last();
    assert!(c.peek().is_none());
    last
}
/// ensures: ret != Some(200)
pub fn at_the_end_cannot_prove_this(c: &mut Peekable<Copied<Iter<'_, u8>>>) -> Option<u8> {
    c.by_ref().last()
}
/// ensures: ret == c.len()
pub fn count(c: Peekable<Iter<'_, u8>>) -> usize { c.count() }
/// ensures: ret == c.len()
pub fn count_cannot_prove_this(mut c: Peekable<Iter<'_, u8>>) -> usize { c.next(); c.count() }
/// ensures: ret == s.last().copied()
pub fn seen(s: &[u8]) -> Option<u8> { let mut c = s.iter().copied().peekable(); c.peek(); c.last() }
/// ensures: ret.is_some()
pub fn seen_cannot_prove_this(s: &[u8]) -> Option<u8> {
    let mut c = s.iter().copied().peekable();
    c.peek();
    c.last()
}
"#,
    );
}

#[test]
fn random_iterators_give_what_they_have_left() {
    let Some(rustc) = rustc() else {
        eprintln!("skipped: no compiler");
        return;
    };
    let (seed, cases, mut dice) = sweep(60);
    let programs: Vec<Program> = (0..cases).map(|_| Program::new(&mut dice)).collect();
    let dir = std::env::temp_dir().join(format!("verif-adapted-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let run: Vec<String> = programs.iter().enumerate().map(|(i, p)| p.text(i)).collect();
    let rows = compile_and_run(&rustc, &dir, RUN, &run, |i| programs[i].call(i));
    assert_eq!(rows.len(), programs.len(), "all of them compile");

    let mut text = String::from(
        "use std::iter::*;\nuse std::{slice::Iter, str::{Bytes, CharIndices, Chars}};\n",
    );
    let mut wanted = Vec::new();
    for (&i, row) in &rows {
        write!(text, "{}", programs[i].checked(i)).unwrap();
        wanted.push((format!("f{i}"), i, row == "true"));
    }
    agrees(&dir, &text, &wanted, |i| programs[i].checked(i));
}
