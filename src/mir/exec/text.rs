//! What is known of text: that a `str` and a `String` hold UTF-8.
//!
//! That is a fact about each byte of an input that is text: it is in one whole character, which
//! begins at most three bytes before it. A query about some of the bytes is told so of each of
//! them, and that is all it has to be told. Two characters that both hold a byte are the same
//! one, since only the first byte of one can begin it, so whatever a query finds for these bytes
//! is part of a text: the characters they are in, with anything between those.

use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{Chars, Index, Seq, Text, Value, constant};
use crate::mir::parse::{Int, Ty};
use crate::smt::{self, Pred, Var};
use std::collections::{BTreeMap, BTreeSet};

/// How many bytes the longest character has.
pub(super) const LONGEST: u64 = 4;

/// An element of an input that is a byte of a text, or that was only looked at because it is
/// near one which something reads.
#[derive(Clone, Debug)]
pub(super) struct Byte {
    pub(super) origin: u32,
    pub(super) at: Index,
    /// Whether something read it for itself.
    pub(super) asked: bool,
    /// Whether it is the one before one that was. Where that begins a character hangs on it.
    pub(super) is_before: bool,
    /// That it is in a character, once something needed it.
    fact: Option<Pred>,
}

impl Byte {
    pub(super) fn new(origin: u32, at: Index, asked: bool) -> Byte {
        Byte { origin, at, asked, is_before: false, fact: None }
    }
}

/// Whether a byte is between two numbers, which are in it as well.
fn between(b: Var, least: u8, most: u8) -> Pred {
    smt::and(smt::uge_const(b, least.into()), smt::ule_const(b, most.into()))
}

/// Whether a byte goes on with a character that began before it.
pub(super) fn goes_on(b: Var) -> Pred {
    between(b, 0x80, 0xBF)
}

/// Whether a byte begins a character of so many bytes.
fn begins(b: Var, bytes: u64) -> Pred {
    match bytes {
        1 => smt::ult_const(b, 0x80),
        2 => between(b, 0xC2, 0xDF),
        3 => between(b, 0xE0, 0xEF),
        _ => between(b, 0xF0, 0xF4),
    }
}

/// Whether the second byte of a character can be behind the first, which begins one of some
/// length. Not each can: there would be two ways to write some characters, and there would be
/// ones that there are not.
fn follows(first: Var, second: Var, bytes: u64) -> Pred {
    let except = |of: u8, least, most, rest| {
        let this = smt::eq_const(first, of.into());
        smt::or(smt::and(this, between(second, least, most)), smt::and(smt::not(this), rest))
    };
    match bytes {
        3 => except(0xE0, 0xA0, 0xBF, except(0xED, 0x80, 0x9F, goes_on(second))),
        4 => except(0xF0, 0x90, 0xBF, except(0xF4, 0x80, 0x8F, goes_on(second))),
        _ => goes_on(second),
    }
}

/// Whether a byte is in one whole character. `near` gives the byte so far from it and whether
/// there is one.
pub(super) fn is_in_one(near: &dyn Fn(i64) -> (Pred, Var)) -> Pred {
    let mut any = smt::truth(false);
    for bytes in 1..=LONGEST as i64 {
        for before in 0..bytes {
            let (mut there, first) = near(-before);
            there = smt::and(there, begins(first, bytes as u64));
            for k in 1..bytes {
                if smt::truth_of(there) == Some(false) {
                    break;
                }
                let (is, b) = near(k - before);
                let right = if k == 1 { follows(first, b, bytes as u64) } else { goes_on(b) };
                there = smt::and(there, smt::and(is, right));
            }
            any = smt::or(any, there);
        }
    }
    any
}

/// A character in a text.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Char {
    /// Where its first byte is.
    pub(crate) at: Var,
    /// How many bytes it has.
    pub(crate) width: Var,
    pub(crate) value: Var,
}

fn number(k: u64) -> Var {
    smt::word(k.into(), 64)
}

/// How many bytes the character has that a byte begins.
fn width_from(first: Var) -> Var {
    let below = |k| smt::ult_const(first, k);
    let long = smt::ite(below(0xF0), number(3), number(4));
    smt::ite(below(0x80), number(1), smt::ite(below(0xE0), number(2), long))
}

/// The character that some bytes are, the first of which begins one of that length.
fn joined(bytes: &[Var]) -> Var {
    let (first, rest) = bytes.split_first().expect("at least one byte");
    let low = |b: Var, bits: u32| smt::band(smt::truncate(b, 32), smt::word((1 << bits) - 1, 32));
    let first = low(*first, if rest.is_empty() { 7 } else { 6 - rest.len() as u32 });
    rest.iter().fold(first, |all, b| smt::bor(smt::shl(all, 6), low(*b, 6)))
}

/// How many bytes a character takes.
pub(crate) fn width_of(c: Var) -> Var {
    let below = |k| smt::ult_const(c, k);
    let long = smt::ite(below(0x1_0000), number(3), number(4));
    smt::ite(below(0x80), number(1), smt::ite(below(0x800), number(2), long))
}

/// The bytes of a character, as a text.
pub(crate) fn encoded(c: Var) -> Seq {
    let (is_one, is_two) = (smt::ult_const(c, 0x80), smt::ult_const(c, 0x800));
    let is_three = smt::ult_const(c, 0x1_0000);
    let cut = |v: Var| smt::truncate(v, 8);
    // The first byte of a longer one says how long it is, and has what is left of the number.
    let first = |mark: u128, by: u32| cut(smt::bor(smt::word(mark, 32), smt::lshr(c, by)));
    let rest = |by: u32| {
        let six = smt::band(smt::lshr(c, by), smt::word(0x3F, 32));
        cut(smt::bor(smt::word(0x80, 32), six))
    };
    let bytes = [
        smt::ite(
            is_one,
            cut(c),
            smt::ite(is_two, first(0xC0, 6), smt::ite(is_three, first(0xE0, 12), first(0xF0, 18))),
        ),
        smt::ite(is_two, rest(0), smt::ite(is_three, rest(6), rest(12))),
        smt::ite(is_three, rest(0), rest(6)),
        rest(0),
    ];
    let len = width_of(c);
    let there = constant(len).unwrap_or(LONGEST) as usize;
    let bytes = bytes[..there].iter().map(|b| Value::Word(*b, Int::U8)).collect();
    let Value::Seq(s) = Value::array(Ty::U8, bytes) else { unreachable!("a sequence") };
    Seq { len, text: Text::Utf8, ..s }
}

/// Whether a number is one that a `char` can be.
pub(crate) fn is_char(v: Var) -> Pred {
    let is_surrogate = smt::and(smt::uge_const(v, 0xD800), smt::ule_const(v, 0xDFFF));
    smt::and(smt::ule_const(v, 0x10_FFFF), smt::not(is_surrogate))
}

/// The same letter as a small one, for a letter of ASCII.
pub(crate) fn lower(c: Var) -> Var {
    let is_capital = smt::and(smt::uge_const(c, 0x41), smt::ule_const(c, 0x5A));
    smt::ite(is_capital, smt::add(c, smt::word(0x20, smt::bits(c))), c)
}

/// The same letter as a capital one, for a letter of ASCII.
pub(crate) fn upper(c: Var) -> Var {
    let is_small = smt::and(smt::uge_const(c, 0x61), smt::ule_const(c, 0x7A));
    smt::ite(is_small, smt::sub(c, smt::word(0x20, smt::bits(c))), c)
}

/// `char::is_whitespace`, which is what Unicode calls `White_Space` and will not change.
pub(crate) fn is_white(c: Var) -> Pred {
    let is = |k: u128| smt::eq_const(c, k);
    let from = |a: u128, b: u128| smt::and(smt::uge_const(c, a), smt::ule_const(c, b));
    let one = [0x20, 0x85, 0xA0, 0x1680, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000].map(is);
    smt::or(smt::any(&one), smt::or(from(0x9, 0xD), from(0x2000, 0x200A)))
}

impl Chars {
    /// What the iterator gives for a character.
    pub(crate) fn item(&self, c: Char) -> Value {
        let value = Value::Word(c.value, Int::Char);
        if self.placed { Value::tuple(vec![Value::usize(c.at), value]) } else { value }
    }

    /// Where the last character that is left ends.
    pub(crate) fn end(&self, cx: &Symbols<'_>) -> Var {
        smt::sub(cx.settled(self.of.len), self.back)
    }
}

impl Symbols<'_> {
    /// The byte at an index of a text. One behind the end is of no matter.
    pub(crate) fn byte_in(&self, s: &Seq, at: Var) -> Option<Var> {
        match constant(at).zip(constant(self.settled(s.len))) {
            Some((k, n)) if k >= n => Some(smt::word(0, 8)),
            _ => self.force(&self.element(s, Index::of(at))).word(),
        }
    }

    /// The byte that is so far from one that is read for itself, `after` it or before it. What
    /// is asked of a character is asked of its first byte, or of its last.
    fn near(&self, s: &Seq, at: Var, by: u64, after: bool) -> Option<Var> {
        let at = match (constant(at), after) {
            (Some(at), false) if at < by => return Some(smt::word(0, 8)),
            (_, false) => smt::sub(at, number(by)),
            _ => smt::add(at, number(by)),
        };
        let outer = self.aside.replace(true);
        let byte = self.byte_in(s, at);
        self.aside.set(outer);
        byte
    }

    /// Whether a character begins at an index in front of the end.
    pub(crate) fn begins(&self, s: &Seq, at: Var) -> Option<Pred> {
        Some(smt::not(goes_on(self.byte_in(s, at)?)))
    }

    /// `s.is_char_boundary(at)`
    pub(crate) fn is_boundary(&self, s: &Seq, at: Var) -> Option<Pred> {
        let len = self.settled(s.len);
        let end = smt::or(smt::eq_const(at, 0), smt::eq(at, len));
        let inside = smt::ult(at, len);
        match (smt::truth_of(end), smt::truth_of(inside)) {
            (Some(true), _) => Some(end),
            (_, Some(false)) => Some(end),
            _ => Some(smt::or(end, smt::and(inside, self.begins(s, at)?))),
        }
    }

    /// The characters that are left behind `n` of them, or in front of the last `n`, and what is
    /// known of where that is: how many bytes they take only they can say.
    pub(super) fn past_chars(&self, of: &Chars, n: Var, back: bool) -> Option<(Chars, Pred)> {
        let end = of.end(self);
        let at = self.left_open(64, "how many bytes some characters take".into());
        let far = if back { smt::sub(end, at) } else { smt::sub(at, of.front) };
        let left = smt::sub(end, of.front);
        let known = [
            smt::ule(of.front, at),
            smt::ule(at, end),
            self.is_boundary(&of.of, at)?,
            // Each has one byte at least, unless there are no more, and four at most.
            smt::ule(smt::ite(smt::ult(n, left), n, left), far),
            smt::or(smt::uge_const(n, 1 << 61), smt::ule(far, smt::mul(n, number(LONGEST)))),
        ];
        let mut next = of.clone();
        match back {
            true => next.back = smt::sub(self.settled(of.of.len), at),
            false => next.front = at,
        }
        Some((next, smt::all(&known)))
    }

    /// The character that begins at an index.
    pub(crate) fn char_at(&self, s: &Seq, at: Var) -> Option<Char> {
        let first = self.byte_in(s, at)?;
        let width = width_from(first);
        let most = constant(width).unwrap_or(LONGEST);
        let mut bytes = vec![first];
        for k in 1..most {
            bytes.push(self.near(s, at, k, true)?);
        }
        let of = |n: u64| joined(&bytes[..n as usize]);
        let value = (1..most)
            .rev()
            .fold(of(most), |more, n| smt::ite(smt::eq_const(width, n.into()), of(n), more));
        Some(Char { at, width, value })
    }

    /// The character that ends in front of an index other than 0.
    pub(crate) fn char_before(&self, s: &Seq, end: Var) -> Option<Char> {
        let last = self.byte_in(s, smt::sub(end, number(1)))?;
        // The last byte first.
        let mut bytes = vec![last];
        while bytes.len() < LONGEST as usize
            && smt::truth_of(goes_on(bytes[bytes.len() - 1])) != Some(false)
        {
            bytes.push(self.near(s, end, bytes.len() as u64 + 1, false)?);
        }
        let of = |n: usize| {
            let forwards: Vec<Var> = bytes[..n].iter().rev().copied().collect();
            (number(n as u64), joined(&forwards))
        };
        let (width, value) = (1..bytes.len()).rev().fold(of(bytes.len()), |(w, v), n| {
            let (width, value) = of(n);
            let begins = smt::not(goes_on(bytes[n - 1]));
            (smt::ite(begins, width, w), smt::ite(begins, value, v))
        });
        Some(Char { at: smt::sub(end, width), width, value })
    }

    /// The first index from one on that no character goes over, at most `end`, which is one.
    pub(crate) fn boundary_from(&self, s: &Seq, at: Var, end: Var) -> Option<Var> {
        let mut out = smt::add(at, number(LONGEST - 1));
        for k in (0..LONGEST - 1).rev() {
            let here = smt::add(at, number(k));
            let byte = if k == 0 { self.byte_in(s, at) } else { self.near(s, at, k, true) };
            let stops = smt::or(smt::ule(end, here), smt::not(goes_on(byte?)));
            out = smt::ite(stops, here, out);
        }
        Some(smt::ite(smt::ult(at, end), out, end))
    }

    /// What is known of the byte at an index of an input where each of those from another one on
    /// is one of ASCII or goes on with a character: that it is one of ASCII, if the first does
    /// not go on with one. There is nothing for the next to go on with then, and so on.
    pub(super) fn goes_on_as_ascii(&self, origin: u32, from: Var, at: Var) -> Pred {
        let byte = |at| self.beside(origin, Index::of(at));
        let there = smt::and(smt::ule(from, at), smt::ult(at, self.length_of(origin)));
        let begun = smt::and(there, smt::not(goes_on(byte(from))));
        smt::implies(begun, smt::ult_const(byte(at), 0x80))
    }

    /// Whether some bytes are UTF-8.
    pub(crate) fn is_utf8(&self, s: &Seq) -> Result<Pred, String> {
        let of = s.clone();
        let each = move |cx: &Symbols<'_>, i: Var| {
            let len = cx.settled(of.len);
            let failed = std::cell::Cell::new(false);
            let near = |by: i64| {
                let far = number(by.unsigned_abs());
                let there = match by {
                    0 => smt::truth(true),
                    ..0 => smt::ule(far, i),
                    // No sequence of bytes is longer than `isize::MAX`.
                    _ => smt::ult(smt::add(i, far), len),
                };
                let byte = match by {
                    _ if smt::truth_of(there) == Some(false) => Some(smt::word(0, 8)),
                    0 => cx.byte_in(&of, i),
                    _ => cx.near(&of, i, by.unsigned_abs(), by > 0),
                };
                failed.set(failed.get() || byte.is_none());
                (there, byte.unwrap_or(smt::word(0, 8)))
            };
            let holds = is_in_one(&near);
            if failed.get() { Err("bytes that are not known".to_string()) } else { Ok(holds) }
        };
        self.throughout(0, self.settled(s.len), std::rc::Rc::new(each))
    }

    /// That each of these elements which is a byte of a text is in one whole character of it.
    pub(super) fn is_text(&self, elements: &[u32]) -> Pred {
        let mut all = smt::truth(true);
        for v in elements {
            let Some(byte) = self.bytes.borrow().get(v).filter(|b| b.asked).cloned() else {
                continue;
            };
            if !self.is_of_text(byte.origin) {
                continue;
            }
            let fact = byte.fact.unwrap_or_else(|| {
                let fact = self.in_a_character(byte.origin, byte.at);
                if let Some(b) = self.bytes.borrow_mut().get_mut(v) {
                    b.fact = Some(fact);
                }
                fact
            });
            all = smt::and(all, fact);
        }
        all
    }

    fn in_a_character(&self, origin: u32, at: Index) -> Pred {
        let len = self.settled(self.length_of(origin));
        let i = at.word();
        let word = |k: i64| smt::word(k.unsigned_abs().into(), 64);
        let near = |by: i64| {
            let there = match by {
                0 => smt::truth(true),
                ..0 => smt::ule(word(by), i),
                // The text is no longer than `isize::MAX`.
                _ => smt::ult(smt::add(i, word(by)), len),
            };
            let at = match by {
                ..0 => at.minus(word(by)),
                _ => at.plus(word(by)),
            };
            match smt::truth_of(there) {
                Some(false) => (there, smt::word(0, 8)),
                _ => {
                    let byte = self.beside(origin, at);
                    if by == -1 {
                        let mut all = self.bytes.borrow_mut();
                        all.entry(smt::index(byte)).and_modify(|b| b.is_before = true);
                    }
                    (there, byte)
                }
            }
        };
        smt::implies(smt::ult(i, len), is_in_one(&near))
    }

    /// The bytes that are only there to say that others are in a character, and that are in none
    /// of these in an input that was found. The text can have anything there.
    pub(super) fn in_no_character(&self, input: &BTreeMap<u32, u128>) -> BTreeSet<u32> {
        let bytes = self.bytes.borrow();
        let number = |v: Var| smt::evaluate(v, |i| Some(input.get(&i).copied().unwrap_or(0)));
        let mut known: BTreeMap<(u32, u128), u128> = BTreeMap::new();
        let mut asked = Vec::new();
        for (v, b) in bytes.iter() {
            let (Some(value), Some(at)) = (input.get(v), number(b.at.word())) else { continue };
            // Of one that was asked about it is known, whatever the others say.
            if b.asked {
                known.insert((b.origin, at), *value);
                asked.push((b.origin, at));
            } else {
                known.entry((b.origin, at)).or_insert(*value);
            }
        }
        let mut within = BTreeSet::new();
        for (origin, at) in asked {
            let byte = |at: u128| known.get(&(origin, at)).copied().unwrap_or(0);
            let mut first = at;
            while (0x80..0xC0).contains(&byte(first)) && first > 0 && at - first < 3 {
                first -= 1;
            }
            let width = match byte(first) {
                0..=0xBF => 1,
                0xC0..=0xDF => 2,
                0xE0..=0xEF => 3,
                _ => 4,
            };
            within.extend((first..first + width).map(|k| (origin, k)));
        }
        let outside = bytes.iter().filter(|(_, b)| {
            !b.asked && !number(b.at.word()).is_some_and(|at| within.contains(&(b.origin, at)))
        });
        outside.map(|(v, _)| *v).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Whether each byte of these is in one whole character.
    fn holds(bytes: &[u8]) -> bool {
        (0..bytes.len()).all(|i| {
            let near = |by: i64| match i.checked_add_signed(by as isize).and_then(|k| bytes.get(k))
            {
                Some(b) => (smt::truth(true), smt::word((*b).into(), 8)),
                None => (smt::truth(false), smt::word(0, 8)),
            };
            smt::truth_of(is_in_one(&near)).expect("of constants")
        })
    }

    /// Characters at each end of what so many bytes can be, and at each end of what is not one.
    const SOME: [u32; 14] = [
        0, 0x41, 0x7F, 0x80, 0xE9, 0x7FF, 0x800, 0x20AC, 0xD7FF, 0xE000, 0xFFFF, 0x1_0000,
        0x1_F600, 0x10_FFFF,
    ];

    #[test]
    fn a_character_is_the_bytes_that_the_library_says() {
        for c in SOME.map(|c| char::from_u32(c).expect("a character")) {
            let s = encoded(smt::word(c.into(), 32));
            let mut buffer = [0; 4];
            let real = c.encode_utf8(&mut buffer).as_bytes();
            assert_eq!(constant(s.len), Some(real.len() as u64), "{c:?}");
            let bytes: Vec<Var> = real.iter().map(|b| smt::word((*b).into(), 8)).collect();
            assert_eq!(constant(joined(&bytes)), Some(u32::from(c).into()), "{c:?}");
            assert_eq!(constant(width_from(bytes[0])), Some(real.len() as u64), "{c:?}");
            for (k, b) in real.iter().enumerate() {
                let Some(Value::Word(v, _)) = s.contents.written(Index::At(k as u64)) else {
                    panic!("{c:?} has no byte {k}");
                };
                assert_eq!(constant(*v), Some((*b).into()), "{c:?}");
            }
        }
        for c in (0..=0x10_FFFF)
            .filter_map(char::from_u32)
            .filter(|c| *c < '\u{3100}' || SOME.contains(&(*c).into()))
        {
            let is = smt::truth_of(is_white(smt::word(c.into(), 32)));
            assert_eq!(is, Some(c.is_whitespace()), "{c:?}");
        }
    }

    #[test]
    fn text_is_what_the_library_says_is_utf_8() {
        // Each byte that a table of UTF-8 has as an end of some range, and those next to it.
        let ends = [0, 0x41, 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF, 0xC0, 0xC1, 0xC2, 0xDF];
        let more = [0xE0, 0xE1, 0xEC, 0xED, 0xEE, 0xEF, 0xF0, 0xF1, 0xF3, 0xF4, 0xF5, 0xFF];
        let some: Vec<u8> = ends.into_iter().chain(more).collect();
        let check = |bytes: &[u8]| {
            assert_eq!(holds(bytes), std::str::from_utf8(bytes).is_ok(), "{bytes:x?}");
        };
        check(&[]);
        for a in 0..=255 {
            check(&[a]);
            (0..=255).for_each(|b| check(&[a, b]));
        }
        for &a in &some {
            for &b in &some {
                for &c in &some {
                    check(&[a, b, c]);
                    some.iter().for_each(|&d| check(&[a, b, c, d]));
                }
            }
        }
        for &a in &some {
            for &b in &some {
                check(&[0x41, 0xF1, 0x80, a, b]);
                check(&[a, b, 0x80, 0x80, 0x41]);
                check(&[0xC2, 0x80, 0xE1, 0x80, a, b]);
            }
        }
    }
}
