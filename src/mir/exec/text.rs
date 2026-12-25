//! What is known of text: that a `str` and a `String` hold UTF-8.
//!
//! That is a fact about each byte of an input that is text: it is in one whole character, which
//! begins at most three bytes before it. A query about some of the bytes is told so of each of
//! them, and that is all it has to be told. Two characters that both hold a byte are the same
//! one, since only the first byte of one can begin it, so whatever a query finds for these bytes
//! is part of a text: the characters they are in, with anything between those.

use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::Index;
use crate::smt::{self, Pred, Var};
use std::collections::{BTreeMap, BTreeSet};

/// How many bytes the longest character has.
pub(super) const LONGEST: u64 = 4;

/// A byte of an input that is text.
#[derive(Clone, Debug)]
pub(super) struct Byte {
    pub(super) origin: u32,
    pub(super) at: Index,
    /// Whether something read it, and not only what says that the text is UTF-8.
    pub(super) asked: bool,
    /// That it is in a character, once something needed it.
    fact: Option<Pred>,
}

impl Byte {
    pub(super) fn new(origin: u32, at: Index, asked: bool) -> Byte {
        Byte { origin, at, asked, fact: None }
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

impl Symbols<'_> {
    /// That each of these elements which is a byte of a text is in one whole character of it.
    pub(super) fn is_text(&self, elements: &[u32]) -> Pred {
        let mut all = smt::truth(true);
        for v in elements {
            let Some(byte) = self.texts.borrow().get(v).filter(|b| b.asked).cloned() else {
                continue;
            };
            let fact = byte.fact.unwrap_or_else(|| {
                let fact = self.in_a_character(byte.origin, byte.at);
                if let Some(b) = self.texts.borrow_mut().get_mut(v) {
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
                _ => (there, self.beside(origin, at)),
            }
        };
        smt::implies(smt::ult(i, len), is_in_one(&near))
    }

    /// The bytes that are only there to say that others are in a character, and that are in none
    /// of these in an input that was found. The text can have anything there.
    pub(super) fn in_no_character(&self, input: &BTreeMap<u32, u128>) -> BTreeSet<u32> {
        let texts = self.texts.borrow();
        let number = |v: Var| smt::evaluate(v, |i| Some(input.get(&i).copied().unwrap_or(0)));
        let mut known: BTreeMap<(u32, u128), u128> = BTreeMap::new();
        let mut asked = Vec::new();
        for (v, b) in texts.iter() {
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
            let bytes = match byte(first) {
                0..=0xBF => 1,
                0xC0..=0xDF => 2,
                0xE0..=0xEF => 3,
                _ => 4,
            };
            within.extend((first..first + bytes).map(|k| (origin, k)));
        }
        let outside = texts.iter().filter(|(_, b)| {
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
