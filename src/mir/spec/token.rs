//! The contract tokenizer.

use crate::mir::parse::Ty;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Tok {
    Ident(String),
    /// A numeric literal, with its type suffix's `(width, signed)` if it has one.
    ///
    /// `0u8` is *unsigned* and `0i8` is *signed*: rustc gives the literal that
    /// type, so `-1 <= 0u8` is `E0277` (a `u8` cannot be negated) rather than a
    /// signed comparison. Dropping the suffix left the reader no way to tell
    /// `0u8` from a bare `0`, so a mismatched constant pair was read as signed and
    /// an invalid program was silently decided. The *width* matters just as much:
    /// a suffixed literal has a fixed width, and building it at the scope's width
    /// instead turned `128i16` into `0x80` in an 8-bit scope, which a later
    /// `as i32` sign-extended to `-128` and *verified* a false
    /// `ensures: 128i16 as i32 == -128`. A bare literal has no suffix and stays
    /// untyped (`None`), sized contextually.
    Num(u64, Option<(u8, bool)>),
    /// A numeric literal the tokenizer could not read *exactly* -- a digit that
    /// is invalid for its radix, or a value past `u64`.
    ///
    /// It is a distinct token so the parser refuses it rather than reading it as
    /// `0`. Reading every literal as decimal silently truncated `0xFF` to `0`
    /// (the digit run stopped at `x` and the rest was skipped as a type suffix),
    /// and a mis-read constant in a precondition is a false proof: `requires: x
    /// == 0xFF` became `x == 0`, so `ensures: ret == 0` was "proved" for a
    /// function returning `255`. A refusal is safe; a wrong number is not.
    BadNum,
    /// A character literal, as its Unicode scalar value.
    ///
    /// A `char` is a 32-bit value in this model, so `'0'` is `0x30` at width 32
    /// and is *typed* (it does not adapt to meet a narrower operand): `'0' == 0u8`
    /// is `E0308` in Rust, so it must be refused rather than resized. Its
    /// signedness is `Unsigned`, which is what makes `align_widths` see the width
    /// mismatch.
    Char(u32),
    /// A character literal the tokenizer could not read exactly (an unknown
    /// escape, a missing closing quote, a multi-character literal). Refused for
    /// the same reason as [`Tok::BadNum`]: a wrong constant in a precondition is a
    /// false proof.
    BadChar,
    Op(String),
}

/// Read a Rust character literal starting at `start` (which must be a `'`).
///
/// Returns the scalar value and the index just past the closing quote, or `None`
/// for anything this reader cannot spell exactly: an unterminated literal, a
/// literal with more than one character, or an escape it does not know. A byte
/// escape (`'\n'`, `'\u{1F600}'`, `'\\'`, `'\''`) is read; a raw or multi-char
/// literal is refused, because a guessed value in a contract is a false proof.
fn read_char_literal(b: &[char], start: usize) -> Option<(u32, usize)> {
    let mut i = start + 1;
    let v = if *b.get(i)? == '\\' {
        i += 1;
        let e = *b.get(i)?;
        i += 1;
        match e {
            'n' => 0x0a,
            'r' => 0x0d,
            't' => 0x09,
            '\\' => 0x5c,
            '\'' => 0x27,
            '"' => 0x22,
            '0' => 0x00,
            'x' => {
                // `'\xNN'`: exactly two hex digits.
                let hi = b.get(i)?.to_digit(16)?;
                let lo = b.get(i + 1)?.to_digit(16)?;
                i += 2;
                hi * 16 + lo
            }
            'u' => {
                // `'\u{...}'`: a braced hex scalar value.
                if *b.get(i)? != '{' {
                    return None;
                }
                i += 1;
                let mut n = 0u32;
                let mut any = false;
                while let Some(d) = b.get(i).and_then(|c| c.to_digit(16)) {
                    n = n.checked_mul(16)?.checked_add(d)?;
                    any = true;
                    i += 1;
                }
                if !any || *b.get(i)? != '}' {
                    return None;
                }
                i += 1;
                n
            }
            _ => return None,
        }
    } else {
        let ch = *b.get(i)?;
        // A single character, and not the closing quote (an empty literal `''`).
        if ch == '\'' {
            return None;
        }
        i += 1;
        ch as u32
    };
    // Exactly one closing quote, and no more characters in the literal.
    if *b.get(i)? != '\'' {
        return None;
    }
    // A `char` must be a Unicode scalar value.
    char::from_u32(v)?;
    Some((v, i + 1))
}

pub(super) fn tokenize(s: &str) -> Vec<Tok> {
    let mut out = Vec::new();
    let b: Vec<char> = s.chars().collect();
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        if c == '\'' {
            // A character literal. Read it exactly or refuse it: a wrong constant
            // in a precondition is a false proof, and `'0'` is the everyday way a
            // contract names a byte.
            match read_char_literal(&b, i) {
                Some((v, next)) => {
                    out.push(Tok::Char(v));
                    i = next;
                }
                None => {
                    out.push(Tok::BadChar);
                    // Consume to the end of the would-be literal so the scan makes
                    // progress and the parser sees one refusal rather than a
                    // cascade of stray tokens.
                    i += 1;
                    while i < b.len() && b[i] != '\'' {
                        i += 1;
                    }
                    i = (i + 1).min(b.len());
                }
            }
            continue;
        }
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c.is_ascii_digit() {
            // A radix prefix, or a plain decimal. `0x`/`0b`/`0o` is always a prefix
            // when it starts a literal: `0xg` is a malformed hex literal, not a
            // decimal `0` followed by an identifier, and reading it as the latter
            // would be the same silent truncation this scan exists to avoid.
            let radix = if c == '0' {
                match b.get(i + 1) {
                    Some('x' | 'X') => {
                        i += 2;
                        16
                    }
                    Some('b' | 'B') => {
                        i += 2;
                        2
                    }
                    Some('o' | 'O') => {
                        i += 2;
                        8
                    }
                    _ => 10,
                }
            } else {
                10
            };
            // Take the longest run of digits and `_` separators. A `_` between
            // digits is a separator; the run stops at anything else, which is how a
            // type suffix (`100u32`) is left for the loop below.
            let mut digits = String::new();
            // The signedness and width of the literal's type suffix, if it has one.
            let mut suffix: Option<(u8, bool)> = None;
            while i < b.len() && (b[i].is_digit(radix) || b[i] == '_') {
                if b[i] != '_' {
                    digits.push(b[i]);
                }
                i += 1;
            }
            // Skip a type suffix (`100u32`, `0xFF_i32`) so the literal stays a
            // number. It must be one of the integer type names: `0xFFg` is
            // malformed, and swallowing the `g` as a suffix would read the literal
            // as a well-formed `255` -- the same silent mis-read this scan exists
            // to avoid. A trailing `_` (`100_`) is a separator, not a suffix, and
            // Rust accepts it.
            if b.get(i).is_some_and(|d| d.is_ascii_alphabetic()) {
                let sfx_start = i;
                while i < b.len() && (b[i].is_alphanumeric() || b[i] == '_') {
                    i += 1;
                }
                let sfx: String = b[sfx_start..i].iter().collect();
                if !matches!(
                    sfx.as_str(),
                    "i8" | "i16"
                        | "i32"
                        | "i64"
                        | "i128"
                        | "isize"
                        | "u8"
                        | "u16"
                        | "u32"
                        | "u64"
                        | "u128"
                        | "usize"
                ) {
                    out.push(Tok::BadNum);
                    continue;
                }
                // The suffix is the literal's *type*, so it is what makes `0u8`
                // unsigned and gives it a fixed width. Both are recorded rather
                // than dropped: dropping the sign left a mismatched constant pair
                // (`-1 <= 0u8`) with no unsigned side to see, so it was read as a
                // signed comparison and an invalid program was silently decided;
                // dropping the *width* built `128i16` at the scope's width, which a
                // later widening cast sign-extended to `-128` -- a false proof.
                let ty = Ty::parse(&sfx);
                // The width is recorded as the suffix's *own* width, including
                // `u128`/`i128`'s 128: the reader refuses that width in `parse_atom`
                // (the engine's words stop at 64), and keeping the true number here
                // is what lets the refusal name it. A `usize`/`isize` suffix is 64.
                let (signed, width) = (ty.is_signed(), ty.width().unwrap_or(64));
                suffix = Some((width, signed));
            }
            // Anything the run did not consume is a malformed literal: a digit not
            // valid for the radix (`0b12`, `0o9`), or a value past `u64`. Refuse
            // rather than take a partial value -- a wrong number in a precondition
            // is a false proof, a refusal is not.
            let exact = i == b.len() || (!b[i].is_alphanumeric() && b[i] != '_');
            let val =
                if digits.is_empty() { None } else { u64::from_str_radix(&digits, radix).ok() };
            match (exact, val) {
                (true, Some(v)) => out.push(Tok::Num(v, suffix)),
                _ => out.push(Tok::BadNum),
            }
            continue;
        }
        if c.is_alphabetic() || c == '_' {
            let mut n = String::new();
            while i < b.len() && (b[i].is_alphanumeric() || b[i] == '_') {
                n.push(b[i]);
                i += 1;
            }
            out.push(Tok::Ident(n));
            continue;
        }
        let two: String = b[i..(i + 2).min(b.len())].iter().collect();
        if ["==", "!=", "<=", ">=", "<<", ">>", "&&", "||"].contains(&two.as_str()) {
            out.push(Tok::Op(two));
            i += 2;
            continue;
        }
        out.push(Tok::Op(c.to_string()));
        i += 1;
    }
    out
}
