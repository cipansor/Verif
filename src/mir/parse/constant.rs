//! Literals: integers, bounds, strings and `core::fmt` templates.

use crate::mir::parse::ir::{Const, Ty};
use crate::mir::parse::place::type_in_impl_path;

/// Parse a Rust string literal exactly as `rustc --emit=mir` prints it.
///
/// The dump writes a `str` constant with double quotes and Rust's own escapes
/// (`"a\"b"`, `"\u{1f600}"`), so the raw text between the quotes is not the value.
/// Only a string that *starts* with a quote is a literal: a path constant
/// (`core::num::MAX`) and an enum construction (`Mode::Idle`) are not, and reading
/// one as a string would invent a message. The escapes decoded here are the ones
/// the pretty-printer emits: `\n \r \t \\ \" \0`, `\xNN`, and `\u{…}`.
pub fn parse_str_literal(s: &str) -> Option<String> {
    let t = s.trim();
    let inner = t.strip_prefix('"')?.strip_suffix('"')?;
    let mut out = String::new();
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next()? {
            'n' => out.push('\n'),
            'r' => out.push('\r'),
            't' => out.push('\t'),
            '\\' => out.push('\\'),
            '"' => out.push('"'),
            '\'' => out.push('\''),
            '0' => out.push('\0'),
            'x' => {
                let hi = chars.next()?.to_digit(16)?;
                let lo = chars.next()?.to_digit(16)?;
                out.push(char::from((hi * 16 + lo) as u8));
            }
            'u' => {
                // `\u{1f600}`: the braces are part of the escape.
                if chars.next()? != '{' {
                    return None;
                }
                let mut hex = String::new();
                for c in chars.by_ref() {
                    if c == '}' {
                        break;
                    }
                    hex.push(c);
                }
                out.push(char::from_u32(u32::from_str_radix(&hex, 16).ok()?)?);
            }
            // An escape the printer does not emit is not silently dropped: a
            // literal this reader does not understand must not become a wrong
            // message, so the whole literal is refused.
            _ => return None,
        }
    }
    Some(out)
}

/// Parse a Rust *byte*-string literal as `rustc --emit=mir` prints it (`b"…"`).
///
/// The dump escapes a byte string byte by byte, so a non-ASCII byte appears as
/// `\xNN` rather than as a `char`; the escapes are decoded to raw bytes, not to
/// UTF-8. Returns `None` for anything that is not a byte-string literal, so a
/// caller can tell "not this shape" from "an empty byte string".
pub fn parse_byte_str_literal(s: &str) -> Option<Vec<u8>> {
    let t = s.trim();
    let inner = t.strip_prefix("b\"")?.strip_suffix('"')?;
    let mut out = Vec::new();
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            // A literal character is UTF-8 encoded, matching how rustc writes a
            // printable non-ASCII byte in a byte string.
            let mut buf = [0u8; 4];
            out.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
            continue;
        }
        match chars.next()? {
            'n' => out.push(b'\n'),
            'r' => out.push(b'\r'),
            't' => out.push(b'\t'),
            '\\' => out.push(b'\\'),
            '"' => out.push(b'"'),
            '\'' => out.push(b'\''),
            '0' => out.push(0),
            'x' => {
                let hi = chars.next()?.to_digit(16)?;
                let lo = chars.next()?.to_digit(16)?;
                out.push((hi * 16 + lo) as u8);
            }
            _ => return None,
        }
    }
    Some(out)
}

/// Render the pieces of a `format_args!` message into the message a reader wants.
///
/// Edition 2024 does not put a literal `panic!("a{}b", x)` in the MIR; it puts the
/// *pieces* (`["a", "b"]`) and, separately, the arguments. The number of arguments
/// is `P` (the piece count) or `P - 1`: `format_args!` interleaves each argument
/// with a piece, and the two shapes are "an argument in every gap" (`P - 1` of
/// them, `{}` between each adjacent pair) and "one more argument after the last
/// piece" (`P`, the extra one appended). `new_const` has no arguments at all, so
/// its pieces are concatenated as they stand.
///
/// This matters for the message, not for the count: a `panic!("{} tail", x)`
/// prints `["", " tail"]` with *one* argument, so joining every gap would claim
/// two placeholders and the report would say `{} tail{}` for a message that has
/// one. A `Count` argument (dynamic width/precision) is not produced by a panic
/// message, so it cannot appear here.
pub fn join_format_pieces(pieces: &[String], args: usize) -> String {
    if pieces.is_empty() {
        return String::new();
    }
    let gaps = (pieces.len() - 1).min(args);
    let mut out = String::new();
    for (i, p) in pieces.iter().enumerate() {
        if i > 0 {
            out.push_str("{}");
        }
        out.push_str(p);
    }
    for _ in gaps..args {
        out.push_str("{}");
    }
    out
}

/// Decode the `b"…"` template of `Arguments::new::<LEN, N>(const b"…", …)`.
///
/// The encoding is `core`'s own (see `core::fmt::rt` and the comment on
/// `fmt::Arguments`): `0x00` ends the template, a byte `< 0x80` introduces that
/// many literal bytes, `0x80` introduces a `u16` little-endian length followed by
/// that many literal bytes, `0xC0` is a placeholder for the next argument with
/// default options, and any other byte `> 0xC0` is a placeholder with custom
/// options whose low bits say which option words follow. Only the *literal* pieces
/// are needed for a message, so the option words are skipped by their fixed sizes
/// and a `{}` is emitted for each placeholder -- the same rendering
/// [`join_format_pieces`] gives the `new_v1` shape. A malformed template is
/// refused rather than guessed at, so a printer change surfaces as an unmodelled
/// panic rather than as a wrong message.
pub fn decode_format_template(bytes: &[u8]) -> Option<Vec<String>> {
    let mut pieces = Vec::new();
    let mut lit = String::new();
    let mut i = 0usize;
    let read_u16 = |i: &mut usize| -> Option<u16> {
        let v = u16::from_le_bytes([*bytes.get(*i)?, *bytes.get(*i + 1)?]);
        *i += 2;
        Some(v)
    };
    while i < bytes.len() {
        let n = bytes[i];
        i += 1;
        if n == 0 {
            pieces.push(lit);
            return Some(pieces);
        } else if n < 0x80 {
            let end = i + n as usize;
            let s = bytes.get(i..end)?;
            lit.push_str(std::str::from_utf8(s).ok()?);
            i = end;
        } else if n == 0x80 {
            let len = read_u16(&mut i)? as usize;
            let end = i + len;
            lit.push_str(std::str::from_utf8(bytes.get(i..end)?).ok()?);
            i = end;
        } else if n == 0xC0 {
            pieces.push(std::mem::take(&mut lit));
        } else {
            // Custom options: the low bits say which words follow, in order.
            if n & 1 != 0 {
                i += 4;
            }
            if n & 2 != 0 {
                i += 2;
            }
            if n & 4 != 0 {
                i += 2;
            }
            if n & 8 != 0 {
                i += 2;
            }
            if i > bytes.len() {
                return None;
            }
            pieces.push(std::mem::take(&mut lit));
        }
    }
    None
}

/// Parse a constant like `0_u32`, `true`, `255_u32`, `()`.
pub(super) fn parse_const(s: &str) -> Const {
    let t = s.trim();
    if let Some(bytes) = parse_byte_str_literal(t) {
        return Const::Bytes(bytes);
    }
    if let Some(text) = parse_str_literal(t) {
        return Const::Str(text);
    }
    if t == "true" {
        return Const::Bool(true);
    }
    if t == "false" {
        return Const::Bool(false);
    }
    if t == "()" {
        return Const::Unit;
    }
    // `<digits>_<ty>` — the suffix is the type, not part of the number.
    if let Some((num, ty)) = t.rsplit_once('_') {
        let ty = Ty::parse(ty);
        let digits = num.replace('_', "");
        if let Ok(v) = digits.parse::<u128>() {
            return Const::UInt(v, Some(ty));
        }
        // A *negative* literal, as in `const -1_i16`. The dump prints it with a
        // sign, which `u128` will not take, so it is read as a magnitude and
        // stored as the two's-complement bit pattern at the type's width. This is
        // the value the machine actually compares against; refusing it would leave
        // `b == -1` unknown and hide the `MIN / -1` overflow behind an
        // unmodelled condition.
        if let Some(mag) = digits.strip_prefix('-') {
            if let (Ok(mag), Some(w)) = (mag.parse::<u128>(), ty.width()) {
                if w < 128 {
                    let mask = (1u128 << w) - 1;
                    return Const::UInt((0u128.wrapping_sub(mag)) & mask, Some(ty));
                }
            }
        }
    }
    if let Ok(v) = t.parse::<u128>() {
        return Const::UInt(v, None);
    }
    // Associated constants. rustc prints these two ways: the long form
    // `core::num::<impl u16>::MAX`, and the short `i8::MIN` when the type is a
    // primitive. Both name an integer bound, and the value is recovered from the
    // type rather than guessed. Only the standard integer types are recognized;
    // anything else stays `Other` and becomes unknown downstream.
    if let Some((prefix, name)) = t.rsplit_once("::") {
        if name == "MAX" || name == "MIN" {
            let ty = type_in_impl_path(t).or_else(|| {
                let p = Ty::parse(prefix);
                if p.width().is_some() { Some(p) } else { None }
            });
            if let Some(ty) = ty {
                if let Some(w) = ty.width() {
                    // `MAX` is `2^(w-1) - 1` for a signed type and `2^w - 1` for
                    // an unsigned one. `MIN` is the *most negative* value for a
                    // signed type, whose bit pattern is the top bit alone, and
                    // zero for an unsigned one. Returning zero for both used to
                    // make `a != i8::MIN` mean `a != 0`, so the assert guarding a
                    // signed negation looked dischargeable and the negation was
                    // reported panic-free.
                    //
                    // A `char` is the exception, and the exception is why this
                    // reads the *type* rather than its width: `char::MAX` is the
                    // Unicode scalar maximum `0x10FFFF`, not `2^32 - 1`. `char` is
                    // modelled at 32 bits so a `char` comparison is exact, but the
                    // value a bound *names* is a property of the type, and taking
                    // it from the width made `c == char::MAX` a comparison against
                    // `0xffffffff` -- a false proof for a body that reads the real
                    // maximum. The `char` bounds are named here because a `char`
                    // has no signed/unsigned split: `MAX` is the top scalar value
                    // and `MIN` is `'\0'`.
                    let v = match (name, ty.is_signed()) {
                        ("MAX", _) if ty == Ty::Char => 0x10FFFF,
                        ("MIN", _) if ty == Ty::Char => 0,
                        ("MAX", true) => (1u128 << (w - 1)) - 1,
                        ("MAX", false) => {
                            if w == 64 {
                                u128::from(u64::MAX)
                            } else {
                                (1u128 << w) - 1
                            }
                        }
                        ("MIN", true) => 1u128 << (w - 1),
                        _ => 0,
                    };
                    return Const::UInt(v, Some(ty));
                }
            }
        }
    }
    Const::Other(t.to_string())
}
