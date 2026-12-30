//! Literals: integers, bounds, strings and `core::fmt` templates.

use crate::mir::parse::ir::Const;
use crate::mir::parse::place::type_in_impl_path;
use crate::mir::parse::ty::{Int, Real, Ty};
use crate::smt::mask;

/// Parse a Rust string literal exactly as the MIR has it.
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

/// Parse a Rust *byte*-string literal as the MIR has it (`b"…"`).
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

/// What a format string asks for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Template {
    /// The literals: one in front of each placeholder, and one behind the last.
    pub pieces: Vec<String>,
    /// Which argument each placeholder is for.
    pub order: Vec<usize>,
    /// Whether none of them asks for anything but the argument.
    pub is_plain: bool,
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
///
pub fn decode_format_template(bytes: &[u8]) -> Option<Template> {
    let mut is_plain = true;
    let (mut order, mut next) = (Vec::new(), 0);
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
            return Some(Template { pieces, order, is_plain });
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
            order.push(next);
            next += 1;
        } else {
            // Custom options: the low bits say which words follow, in order.
            is_plain &= n == 0xC8;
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
                // Which argument it is, where that is not the next one.
                next = read_u16(&mut i)?.into();
            }
            order.push(next);
            next += 1;
            if i > bytes.len() {
                return None;
            }
            pieces.push(std::mem::take(&mut lit));
        }
    }
    None
}

/// Parse a constant like `0_u32`, `true`, `255_u32`, `()`.
pub(crate) fn parse_const(s: &str) -> Const {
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
    if let Some(c) = parse_char_literal(t) {
        return Const::UInt(u128::from(u32::from(c)), Some(Ty::Char));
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
                return Const::UInt(mag.wrapping_neg() & mask(w), Some(ty));
            }
        }
    }
    if let Ok(v) = t.parse::<u128>() {
        return Const::UInt(v, None);
    }
    // `1.5f32`, `-0f64`, `1.0000000000000001E+300f64`: digits enough to read it back.
    for real in [Real::F32, Real::F64] {
        if let Some(bits) = t.strip_suffix(real.name()).and_then(|t| real.literal(t)) {
            return Const::Float(bits, real);
        }
    }
    // An associated constant is printed by its path, `core::num::<impl u16>::MAX`. The value is
    // recovered from the type rather than guessed. Only the standard integer types are
    // recognized; anything else stays `Other` and becomes unknown downstream.
    let bound = t.rsplit_once("::").and_then(|(_, name)| type_bound(&type_in_impl_path(t)?, name));
    bound.or_else(|| printed_bound(t)).unwrap_or_else(|| Const::Other(t.to_string()))
}

/// The first or the last number of a type, for which rustc prints `i8::MIN` or `u8::MAX`
/// whatever the source has there.
///
/// It prints a constant `MAX` of a module `u8` in the same way, see
/// [`MirProgram::like_a_number`](crate::mir::parse::MirProgram::like_a_number).
pub(super) fn printed_bound(t: &str) -> Option<Const> {
    let (ty, name) = t.split_once("::")?;
    let is_it = |int: &Int| *int != Int::Char && int.name() == ty;
    let int = Int::of(&Ty::parse(ty)).filter(is_it)?;
    let is_printed = name == "MAX" || name == "MIN" && int.is_signed();
    is_printed.then(|| type_bound(&int.ty(), name))?
}

/// `MIN`, `MAX` or `BITS` of an integer type or `char`.
///
/// The value is a property of the *type*, not of its width: `char::MAX` is the last
/// Unicode scalar value, not `2^32 - 1`, and the `MIN` of a signed type is the bit
/// pattern of its most negative value, not zero.
pub(crate) fn type_bound(ty: &Ty, name: &str) -> Option<Const> {
    let w = ty.width().filter(|_| *ty != Ty::Bool)?;
    let ones = mask;
    let value = match name {
        "BITS" if *ty != Ty::Char => return Some(Const::UInt(u128::from(w), Some(Ty::U32))),
        "MAX" if *ty == Ty::Char => u128::from(u32::from(char::MAX)),
        "MIN" if *ty == Ty::Char => 0,
        "REPLACEMENT_CHARACTER" if *ty == Ty::Char => char::REPLACEMENT_CHARACTER.into(),
        "MAX" if ty.is_signed() => ones(w - 1),
        "MAX" => ones(w),
        "MIN" if ty.is_signed() => 1u128 << (w - 1),
        "MIN" => 0,
        _ => return None,
    };
    Some(Const::UInt(value, Some(ty.clone())))
}

/// `'a'`, `'\n'`, `'\u{1f600}'` as the dump prints them.
fn parse_char_literal(t: &str) -> Option<char> {
    let inner = t.strip_prefix('\'')?.strip_suffix('\'')?;
    // The escapes are the string literal's, except that a quote needs none there.
    let text =
        if inner == "\"" { "\"".to_string() } else { parse_str_literal(&format!("\"{inner}\""))? };
    let mut chars = text.chars();
    let c = chars.next()?;
    chars.next().is_none().then_some(c)
}
