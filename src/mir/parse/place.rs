//! Places and operands.

use crate::mir::parse::constant::parse_const;
use crate::mir::parse::ir::{Const, LocalIdx, Operand, Place, Proj};
use crate::mir::parse::text::{
    find_top_level_as, find_top_level_colon, matching_paren, split_top_level,
};
use crate::mir::parse::ty::Ty;

/// Parse a local reference like `_3`, returning its index.
pub(super) fn parse_local(s: &str) -> Option<LocalIdx> {
    let t = s.trim();
    let rest = t.strip_prefix('_')?;
    rest.parse::<LocalIdx>().ok()
}

/// Parse a place: a local or a parenthesised group, then its projections.
///
/// The grammar is rustc's own (`pre_fmt_projection`/`post_fmt_projection`): a
/// dereference, a downcast and a field each wrap what they project in parentheses,
/// `(*P)`, `(P as Variant)`, `(P.0: Ty)`, and an index follows in brackets. Reading
/// it recursively is what makes the nesting irrelevant; anything else is `None`,
/// which the caller turns into an unmodelled statement.
pub(super) fn parse_place(s: &str) -> Option<Place> {
    let s = s.trim();
    let (mut place, mut rest) = if s.starts_with('(') {
        let close = matching_paren(s, 0)?;
        (parse_group(&s[1..close])?, &s[close + 1..])
    } else {
        let digits = s.strip_prefix('_')?;
        let end = digits.find(|c: char| !c.is_ascii_digit()).unwrap_or(digits.len());
        (Place::new(digits[..end].parse().ok()?), &digits[end..])
    };
    while !rest.is_empty() {
        if let Some(r) = rest.strip_prefix('.') {
            let end = r.find(|c: char| !c.is_ascii_digit()).unwrap_or(r.len());
            place.proj.push(Proj::Field(r[..end].parse().ok()?));
            rest = &r[end..];
        } else {
            let r = rest.strip_prefix('[')?;
            let close = r.find(']')?;
            place.proj.push(parse_subscript(r[..close].trim())?);
            rest = &r[close + 1..];
        }
    }
    Some(place)
}

/// Every field a line goes through, with the type printed beside it.
pub(super) fn field_types(line: &str) -> Vec<(Place, Ty)> {
    let one = |(open, _): (usize, &str)| {
        let inner = &line[open + 1..matching_paren(line, open)?];
        let colon = find_top_level_colon(inner)?;
        let place = parse_place(&inner[..colon])?;
        let field = matches!(place.proj.last(), Some(Proj::Field(_)));
        field.then(|| (place, Ty::parse(inner[colon + 1..].trim())))
    };
    line.match_indices('(').filter_map(one).collect()
}

/// The inside of a parenthesised group: `*P`, `P as Variant`, `P.0: Ty`, or `P`.
fn parse_group(inner: &str) -> Option<Place> {
    let inner = inner.trim();
    if let Some(p) = inner.strip_prefix('*') {
        let mut place = parse_place(p)?;
        place.proj.push(Proj::Deref);
        return Some(place);
    }
    if let Some(i) = find_top_level_as(inner) {
        let mut place = parse_place(&inner[..i])?;
        // A generic enum's variant prints with nothing but its name; a turbofish
        // here would be a spelling this reader does not know.
        let variant = inner[i + 4..].trim();
        if variant.is_empty() || !variant.chars().all(|c| c.is_alphanumeric() || c == '_') {
            return None;
        }
        place.proj.push(Proj::Downcast(variant.to_string()));
        return Some(place);
    }
    match find_top_level_colon(inner) {
        Some(i) => parse_place(&inner[..i]),
        None => parse_place(inner),
    }
}

/// What stands between the brackets of a subscript.
fn parse_subscript(s: &str) -> Option<Proj> {
    if let Some(local) = parse_local(s) {
        return Some(Proj::Index(local));
    }
    let count = |t: &str| -> Option<(u64, bool)> {
        match t.trim().strip_prefix('-') {
            Some(n) => Some((n.parse().ok()?, true)),
            None => Some((t.trim().parse().ok()?, false)),
        }
    };
    if let Some((offset, _min_len)) = s.split_once(" of ") {
        let (offset, from_end) = count(offset)?;
        return Some(Proj::ConstIndex { offset, from_end });
    }
    if let Some((from, to)) = s.split_once("..") {
        return Some(Proj::Subslice {
            from: from.trim().parse().ok()?,
            to: to.trim().parse().ok()?,
            from_end: false,
        });
    }
    let (from, to) = s.split_once(':')?;
    let from = if from.trim().is_empty() { 0 } else { from.trim().parse().ok()? };
    let to = match to.trim() {
        "" => 0,
        t => match count(t)? {
            (n, true) => n,
            (_, false) => return None,
        },
    };
    Some(Proj::Subslice { from, to, from_end: true })
}

/// Pull the type out of `core::num::<impl u16>::MAX`, returning `u16`.
pub(super) fn type_in_impl_path(s: &str) -> Option<Ty> {
    let start = s.find("<impl ")? + "<impl ".len();
    let rest = &s[start..];
    let end = rest.find('>')?;
    Some(Ty::parse(rest[..end].trim()))
}

/// Parse an operand: `copy _1`, `move (_2.0: u8)`, `const 3_u32`, or a bare place.
///
/// `None` when the place it names cannot be read, so the statement that holds it is
/// unmodelled rather than reading some other local.
pub(super) fn parse_operand(s: &str) -> Option<Operand> {
    let t = s.trim();
    if let Some(r) = t.strip_prefix("copy ") {
        return parse_place(r).map(Operand::Copy);
    }
    if let Some(r) = t.strip_prefix("move ") {
        return parse_place(r).map(Operand::Move);
    }
    if let Some(r) = t.strip_prefix("const ") {
        return Some(Operand::Const(parse_const(r)));
    }
    // A function item passed by value prints with no keyword at all: `f::<u8>`.
    match parse_place(t) {
        Some(p) => Some(Operand::Copy(p)),
        None if t.starts_with('_') || t.starts_with('(') => None,
        None => Some(Operand::Const(Const::Other(t.to_string()))),
    }
}

/// Parse a comma-separated operand list, or `None` if any of them cannot be read.
pub(super) fn parse_operands(s: &str) -> Option<Vec<Operand>> {
    split_top_level(s, ',').iter().map(|a| parse_operand(a)).collect()
}
