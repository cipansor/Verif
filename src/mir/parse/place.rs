//! Places, operands and the enum variants a path names.

use crate::mir::parse::constant::parse_const;
use crate::mir::parse::ir::{Const, EnumLayout, LocalIdx, Operand, Place, Proj, Ty};
use crate::mir::parse::text::{find_top_level_as, matching_paren, strip_annot, strip_generics};
use std::collections::BTreeMap;

/// Parse a local reference like `_3`, returning its index.
pub(super) fn parse_local(s: &str) -> Option<LocalIdx> {
    let t = s.trim();
    let rest = t.strip_prefix('_')?;
    rest.parse::<LocalIdx>().ok()
}

/// The discriminant rustc gives a variant.
///
/// A *declared* layout always answers for a qualified name: `Mode::Idle` is
/// resolved against the layout keyed by `Mode`, so a user enum whose variants are
/// named `Some`/`None` is not mistaken for `Option`. `Option` and `Result` have a
/// fixed, well-known numbering that no source file declares, so an *unqualified*
/// `Some`/`None`/`Ok`/`Err` resolves without a layout. Anything else returns
/// `None` and the place stays unparsed -- which surfaces as an unmodelled read
/// rather than a wrong tag.
pub fn variant_index(name: &str, enums: &BTreeMap<String, EnumLayout>) -> Option<u64> {
    // Generic arguments are part of how a construction is *spelled*
    // (`Option::<u8>::Some`), not part of which variant it is. Dropping them
    // before splitting keeps the qualifier a plain path segment; without it the
    // `::` inside `::<u8>` would make `u8` look like the qualifier and the
    // variant would resolve to nothing.
    let stripped = strip_generics(name);
    let segs: Vec<&str> = stripped.split("::").filter(|s| !s.is_empty()).collect();
    let short = segs.last().copied().unwrap_or(name);
    // A qualified name prints the enum before the variant (`Mode::Idle`); the enum
    // is what the layout is keyed by. A *declared* layout always wins, even when
    // the variant is named `Some` or `None`: a user enum with those names is not
    // `Option`, and resolving it to `Option`'s numbering would take the wrong arm.
    if let Some(qual) = segs.len().checked_sub(2).map(|i| segs[i]) {
        // The qualifier is a *path*, and the layout may be keyed by a longer
        // suffix of it than its last segment: with two `Option` declarations the
        // dump prints `b::Option::Some`, and a lookup of `Option` alone would miss
        // the declared layout and fall through to the standard numbering -- a wrong
        // tag, hence a wrong arm. Longest suffix first, then the bare segment.
        let qualifier = segs[..segs.len() - 1].join("::");
        if let Some(l) = enums.get(&qualifier) {
            return l.index_of(short);
        }
        if let Some(l) = enums.get(qual) {
            return l.index_of(short);
        }
        // A *standard* enum has a fixed, well-known numbering that no source file
        // declares, so a qualified spelling of it (`Option::<u8>::Some`) has to
        // resolve the same as the unqualified one. Only these two are recognised;
        // any other qualifier naming an enum this reader does not know is refused,
        // because searching other layouts by variant name would borrow an
        // unrelated enum's numbering.
        return match qual {
            "Option" => match short {
                "None" => Some(0),
                "Some" => Some(1),
                _ => None,
            },
            "Result" => match short {
                "Ok" => Some(0),
                "Err" => Some(1),
                _ => None,
            },
            _ => None,
        };
    }
    // `Option` and `Result` have a fixed, well-known numbering that no source file
    // declares, so an *unqualified* `Some`/`None`/`Ok`/`Err` resolves without a
    // layout. A declared layout with those variant names has already been given the
    // chance to answer above, so this default cannot shadow it.
    match short {
        "None" | "Ok" => return Some(0),
        "Some" | "Err" => return Some(1),
        // `ControlFlow`'s variants, from the `?` desugaring's `(_2 as Continue)` /
        // `(_2 as Break)` downcasts. rustc numbers `Continue` 0 and `Break` 1. No
        // source file declares `ControlFlow`, and a *declared* enum with those
        // variant names has already been given the chance to answer above, so this
        // default cannot shadow one.
        "Continue" => return Some(0),
        "Break" => return Some(1),
        _ => {}
    }
    // A bare variant name is looked up in every layout. Two layouts claiming the
    // same variant name is a genuine ambiguity, and refusing is the only answer
    // that cannot pick the wrong arm.
    let mut found = None;
    let mut seen: Vec<&EnumLayout> = Vec::new();
    for l in enums.values() {
        if let Some(i) = l.index_of(short) {
            // The bare key back-inserted for a uniquely named module enum is an
            // *alias* of one declaration, not a second one: two layouts with the
            // same variants cannot disagree about a tag, so counting them as an
            // ambiguity would refuse every payload read of such an enum (`as Full`
            // is printed unqualified and matches both keys).
            if seen.iter().any(|s| s.variants == l.variants) {
                continue;
            }
            seen.push(l);
            if found.is_some() {
                return None;
            }
            found = Some(i);
        }
    }
    found
}

/// Parse a place like `_3.1` or `_2` or `_1.0[0]`.
pub(super) fn parse_place(s: &str, enums: &BTreeMap<String, EnumLayout>) -> Option<Place> {
    let stripped = strip_annot(s).trim();
    // A *nested* place carries its type annotations in the middle:
    // `(((*_1).0: Inner).0: u8)`. `strip_annot` only drops a whole-place `: Ty`, so
    // the inner ones would stop the walk at the first `:`. They are dropped here,
    // keeping the `)` that closes the group they annotate -- dropping that paren
    // too would unbalance the string and lose the rest of the walk.
    let cleaned = strip_mid_annotations(stripped);
    let s = cleaned.trim();
    // `(*_1)` — a pointer dereference. Like the downcast below it can appear as a
    // whole place or as a prefix (`(*_1).0`), so the inner place is parsed and the
    // `Deref` step is pushed before the tail projections. The close paren is the
    // *matching* one, not the first: a nested place nests its parens, so the first
    // `)` may close an inner group rather than this one.
    if s.starts_with("(*") {
        let close = matching_paren(s, 0)?;
        let mut place = parse_place(s.get(2..close)?, enums)?;
        place.proj.push(Proj::Deref);
        return push_projs(place, s.get(close + 1..)?, enums);
    }
    // A parenthesised group: either an enum downcast `(base as Variant)` or a plain
    // grouping of a nested place `((*_1).0)`. Both are a sub-place followed by a
    // tail, so both parse the inner text and append the tail projections. The
    // downcast is distinguished by the ` as ` it must contain.
    if s.starts_with('(') {
        let close = matching_paren(s, 0)?;
        let inner = s.get(1..close)?.trim();
        // A downcast is `base as Variant` with the ` as ` at the *top level* of
        // the group. Splitting on the last ` as ` unconditionally mis-parsed a
        // nested place whose group contains a downcast followed by a tail --
        // `((_2 as Some).0).0`, how an `Option<(usize, &u8)>`'s tuple payload is
        // destructured -- into base `(_2` and variant `Some).0`, which then failed
        // to parse and left the whole place unknown. `find_top_level_as` sees only
        // an ` as ` outside any nested `<...>`/`(...)`, so the outer group here is
        // a plain grouping and the inner `(_2 as Some).0` recurses to the downcast.
        let mut place = match find_top_level_as(inner) {
            Some(i) => {
                let mut p = parse_place(inner[..i].trim(), enums)?;
                p.proj.push(Proj::Downcast(variant_index(inner[i + 4..].trim(), enums)?));
                p
            }
            None => parse_place(inner, enums)?,
        };
        let _ = &mut place;
        return push_projs(place, s.get(close + 1..)?, enums);
    }
    // A bare local.
    if let Some(idx) = parse_local(s) {
        return Some(Place::new(idx));
    }
    // Otherwise `_N` followed by projections.
    let bytes = s.as_bytes();
    if bytes.first() != Some(&b'_') {
        return None;
    }
    let mut i = 1;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        i += 1;
    }
    let local = s[1..i].parse::<LocalIdx>().ok()?;
    push_projs(Place::new(local), &s[i..], enums)
}

/// Drop the *inner* `: Ty` annotations a nested place carries.
///
/// rustc annotates each projection step: `(((*_1).0: Inner).0: u8)`. Only the
/// outermost annotation is a whole-place `: Ty` for `strip_annot`; the inner ones
/// sit *inside* the string and would stop the walk at the first `:`. Each is
/// dropped up to the `)` closing the group it annotates -- and that `)` is kept,
/// because it belongs to the grouping, not to the annotation.
fn strip_mid_annotations(s: &str) -> String {
    let chars: Vec<char> = s.chars().collect();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < chars.len() {
        // `::` is a path separator, not an annotation.
        if chars[i] == ':' && chars.get(i + 1) != Some(&':') {
            i += 1;
            let mut depth = 0i32;
            while i < chars.len() {
                match chars[i] {
                    '(' | '[' | '<' => depth += 1,
                    ')' if depth == 0 => break,
                    ')' | ']' | '>' => depth -= 1,
                    _ => {}
                }
                i += 1;
            }
            continue;
        }
        out.push(chars[i]);
        i += 1;
    }
    out
}

/// Append a run of `.N`, `[N]` and `(base as Variant)` projections to a place.
fn push_projs(
    mut place: Place,
    mut rest: &str,
    enums: &BTreeMap<String, EnumLayout>,
) -> Option<Place> {
    while !rest.is_empty() {
        if let Some(r) = rest.strip_prefix('.') {
            let n: String = r.chars().take_while(|c| c.is_ascii_digit()).collect();
            if n.is_empty() {
                return None;
            }
            place.proj.push(Proj::Field(n.parse().ok()?));
            rest = &r[n.len()..];
        } else if let Some(r) = rest.strip_prefix('(') {
            // `(_2 as Some)`, and then `.0` continues the loop. rustc prints the
            // downcast as a parenthesised step in the middle of a place, so it
            // has to be consumed here rather than at the front of the string.
            let close = r.find(')')?;
            let inner = r[..close].trim();
            let (_, variant) = inner.rsplit_once(" as ")?;
            place.proj.push(Proj::Downcast(variant_index(variant.trim(), enums)?));
            rest = r.get(close + 1..)?;
        } else {
            // `?` on `strip_prefix` is the same `None` the old `else { return
            // None }` produced, and it is what lets the index parse fail closed.
            let r = rest.strip_prefix('[')?;
            let close = r.find(']')?;
            let n = r[..close].trim();
            // A literal index (`_2[0]`) is the common case; a *local* index
            // (`(*_1)[_2]`) is what a slice read with a symbolic subscript lowers
            // to. Both are carried, because a contract may write `xs[i]` and the
            // two must name the same element.
            place.proj.push(match n.parse::<u64>() {
                Ok(k) => Proj::Index(k),
                Err(_) => Proj::IndexVar(parse_local(n)?),
            });
            rest = r.get(close + 1..)?;
        }
    }
    Some(place)
}

/// Pull the type out of `core::num::<impl u16>::MAX`, returning `u16`.
pub(super) fn type_in_impl_path(s: &str) -> Option<Ty> {
    let start = s.find("<impl ")? + "<impl ".len();
    let rest = &s[start..];
    let end = rest.find('>')?;
    Some(Ty::parse(rest[..end].trim()))
}

/// Parse an operand: `copy _1`, `move _2.0`, `const 3_u32`, or a bare place.
pub(super) fn parse_operand(s: &str, enums: &BTreeMap<String, EnumLayout>) -> Operand {
    let t = s.trim();
    if let Some(r) = t.strip_prefix("copy ") {
        return Operand::Copy(parse_place(r, enums).unwrap_or(Place::new(u32::MAX)));
    }
    if let Some(r) = t.strip_prefix("move ") {
        return Operand::Move(parse_place(r, enums).unwrap_or(Place::new(u32::MAX)));
    }
    if let Some(r) = t.strip_prefix("const ") {
        return Operand::Const(parse_const(r));
    }
    // A bare place, e.g. inside `switchInt(_1)`.
    match parse_place(t, enums) {
        Some(p) => Operand::Copy(p),
        None => Operand::Const(Const::Other(t.to_string())),
    }
}
