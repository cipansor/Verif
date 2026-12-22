//! Rewriting projections in a contract to the names they are bound under.

use crate::mir::spec::contract::SpecError;
use crate::mir::spec::field_env::FieldEnv;
use crate::mir::spec::layout::StructDef;
use std::collections::{BTreeMap, BTreeSet};

/// Rewrite `arg.field` to its mangled binding, token-aware.
///
/// Only whole `ident.ident` runs that match a *bound* path are replaced, so an
/// unrelated `x.y` is left for the parser to refuse as an unknown name rather
/// than silently becoming something else.
/// The `ret.N` components the given contract texts name.
/// The up-front parse probe uses this to bind only what a contract can mention.
/// Binding *every* declared component of the return type makes a `(u8, &u8)`
/// return unprobeable: component 1 is a reference with no bit-vector width, so
/// the probe refuses and the function is `Skipped` -- for a component the
/// contract never named. `(u8, &u8)` and `(bool, &T)` returns are ordinary, so
/// that skip silently loses the proof.
///
/// Only `ret.N` is matched, not `result.N`: the rewrite that gives a component
/// its binding emits `ret.N`, so `result.N` was never resolvable and is left to
/// the parser to refuse rather than half-supported here.
pub fn named_ret_components(texts: &[String]) -> BTreeSet<u32> {
    let mut out = BTreeSet::new();
    for text in texts {
        let chars: Vec<char> = text.chars().collect();
        let mut i = 0;
        while i < chars.len() {
            if chars[i].is_alphabetic() || chars[i] == '_' {
                let start = i;
                while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_') {
                    i += 1;
                }
                let ident: String = chars[start..i].iter().collect();
                if ident == "ret" && chars.get(i) == Some(&'.') {
                    let j = i + 1;
                    let digits: String =
                        chars[j..].iter().take_while(|c| c.is_ascii_digit()).collect();
                    if !digits.is_empty() {
                        if let Ok(k) = digits.parse::<u32>() {
                            out.insert(k);
                        }
                    }
                }
                continue;
            }
            i += 1;
        }
    }
    out
}

/// The longest dotted run starting at `start` (`ident` then `.seg` repeated), as
/// `(index past the run, the dotted path)`.
///
/// Used to recognise an array reached through a field path (`x.a` in `x.a[0]`). A run that is
/// not all identifiers ends before the offending character, so a subscript or a call is never
/// swallowed.
pub(super) fn longest_dotted_run(chars: &[char], start: usize) -> Option<(usize, String)> {
    let mut end = start;
    while end < chars.len() && (chars[end].is_alphanumeric() || chars[end] == '_') {
        end += 1;
    }
    if end == start {
        return None;
    }
    let mut last = end;
    while chars.get(end) == Some(&'.') {
        let mut j = end + 1;
        while j < chars.len() && (chars[j].is_alphanumeric() || chars[j] == '_') {
            j += 1;
        }
        if j == end + 1 {
            break;
        }
        end = j;
        last = j;
    }
    Some((last, chars[start..last].iter().collect()))
}

/// The longest dotted run starting at `dot` that has a nested binding, as
/// `(index past the run, mangled name)`.
///
/// `dot` is the index of the first `.` in `ident.field...`. The run is scanned
/// segment by segment, and the longest prefix present in `nested_paths` wins: for
/// `o.i.v` with bindings for both `o.i` and `o.i.v`, the leaf wins, so the parser
/// sees the leaf variable rather than the intermediate one. A segment that is not
/// an identifier (`o.len()`, `o[0]`) ends the run, so a call or subscript is never
/// swallowed by a nested match.
fn longest_nested_match(
    chars: &[char],
    start: usize,
    dot: usize,
    fields: &FieldEnv,
) -> Option<(usize, String)> {
    let mut best: Option<(usize, String)> = None;
    let mut i = dot;
    while chars.get(i) == Some(&'.') {
        let mut j = i + 1;
        while j < chars.len() && (chars[j].is_alphanumeric() || chars[j] == '_') {
            j += 1;
        }
        if j == i + 1 {
            break;
        }
        let candidate: String = chars[start..j].iter().collect();
        if let Some(m) = fields.nested_paths.get(&candidate) {
            best = Some((j, m.clone()));
        }
        i = j;
    }
    best
}

/// The segment name a nested refusal should name: the first dotted segment after
/// the longest prefix that *did* bind.
///
/// For `o.i.nope` where `o.i` binds, the failure is `nope`, so the message says
/// `unknown field \`nope\` of \`o\`` rather than repeating the whole path. When
/// nothing binds (the first segment is the bad one) it names that segment.
fn longest_bound_prefix(chars: &[char], start: usize, dot: usize, fields: &FieldEnv) -> String {
    let mut last_bound_end = dot;
    let mut i = dot;
    while chars.get(i) == Some(&'.') {
        let mut j = i + 1;
        while j < chars.len() && (chars[j].is_alphanumeric() || chars[j] == '_') {
            j += 1;
        }
        if j == i + 1 {
            break;
        }
        let candidate: String = chars[start..j].iter().collect();
        if fields.nested_paths.contains_key(&candidate) {
            last_bound_end = j;
        }
        i = j;
    }
    // The segment right after the last bound prefix.
    let mut k = last_bound_end;
    if chars.get(k) == Some(&'.') {
        k += 1;
    }
    let mut e = k;
    while e < chars.len() && (chars[e].is_alphanumeric() || chars[e] == '_') {
        e += 1;
    }
    chars[k..e].iter().collect()
}

/// The context a nested-field walk carries: the argument being walked and the
/// struct layouts, plus the type names on the current branch (the recursion guard).
pub(super) struct NestedWalk<'a> {
    pub(super) local: u32,
    pub(super) arg: &'a str,
    pub(super) structs: &'a BTreeMap<String, StructDef>,
    pub(super) on_path: Vec<String>,
}

pub(super) fn rewrite_fields(text: &str, fields: &FieldEnv) -> Result<String, SpecError> {
    // A payload path is a rewrite target too, so an enum-only contract must not
    // take the early return: `m.Data` would be left spelled as a field access the
    // parser cannot reduce.
    if fields.paths.is_empty()
        && fields.known_args.is_empty()
        && fields.payload_paths.is_empty()
        && fields.nested_paths.is_empty()
    {
        return Ok(text.to_string());
    }
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_alphabetic() || c == '_' {
            let start = i;
            while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            let ident: String = chars[start..i].iter().collect();
            // A field access: `ident.ident`, where the tail is alphanumeric.
            if chars.get(i) == Some(&'.') {
                let dot = i;
                let mut j = i + 1;
                while j < chars.len() && (chars[j].is_alphanumeric() || chars[j] == '_') {
                    j += 1;
                }
                let field: String = chars[dot + 1..j].iter().collect();
                // An enum payload: `m.Data`. It is rewritten to the mangled
                // payload name the executor seeds, so the contract's `m.Data` and
                // the body's `((_1 as Data).0)` are one variable.
                if let Some(mangled) = fields.payload_paths.get(&format!("{ident}.{field}")) {
                    out.push_str(mangled);
                    i = j;
                    continue;
                }
                // A variant of an enum argument that has *no* payload (a unit
                // variant, or a struct variant whose fields are not modelled).
                // There is nothing to bind, so this is refused with a message
                // that names the variant rather than left for the parser to
                // report as a missing comparison operator. Refusing is the
                // honest answer: binding a fabricated value would let a false
                // contract about a payload that does not exist be proved.
                if fields.enum_args.contains(&ident)
                    && fields.variant_consts.contains_key(&format!("{ident}::{field}"))
                {
                    return Err(SpecError {
                        text: text.to_string(),
                        reason: format!(
                            "`{field}` is a variant of `{ident}` with no payload to read; \
                             compare the tag instead (`{ident} == ...`)"
                        ),
                    });
                }
                // `xs.len()` — the slice length. The parens are required, so a
                // bare `xs.len` (a field named `len`) is not silently accepted.
                let is_call = chars.get(j) == Some(&'(');
                if field == "len" && is_call {
                    let close = j + 1;
                    if chars.get(close) == Some(&')') {
                        if let Some(mangled) = fields.paths.get(&format!("{ident}.len()")) {
                            out.push_str(mangled);
                            i = close + 1;
                            continue;
                        }
                        if fields.known_args.contains(&ident) {
                            return Err(SpecError {
                                text: text.to_string(),
                                reason: format!(
                                    "`{ident}` is not a slice or array, so `len()` has no meaning here"
                                ),
                            });
                        }
                    }
                }
                // `s.slice.len()` -- the length of a slice- or `str`-typed *field*.
                // The key is the whole path, so it is tried before the field itself:
                // a slice field has no *value* binding (`s.slice` is a reference the
                // model does not hold), only a length, so looking up `s.slice` first
                // refused every contract that named the length the executor had
                // already seeded. The `.len()` must be spelled exactly, so a field
                // named `len` is not mistaken for it.
                if !field.is_empty()
                    && chars
                        .get(j..)
                        .is_some_and(|r| r.starts_with(&['.', 'l', 'e', 'n', '(', ')']))
                {
                    if let Some(mangled) = fields.paths.get(&format!("{ident}.{field}.len()")) {
                        out.push_str(mangled);
                        i = j + ".len()".len();
                        continue;
                    }
                }
                let key = format!("{ident}.{field}");
                if !is_call && !field.is_empty() {
                    if let Some(mangled) = fields.paths.get(&key) {
                        out.push_str(mangled);
                        i = j;
                        continue;
                    }
                    // An element of an array reached through a field path: `x.a[0]`, or a
                    // deeper `o.i.a[0]`. The dotted run is the array's path and its element
                    // binding is in `paths`. Tried before the nested match so the subscript
                    // is not mistaken for the field `x.a` followed by a bracket. The run is
                    // taken from the start of the identifier, not from the first field, so a
                    // nested path is not cut short at `o.i`.
                    if let Some((end, path)) = longest_dotted_run(&chars, start) {
                        if chars.get(end) == Some(&'[') {
                            let mut k = end + 1;
                            let digits: String =
                                chars[k..].iter().take_while(|c| c.is_ascii_digit()).collect();
                            k += digits.len();
                            if !digits.is_empty() && chars.get(k) == Some(&']') {
                                if let Some(mangled) =
                                    fields.paths.get(&format!("{path}[{digits}]"))
                                {
                                    out.push_str(mangled);
                                    i = k + 1;
                                    continue;
                                }
                            }
                        }
                    }
                    // A *nested* path: `o.i.v`. The longest dotted run that has a
                    // binding wins, so `o.i.v` is preferred to a bare `o.i` when
                    // both exist, and the match ends after the segment it consumed.
                    // The run has to start at the first `.` and be all fields, which
                    // is what keeps `xs.len()` and `a[i]` out of it.
                    if let Some((end, mangled)) = longest_nested_match(&chars, start, dot, fields) {
                        out.push_str(&mangled);
                        i = end;
                        continue;
                    }
                    // A field of a known aggregate that has no binding: the struct
                    // has no such field, or its layout was not readable. Refuse
                    // with a message that names the field, rather than letting the
                    // `.` reach the parser and produce "expected a comparison
                    // operator" — the same refusal, a diagnosable one.
                    if fields.aggregate_args.contains(&ident) {
                        // The *segment* that failed is the one after the longest
                        // prefix that did bind, so the message names `v` in
                        // `o.i.v` rather than the whole path.
                        let bad = longest_bound_prefix(&chars, start, dot, fields);
                        return Err(SpecError {
                            text: text.to_string(),
                            reason: format!("unknown field `{bad}` of `{ident}`"),
                        });
                    }
                    if fields.known_args.contains(&ident) {
                        return Err(SpecError {
                            text: text.to_string(),
                            reason: format!("unknown field `{field}` of `{ident}`"),
                        });
                    }
                }
            }
            // `xs[k]` — a slice element. Only a literal index is rewritten; a
            // symbolic subscript has no binding to rewrite to and is left for the
            // parser to refuse, which is the same answer for a slice as for an
            // array.
            if chars.get(i) == Some(&'[') {
                let mut j = i + 1;
                let digits: String = chars[j..].iter().take_while(|c| c.is_ascii_digit()).collect();
                j += digits.len();
                if !digits.is_empty() && chars.get(j) == Some(&']') {
                    if let Some(mangled) = fields.paths.get(&format!("{ident}[{digits}]")) {
                        out.push_str(mangled);
                        i = j + 1;
                        continue;
                    }
                }
                // `a[i]` on an array: replace the whole subscript with the ite
                // chain bound for `a`. The chain is an exact function of `i`, so
                // this is a definitional rewrite, not an approximation. The index
                // itself is left in place: the range guard (`i < N`) is conjoined
                // by the caller, which is what makes the chain's fall-through
                // unreachable.
                if let Some(close) = chars[j..].iter().position(|c| *c == ']').map(|p| p + j) {
                    let inner: String = chars[i + 1..close].iter().collect();
                    // The chain bound for `ident` is only `ident[inner]` when
                    // `inner` is the very index that chain was built from. A
                    // different index (`a[j]` where the chain is `a[i]`) has no
                    // chain, so it is left for the parser to refuse rather than
                    // rewritten to the wrong subscript.
                    let is_bound_index = fields
                        .sym_index_names
                        .get(&ident)
                        .map(|names| names.contains(&inner))
                        .unwrap_or(false);
                    if is_bound_index {
                        if let Some(mangled) = fields.paths.get(&format!("{ident}__chain")) {
                            out.push_str(mangled);
                            i = close + 1;
                            continue;
                        }
                    }
                }
            }
            out.push_str(&ident);
            continue;
        }
        out.push(c);
        i += 1;
    }
    Ok(out)
}
