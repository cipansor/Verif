//! Which `const` items a program defines, and which of them a bare name may denote.

use crate::mir::parse::ir::Ty;
use std::collections::BTreeMap;

/// The `const` names a dump mentions, split by shape and by role.
///
/// rustc prints a crate-level `const`'s use site by its bare name (`const
/// LIMIT`) and a function-local item's by a qualified path (`const f::L`), but it
/// prints both *definitions* the same way (`const LIMIT: u8 = const 10_u8;`), so
/// the definition alone cannot say whether the item is in scope in any given
/// function. The use sites can: a name never written bare anywhere is never in
/// scope bare anywhere, so a bare definition for it is a function-local item (or
/// an unused one) and must not become a program-wide key. Without this a
/// function-local `const L` handed every *other* function a bare `L` to name, and
/// a contract `requires: L == 3` was proved against a name the function could not
/// have written -- the name resolved to another function's local.
///
/// A definition starts the line with the keyword (`const NAME: TYPE`); every other
/// occurrence (`const NAME;`, `const NAME,`, `const NAME)`) is a use. The
/// qualified sets answer a second question the source cannot: a function-local item
/// whose crate-level twin the compiler removed (a `#[cfg]`-disabled `const`) prints
/// its *definition* bare but keeps its *use* qualified (`const owner::K`), so a
/// qualified use with no qualified definition of the same path is that local. A
/// bare definition under such a name must not become a program-wide key, or an
/// unrelated contract could name it and be proved against another function's local
/// -- a false proof.
///
/// Only the *operand* text is scanned. A string literal or a constant-data block
/// can contain the letters `const L` without that being a use -- a
/// `debug s => const "const L";` binding or the `alloc` block that backs the
/// string `"const L"` would otherwise make `L` look bare-used, which hands a
/// function-local `L` a program-wide key and turns a contract that names it into
/// a false proof.
#[derive(Default)]
pub(super) struct ConstMentions {
    /// Names used bare (`const L`), the tell of a crate-level item's definition.
    pub(super) bare_uses: std::collections::BTreeSet<String>,
    /// Qualified paths a `const` is *defined* under (`const owner::K: …`).
    qualified_defs: std::collections::BTreeSet<String>,
    /// Qualified paths a `const` is *used* under (`const owner::K;`).
    qualified_uses: std::collections::BTreeSet<String>,
    /// The last `::` segment of every function's name (`owner`, `inner`,
    /// `local_in_method`, `{closure#0}`). A qualified `const` use whose path
    /// prefix is one of these names a function-local item; any other prefix
    /// names a module or an associated item. See [`claimed_bare_const_uses`].
    fn_names: std::collections::BTreeSet<String>,
}

/// The bare names a qualified `const` use claims for a function-local item.
///
/// A function-local `const`'s definition can print *bare* (`const K: u8 = const
/// 3_u8;`) while its use stays qualified (`const owner::K`), which is how a
/// local whose crate-level twin the compiler removed (a `#[cfg]`-disabled item)
/// would take the crate key. But a *qualified* use is not proof of a local: an
/// associated constant uses `Foo::K` while defining `<impl at …>::K`, and a
/// module constant uses `a::K`. Only a use whose path *prefix* is a function --
/// `owner::K`, `Foo::local_in_method::L`, `outer::inner::M` -- names a
/// function-local item. So a qualified use with no qualified definition of the
/// same path claims its bare tail only when that prefix is a function name.
pub(super) fn claimed_bare_const_uses(
    mentions: &ConstMentions,
) -> std::collections::BTreeSet<String> {
    claimed_bare_paths(mentions).into_keys().collect()
}

/// The same as [`claimed_bare_const_uses`], but keeping the full qualified path
/// each bare tail was claimed by.
///
/// A bare definition claimed this way is a function-local item whose definition
/// rustc printed *bare* only because no other local shares its name. Its use site
/// prints the qualified path (`const owner::K`), so the definition is recorded
/// under that path rather than dropped: a contract on the owning function then
/// reads the value, and no *other* function can name it (the bare key is still
/// withheld). Dropping it instead is what left such a contract undecided.
///
/// Two different owners cannot share a tail here: the claim requires a qualified
/// use with no qualified definition, and a local's use is always qualified while
/// a crate-level item's is bare, so the tail names one local.
pub(super) fn claimed_bare_paths(
    mentions: &ConstMentions,
) -> std::collections::BTreeMap<String, String> {
    let mut out = std::collections::BTreeMap::new();
    for path in mentions.qualified_uses.difference(&mentions.qualified_defs) {
        let prefix = path.rsplit_once("::").map_or("", |(p, _)| p);
        let owner = prefix.rsplit("::").next().unwrap_or("");
        if !mentions.fn_names.contains(owner) {
            continue;
        }
        if let Some(tail) = path.rsplit("::").next() {
            out.insert(tail.to_string(), path.clone());
        }
    }
    out
}

pub(super) fn const_mentions(text: &str) -> ConstMentions {
    const KW: &str = "const ";
    let mut out = ConstMentions::default();
    // An `allocN (…) {` block holds the bytes of a string literal (and other
    // constant data), printed with a gutter and a right-hand column that spells
    // the bytes out as text. Nothing in it is a use site, and it can contain the
    // word `const`, so it is skipped whole.
    let mut in_alloc = false;
    for line in text.lines() {
        if line.trim_start().starts_with("//") {
            continue;
        }
        if in_alloc {
            if line.trim() == "}" {
                in_alloc = false;
            }
            continue;
        }
        if line.trim_start().starts_with("alloc")
            && line.trim_start()["alloc".len()..].starts_with(|c: char| c.is_ascii_digit())
            && line.contains('(')
            && line.trim_end().ends_with('{')
        {
            in_alloc = true;
            continue;
        }
        // A definition starts the line with the keyword (`const K: u8 = …`); a
        // use sits in an operand (`_0 = const K;`). Only the role of a qualified
        // mention depends on this; the bare-use set reads uses only.
        let is_def = line.trim_start().starts_with(KW);
        // Every function prints its header at the left margin: `fn owner(…)`,
        // `fn <impl at …>::method(…)`, `fn outer::inner(…)`,
        // `fn local_in_closure::{closure#0}(…)`. The last `::` segment is the
        // item's own name, which is the prefix a function-local `const` use
        // carries. The header of a non-function item never begins `fn `, and an
        // operand never sits at the left margin, so this reads only headers.
        if let Some(rest) = line.strip_prefix("fn ") {
            if let Some(head) = rest.split_once('(').map(|(h, _)| h) {
                let name = head.rsplit("::").next().unwrap_or("").trim();
                if !name.is_empty() {
                    out.fn_names.insert(name.to_string());
                }
            }
        }
        // Drop string literals before scanning, so a `const` inside one is not
        // read as a use. A `"` toggles in/out of a literal; a `\` escapes the next
        // character, so `\"` does not close it.
        let mut operand = String::with_capacity(line.len());
        let mut in_str = false;
        let mut escaped = false;
        for c in line.chars() {
            if in_str {
                if escaped {
                    escaped = false;
                } else if c == '\\' {
                    escaped = true;
                } else if c == '"' {
                    in_str = false;
                }
                continue;
            }
            if c == '"' {
                in_str = true;
                continue;
            }
            operand.push(c);
        }
        let mut rest = operand.as_str();
        while let Some(i) = rest.find(KW) {
            let after = &rest[i + KW.len()..];
            // The name is a `::`-separated path; the raw run stops at the first
            // character that cannot be part of one. A trailing `:` is the
            // name/type separator of a definition, not part of the name.
            let raw: String = after
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == ':')
                .collect();
            let name = raw.trim_end_matches(':');
            let plain = name.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_');
            if plain {
                if name.contains("::") {
                    if is_def {
                        out.qualified_defs.insert(name.to_string());
                    } else {
                        out.qualified_uses.insert(name.to_string());
                    }
                } else if raw == name {
                    // No `:` after the name: a use, not a definition.
                    out.bare_uses.insert(name.to_string());
                }
            }
            rest = after;
        }
    }
    out
}

/// Read the value of a `const` whose body rustc printed as a CTFE brace-block.
///
/// On rustc 1.85 (the MSRV floor) a constant that folds to a literal is printed
/// with its const-evaluated body rather than the inline literal the current
/// stable prints:
///
/// ```text
/// const K: u8 = {
///     let mut _0: u8;
///
///     bb0: {
///         _0 = const 7_u8;
///         return;
///     }
/// }
/// ```
///
/// `lines` is the block's body (everything after the `const … = {` line). The
/// value is the assignment to the return place `_0`, and it is returned only when
/// that assignment is itself a `const` literal -- a block that computes its value
/// (an `AddWithOverflow`, say) has no single literal to fold, and the caller
/// drops the item exactly as before.
///
/// **The block must be a single straight-line basic block.** A `const` whose value
/// is chosen by a branch is printed with one `_0` assignment per arm, and the first
/// one in textual order is *not* the value the constant has:
///
/// ```text
/// const K: u8 = if false { 7 } else { 8 };   // K is 8
/// // bb1: { _0 = const 7_u8; goto -> bb3; }
/// // bb2: { _0 = const 8_u8; goto -> bb3; }
/// ```
///
/// Reading the first arm would store `K = 7` and certify `ensures: ret == 7` for a
/// function that returns `8` -- a false proof. So folding is refused unless the
/// body has exactly one `_0` assignment, that assignment is a literal, the body
/// contains no branch (`switchInt`, `goto`, call-with-target, `unwind`, …), and the
/// literal is followed by `return`. Anything else is left unmodelled, which makes a
/// contract that names the constant *unreadable* -- a skip, never a false proof.
pub(super) fn block_const_value<'a>(lines: &[&'a str]) -> Option<&'a str> {
    let mut body: Vec<&str> = Vec::new();
    for line in lines {
        if line.starts_with('}') {
            break;
        }
        body.push(line);
    }
    // Exactly one assignment to the return place, and it must be a literal: a
    // second assignment is a second arm, and the first is not the value.
    let mut assignments = body.iter().enumerate().filter(|(_, l)| l.trim().starts_with("_0 ="));
    let (assign_at, assign) = assignments.next()?;
    if assignments.next().is_some() {
        return None;
    }
    let literal = assign.trim().strip_prefix("_0 = const ")?;
    // No branch anywhere in the body, or an arm other than this one could return.
    for l in &body {
        let t = l.trim();
        if t.contains("switchInt(")
            || t.contains("goto ->")
            || t.contains("-> [")
            || t.contains("unwind")
            || t.contains("resume")
            || t.contains("abort")
        {
            return None;
        }
    }
    // The literal's block must return, so the value is the one that leaves. The
    // only lines allowed between are storage bookkeeping.
    let ret = body[assign_at + 1..].iter().find(|l| {
        let t = l.trim();
        !t.is_empty() && !t.starts_with("StorageLive(") && !t.starts_with("StorageDead(")
    })?;
    if ret.trim() != "return;" {
        return None;
    }
    Some(literal.trim_end_matches(';'))
}

/// Split a `const` item's definition line into its name, optional declared type,
/// and body text.
///
/// The line is `const NAME: TYPE = BODY;` or `const NAME = BODY;`. The
/// name/type split is at the `": "` separator, not any colon -- a qualified name
/// (`ARR::{constant#0}`) contains `::` -- and the name/body split is at the first
/// `" = "`. The associated-constant form is dropped: its `{constant#0}` name is
/// not an identifier path, nothing refers to it by that name, and the array
/// length it carries is already in the array's type. `None` is returned for a
/// non-item line or a name that is not a plain `::`-path of identifiers.
pub(super) fn parse_const_item(line: &str) -> Option<(String, Option<Ty>, &str)> {
    let rest = line.trim_end().strip_prefix("const ")?;
    if rest.starts_with('{') {
        return None;
    }
    let (name, body) = rest.split_once(" = ")?;
    let (name, ty_text) = match name.split_once(": ") {
        Some((n, t)) => (n, Some(t)),
        None => (name, None),
    };
    let name = name.trim();
    let plain = !name.is_empty()
        && !name.contains('{')
        && name.split("::").all(|seg| {
            !seg.is_empty() && seg.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        });
    if !plain {
        return None;
    }
    let ret_ty = ty_text.map(|t| Ty::parse(t.trim()));
    Some((name.to_string(), ret_ty, body.trim().trim_end_matches(';')))
}

/// The `prog.consts` key a `const` definition is recorded under, or `None` when
/// its names are not in scope for any contract.
///
/// A bare key is recorded when the name is used bare somewhere (a crate-level
/// item), or when the source says the item is module-scoped (a crate-level
/// constant that only a contract names has no use site to go by). A
/// function-local item's definition prints the same way but its uses are
/// qualified (`const f::L`), so a bare key for it would let an unrelated
/// function's contract resolve a name its own source could not. Such a bare
/// definition is instead recorded under the qualified path the use site spells,
/// so the owning function's contract reads the value while no other function can
/// name the bare key. A qualified definition keeps its qualified key, which is
/// what a contract that spells the path resolves.
pub(super) fn const_key(
    name: &str,
    claimed_bare: &std::collections::BTreeSet<String>,
    claimed_paths: &BTreeMap<String, String>,
    bare_uses: &std::collections::BTreeSet<String>,
    crate_consts: &std::collections::BTreeSet<String>,
) -> Option<String> {
    if name.contains("::") {
        return Some(name.to_string());
    }
    if claimed_bare.contains(name) {
        return claimed_paths.get(name).cloned();
    }
    if bare_uses.contains(name) || crate_consts.contains(name) {
        return Some(name.to_string());
    }
    None
}
