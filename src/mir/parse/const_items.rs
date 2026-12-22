//! Which path a `const` definition is known by.

use crate::mir::parse::ir::Ty;
use crate::mir::parse::program::ConstScope;
use std::collections::{BTreeMap, BTreeSet};

/// The names a dump's `const` definitions are recorded under.
///
/// A use site prints the shortest path that is unique in the crate, but a
/// *definition* can print bare whatever its scope: `const L: u8 = const 3_u8;` is a
/// crate-level item or one declared inside a function. Recording a function's own
/// `L` under the bare name would let every other function's contract name it, and be
/// proved against a value its source cannot see. So a bare definition is recorded:
///
/// * under `f::L` when some use site spells `f::L` and `f` is a function;
/// * under `L` when a use site spells it bare, or the source declares it at the
///   crate root;
/// * not at all otherwise.
pub(super) struct ConstNames<'a> {
    mentions: ConstMentions,
    /// Bare name to the function-qualified path its use sites print. `None` when two
    /// functions claim one name.
    claimed: BTreeMap<String, Option<String>>,
    scope: &'a ConstScope,
}

impl<'a> ConstNames<'a> {
    pub(super) fn read(text: &str, scope: &'a ConstScope) -> Self {
        let mentions = const_mentions(text);
        let mut claimed: BTreeMap<String, Option<String>> = BTreeMap::new();
        for path in mentions.qualified_uses.difference(&mentions.qualified_defs) {
            // `Foo::K` and `m::K` name an associated or a module constant, whose
            // definition prints a path of its own. Only a function owns a local one.
            let Some((owner, tail)) = path.rsplit_once("::") else { continue };
            if mentions.fn_names.contains(owner.rsplit("::").next().unwrap_or(owner)) {
                claimed
                    .entry(tail.to_string())
                    .and_modify(|p| *p = None)
                    .or_insert_with(|| Some(path.clone()));
            }
        }
        ConstNames { mentions, claimed, scope }
    }

    /// The path a definition printed as `name` is recorded under.
    pub(super) fn key(&self, name: &str) -> Option<String> {
        if name.contains("::") {
            return Some(name.to_string());
        }
        if let Some(path) = self.claimed.get(name) {
            return path.clone();
        }
        let used_bare =
            self.mentions.bare_uses.contains(name) && !self.scope.generics.contains(name);
        (used_bare || self.scope.crate_level.contains(name)).then(|| name.to_string())
    }
}

/// The `const` names a dump mentions, split by shape and by role.
///
/// A definition starts its line with the keyword; every other occurrence is a use.
/// Only operand text is scanned: a string literal, or the `alloc` block behind it,
/// can hold the letters `const L` without that being a use.
#[derive(Default)]
struct ConstMentions {
    bare_uses: BTreeSet<String>,
    qualified_defs: BTreeSet<String>,
    qualified_uses: BTreeSet<String>,
    /// The last `::` segment of every function's name.
    fn_names: BTreeSet<String>,
}

fn const_mentions(text: &str) -> ConstMentions {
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

/// Split `const NAME: TYPE = BODY` into its three parts.
///
/// `NAME` is a plain path or a promoted constant's, `f::promoted[0]`; the latter may
/// hold an `<impl at f.rs:1:2: 1:9>` marker, so the type starts at the *last* `: `
/// outside it. An array length's `{constant#0}` is dropped: nothing refers to it by
/// name, and the length is in the array's type already.
pub(super) fn parse_const_header(line: &str) -> Option<(&str, Ty, &str)> {
    let rest = line.trim_end().strip_prefix("const ")?;
    let (head, body) = rest.split_once(" = ")?;
    let (name, ty) = match head.rfind("]: ").filter(|_| head.contains("::promoted[")) {
        Some(i) => (&head[..i + 1], &head[i + 3..]),
        None => head.split_once(": ")?,
    };
    let plain = |c: char| c.is_alphanumeric() || c == '_';
    let named = name.contains("::promoted[")
        || name.split("::").all(|seg| !seg.is_empty() && seg.chars().all(plain));
    named.then(|| (name, Ty::parse(ty), body.trim()))
}
