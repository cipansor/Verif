//! `use` items: which path an imported name denotes.

use crate::mir::spec::attrs::{is_cfg_use, strip_visibility};
use crate::mir::spec::scopes::LineScope;
use std::collections::BTreeMap;

/// The `use` imports visible on each line, keyed by the enclosing module path.
///
/// A trait's *written* name need not name a trait the crate declares: `use
/// std::convert::From;` makes a bare `From` inside that module the standard
/// trait, and rustc prints the call with the library path it resolved. Without
/// this map the scanner would qualify the impl with its own module
/// (`m::From`) and no call would match it -- a lost proof. See [`extract`].
///
/// Imports are kept *per module path*, not in one running map. A Rust import is
/// visible across its whole scope, so the map for `m` must hold what `m` imports
/// even at a line that comes after a nested `mod nested {}`: a single map that is
/// reset on every scope change (the old behaviour) loses `m`'s `use` for the rest
/// of `m`, and the later `impl From<…>` in `m` is then qualified `m::From` and no
/// call matches it -- a lost proof. Item imports are also order-independent
/// (`use` after the impl still binds), so each module's map is assembled from
/// every `use` at its own nesting depth before any line reads it. See
/// [`Specs::impl_traits`].
///
/// A `#[cfg]`-conditional import is the one that is *not* order-independent: it
/// binds only when its condition holds, and rustc then binds nothing at all. The
/// source cannot evaluate an arbitrary condition, so a conditional binding is
/// held below an unconditional one and never displaces it: a live
/// `use std::convert::From as Conv;` followed by a disabled
/// `#[cfg(any())] use crate::Other as Conv;` must keep `Conv` bound to the
/// standard trait, or the impl written with `Conv` is recorded with the wrong
/// trait and its call is lost. See [`is_cfg_use`].
pub(super) fn module_imports(
    scopes: &[LineScope],
    lines: &[&str],
) -> Vec<BTreeMap<String, String>> {
    // One map per module path, assembled from every `use` at that path, then handed
    // to each line of that module. Each entry carries whether the binding came from
    // an unconditional `use`, which is what decides precedence.
    let mut per_module: BTreeMap<Vec<String>, BTreeMap<String, (String, bool)>> = BTreeMap::new();
    let mut i = 0;
    while i < lines.len() {
        if !is_use_start(lines[i]) {
            i += 1;
            continue;
        }
        let conditional = is_cfg_use(lines, i);
        // A `use` item ends at its `;`, which may be on a later line
        // (`use a::b::{\n    C,\n};`). Reading one line at a time loses such an
        // import, and a lost import is a wrongly qualified impl -- a lost proof.
        // Join the item's lines, then read the whole thing. See [`parse_use`].
        let mut item = String::new();
        let mut j = i;
        loop {
            item.push_str(lines[j]);
            item.push(' ');
            if lines[j].contains(';') || j + 1 >= lines.len() {
                break;
            }
            j += 1;
        }
        let map = per_module.entry(scopes[i].path.clone()).or_default();
        for (short, full) in parse_use(&item) {
            // An unconditional binding is definitely live, so a conditional one must
            // not overwrite it (the conditional may be `#[cfg]`-disabled, in which
            // case rustc binds nothing and the earlier binding is the live one).
            let live_unconditional =
                map.get(&short).is_some_and(|(_, unconditional)| *unconditional);
            if conditional && live_unconditional {
                continue;
            }
            map.insert(short, (full, !conditional));
        }
        i = j + 1;
    }
    lines
        .iter()
        .enumerate()
        .map(|(idx, _)| {
            per_module
                .get(&scopes[idx].path)
                .map(|m| m.iter().map(|(k, (v, _))| (k.clone(), v.clone())).collect())
                .unwrap_or_default()
        })
        .collect()
}

/// Whether a line opens a `use` item (after any visibility).
pub(super) fn is_use_start(line: &str) -> bool {
    strip_visibility(line).starts_with("use ") || strip_visibility(line).trim_end() == "use"
}

/// The `(short name, full path)` pairs a `use` item introduces.
///
/// Handles `use a::b::C;`, `use a::b::C as D;`, `use a::b::{C, D};` and the
/// `crate::`/`self::`/`super::` roots. A glob or a re-export with no name to bind
/// is skipped: the map is a hint for qualification, and a wrong entry would be
/// worse than a missing one.
fn parse_use(raw: &str) -> Vec<(String, String)> {
    let after_vis = strip_visibility(raw);
    let rest = match after_vis.strip_prefix("use ") {
        Some(r) => r,
        None => return Vec::new(),
    };
    // A folded multi-line item or a trailing line comment can follow the path, so
    // cut at the item's `;` (or a `//`) before reading it.
    let rest = match rest.find(';') {
        Some(i) => &rest[..i],
        None => rest,
    };
    let rest = match rest.find("//") {
        Some(i) => &rest[..i],
        None => rest,
    };
    let rest = rest.trim();
    // A grouped import: `a::b::{C, D as E}`.
    if let Some((prefix, group)) = rest.split_once("::{") {
        let group = group.strip_suffix('}').unwrap_or(group);
        let mut out = Vec::new();
        for item in group.split(',') {
            let item = item.trim();
            if item.is_empty() || item.contains('*') {
                continue;
            }
            let (path, alias) = match item.split_once(" as ") {
                Some((p, a)) => (p.trim(), a.trim()),
                None => (item, ""),
            };
            let full = format!("{}::{}", prefix, path);
            let short = if alias.is_empty() {
                path.rsplit("::").next().unwrap_or(path).to_string()
            } else {
                alias.to_string()
            };
            out.push((short, full));
        }
        return out;
    }
    if rest.contains('*') {
        return Vec::new();
    }
    let (path, alias) = match rest.split_once(" as ") {
        Some((p, a)) => (p.trim(), a.trim()),
        None => (rest, ""),
    };
    let short = if alias.is_empty() {
        path.rsplit("::").next().unwrap_or(path).to_string()
    } else {
        alias.to_string()
    };
    if short.is_empty() { Vec::new() } else { vec![(short, path.to_string())] }
}
