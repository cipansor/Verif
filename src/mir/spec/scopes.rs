//! Lexical scopes: the module, trait, function or impl each line sits in.

use crate::mir::parse::split_top_level;
use crate::mir::spec::lexer::comment_mask;
use crate::mir::spec::signature::fn_name;
use std::collections::{BTreeMap, BTreeSet};

/// The `(line, column)` an `<impl at FILE:L:C: L:C>` name carries, if it is one.
///
/// rustc prints a method's definition as `<impl at FILE:L:C: L:C>::m`. The name
/// holds *two* locations: the first is the `impl` keyword itself, the second is
/// the end of the `impl` header (`impl A` spans columns 1..7, so `impl A {` prints
/// `4:1: 4:7`). The owner type is the thing at the keyword, so the first pair is
/// the one that matters -- and it is what `line_scopes` records.
///
/// The file part is split off at the `: ` that separates the two locations, so a
/// path containing a colon (a Windows drive) does not confuse the parse.
pub(crate) fn impl_location(name: &str) -> Option<(usize, usize)> {
    // A method may be module-qualified (`inner::<impl at …>::d`), so the marker
    // is searched for rather than required at the front.
    let start = name.find("<impl at ")? + "<impl at ".len();
    let inner = name[start..].split('>').next()?;
    // `FILE:L:C: L:C` -- the head is the keyword's own `L:C`.
    let (head, _end) = inner.rsplit_once(": ")?;
    let mut parts = head.rsplit(':');
    let col = parts.next()?;
    let line = parts.next()?;
    Some((line.trim().parse().ok()?, col.trim().parse().ok()?))
}

/// The *file* in a method's definition name `<impl at FILE:L:C: L:C>::m`, if any.
///
/// `impl_location` keeps only the `(line, column)`; the file is the thing that tells
/// two `impl`s at the same line and column in different module files apart. `head` is
/// `FILE:L:C`, so stripping the two right-most `:` fields leaves the file (a Windows
/// drive's `C:` is the third field from the right and survives).
pub(crate) fn impl_file(name: &str) -> Option<&str> {
    let start = name.find("<impl at ")? + "<impl at ".len();
    let inner = name[start..].split('>').next()?;
    let (head, _end) = inner.rsplit_once(": ")?;
    let mut parts = head.rsplitn(3, ':');
    let _col = parts.next()?;
    let _line = parts.next()?;
    parts.next()
}

/// One source line's scope, from [`line_scopes`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct LineScope {
    /// The innermost `impl` the line sits inside, as the `(line, column)` of its
    /// `impl` keyword, or `None`. See [`Specs::impl_owners`].
    pub impl_loc: Option<(usize, usize)>,
    /// The enclosing `trait` names, outermost first -- empty outside a trait.
    ///
    /// Separate from [`Self::path`], which mixes `mod`, `trait` and `fn`: a `fn`
    /// declared directly in a trait is a *method of that trait*, and its contract
    /// is a promise the trait's implementations inherit, while a `fn` declared in a
    /// `mod` is an ordinary free function. Telling the two apart from a mixed path
    /// would mean guessing which element was the trait. See [`Specs::by_trait`].
    pub trait_path: Vec<String>,
    /// The enclosing `mod`/`trait`/`fn` item names, outermost first. A method's
    /// `impl` is *not* an element (it is named by location, not by a path); a
    /// `fn`'s own name is not an element of the scope of the line that declares
    /// it, because the scope is read before that line's items open. A nested `fn`
    /// therefore sees its outer `fn` in `path`, which is exactly how rustc composes
    /// `f::g`.
    pub path: Vec<String>,
}

/// The kind of item a source line opens, for [`line_scopes`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ItemKind {
    Impl,
    Mod,
    Trait,
    Fn,
}

/// One open item on the [`line_scopes`] stack.
pub(super) struct ScopeFrame {
    kind: ItemKind,
    pub(super) name: String,
    pub(super) impl_loc: Option<(usize, usize)>,
    /// The depth the item's *body* brace opened at, once seen. `None` while the
    /// header has not opened its body yet (a brace on a later line, or a
    /// braceless item). A brace inside a generic argument list does not count, so
    /// `impl Foo<{ 1 }>` stays `None` until the real body brace. See
    /// [`line_scopes`].
    body_depth: Option<i32>,
}

/// The scope of every source line: the innermost `impl` (its keyword location)
/// and the enclosing `mod`/`trait`/`fn` path.
///
/// rustc names a function's *definition* by its shortest crate-unique path
/// suffix, so a free function inside a `mod` is printed `a::f` (or bare `f` when
/// that is already unique crate-wide), a trait's default method is printed
/// `T::value`, and a function nested in a function is printed `f::g`. The source
/// is the only place the full path exists, so this pass recovers it: it walks the
/// file counting brace depth (outside strings, chars and comments) and, for each
/// line, records the `impl` it is inside and the `mod`/`trait`/`fn` names around
/// it. [`Specs::resolve`] then matches a MIR name to a contract by that path, so a
/// nested item's contract is found rather than silently dropped (a false proof).
///
/// The map is indexed by 0-based line number, so a contract's `fn` at 1-based
/// line `L` looks up `L - 1`.
pub(crate) fn line_scopes(source: &str) -> Vec<LineScope> {
    let lines: Vec<&str> = source.lines().collect();
    let mut out: Vec<LineScope> = vec![LineScope::default(); lines.len()];
    // Innermost-last. A frame records the depth its *body* brace opened at, which
    // is what a brace-on-the-next-line header needs: Rust accepts `impl Foo` (or
    // `mod a`, `fn f()`) with the `{` on a later line, and such a header raises no
    // depth on its own line -- so a pop keyed on "depth has not increased" would
    // drop it *before* its items, and every nested contract would be keyed as if
    // the item were absent (a false proof). Recording the body depth keeps the
    // header alive until its own brace opens and the depth returns to it, and
    // ignores a brace that belongs to the *header* (a const-expression generic
    // argument, `impl Foo<{ 1 }>`), which would otherwise pop the frame early.
    let mut stack: Vec<ScopeFrame> = Vec::new();
    let mut depth: i32 = 0;
    // An open block comment's depth, carried across lines by the mask below.
    let mut block_comment_depth = 0u32;
    for (idx, raw) in lines.iter().enumerate() {
        // A comment is not code, and masking rather than deleting keeps every
        // column -- the `impl` location this pass records is a column. A `{` inside
        // a comment then cannot change the depth a real declaration below is read at.
        let masked = comment_mask(raw, &mut block_comment_depth);
        let line = masked.trim_end();
        // The scope of this line is read *before* its own items open, so a `fn`
        // that declares a contract is not inside itself.
        let impl_loc =
            stack.iter().rev().find(|f| f.kind == ItemKind::Impl).and_then(|f| f.impl_loc);
        let path: Vec<String> = stack
            .iter()
            .filter(|f| matches!(f.kind, ItemKind::Mod | ItemKind::Trait | ItemKind::Fn))
            .map(|f| f.name.clone())
            .collect();
        let trait_path: Vec<String> =
            stack.iter().filter(|f| f.kind == ItemKind::Trait).map(|f| f.name.clone()).collect();
        out[idx] = LineScope { impl_loc, path, trait_path };
        // Header detection reads the *masked* line: a `fn`/`impl` inside a comment is
        // not an item, and taking its name would key every later contract to a scope
        // that does not exist. `comment_mask` blanks rather than deletes, so `col` is
        // the raw line's column.
        if let Some(col) = impl_keyword_col(line) {
            stack.push(ScopeFrame {
                kind: ItemKind::Impl,
                name: String::new(),
                impl_loc: Some((idx + 1, col)),
                body_depth: None,
            });
        } else if let Some((kind, name)) = item_head(line) {
            stack.push(ScopeFrame { kind, name, impl_loc: None, body_depth: None });
        }
        // Count braces outside strings, chars, line comments and angle brackets.
        //
        // The depth at which an item's *body* opens is what tells a header
        // whether its body has opened yet: a one-line body (`fn f() -> u8 { 1 }`)
        // raises and returns the depth within the line, so comparing the *final*
        // depth would miss it and leave the frame on the stack, qualifying every
        // later line. The body-opening brace is the first `{` reached while no
        // `<` is open -- a generic argument list can contain a brace-delimited
        // const expression (`impl Foo<{ 1 }>`), and that brace belongs to the
        // *header*, not the body: counting it would mark the frame opened and pop
        // it before the real body, so every method under a brace-in-header `impl`
        // lost its `impl` location and its contract was dropped (a false proof).
        //
        // `depth` is updated for *every* brace so the scope stays right even when
        // a body line contains a `<` that is the comparison operator, not a
        // generic bracket. Angle brackets only decide whether a brace is the body
        // brace, and only until the body is seen.
        let bytes = line.as_bytes();
        let mut body_open_depth: Option<i32> = None;
        let mut body_seen = false;
        let mut angle = 0i32;
        let mut angle_depth: Option<i32> = None;
        let mut i = 0;
        while i < bytes.len() {
            match bytes[i] {
                b'/' if bytes.get(i + 1) == Some(&b'/') => break,
                b'"' => {
                    i += 1;
                    while i < bytes.len() && bytes[i] != b'"' {
                        if bytes[i] == b'\\' {
                            i += 1;
                        }
                        i += 1;
                    }
                }
                b'\'' => {
                    // `'a` is a lifetime; `'a'`, `'{'`, `'\n'` are char literals.
                    // Skipping to the *next* quote would swallow the rest of a
                    // `<'a>` generic list -- including its `>` -- so a lifetime
                    // advances one byte and only a real literal is scanned.
                    let lifetime = matches!(bytes.get(i + 1), Some(c) if c.is_ascii_alphabetic() || *c == b'_')
                        && bytes.get(i + 2) != Some(&b'\'');
                    if !lifetime {
                        i += 1;
                        while i < bytes.len() && bytes[i] != b'\'' {
                            if bytes[i] == b'\\' {
                                i += 1;
                            }
                            i += 1;
                        }
                    }
                }
                b'{' if body_seen || angle == 0 => {
                    if !body_seen {
                        body_seen = true;
                        body_open_depth = Some(depth + 1);
                    }
                    depth += 1;
                }
                b'{' => depth += 1,
                b'}' => depth -= 1,
                b'<' if !body_seen && angle == 0 => {
                    angle = 1;
                    angle_depth = Some(depth);
                }
                b'<' if !body_seen && angle_depth == Some(depth) => angle += 1,
                b'>' if !body_seen && angle > 0 && angle_depth == Some(depth) => angle -= 1,
                _ => {}
            }
            i += 1;
        }
        // Record the depth the header's body brace opened at, once, so its pop
        // waits for the matching close instead of firing on the header line. A
        // frame that has already opened is left alone: a later brace inside its
        // body belongs to that body, not to the header.
        if let Some(last) = stack.last_mut() {
            if last.body_depth.is_none() {
                if let Some(d) = body_open_depth {
                    last.body_depth = Some(d);
                }
            }
        }
        // A header with no brace that ends in `;` declares an item without a body
        // (`mod a;`, a trait's `fn f();`): it never opens, so it must not linger on
        // the stack and qualify every later line.
        if let Some(last) = stack.last() {
            if last.body_depth.is_none() && line.trim_end().ends_with(';') {
                stack.pop();
            }
        }
        // An item whose block has closed by the end of this line is no longer
        // enclosing anything: pop it once its body brace has opened and the depth
        // returns to the depth that brace opened at. A header that has not opened
        // yet is kept. The comparison uses the recorded body depth rather than the
        // pre-header depth, so an `impl` header that shares its line with the
        // enclosing block's close still pops at the right point.
        while let Some(f) = stack.last() {
            if let Some(d) = f.body_depth {
                if depth < d {
                    stack.pop();
                } else {
                    break;
                }
            } else {
                break;
            }
        }
    }
    out
}

/// The `mod`/`trait`/`fn` item a source line opens, if it opens one.
///
/// Only a line whose first token (after visibility and modifiers) is `mod`,
/// `trait` or `fn` counts, so a mention inside a comment or a call like
/// `fn_call()` is not an item. The name is the leading identifier, which is all
/// rustc's own path uses -- generics (`fn f<T>`) and arguments are dropped.
fn item_head(raw: &str) -> Option<(ItemKind, String)> {
    let mut rest = raw.trim_start();
    loop {
        let t = rest.trim_start();
        let mut advanced = false;
        for p in [
            "pub(crate)",
            "pub(self)",
            "pub(super)",
            "pub",
            "unsafe",
            "async",
            "const",
            "default",
            "extern",
        ] {
            if let Some(r) = t.strip_prefix(p) {
                if r.starts_with(|c: char| c.is_whitespace()) {
                    rest = r;
                    advanced = true;
                    break;
                }
            }
        }
        if !advanced {
            rest = t;
            break;
        }
    }
    // An `extern "C"` ABI string sits between the keyword and `fn`.
    if let Some(after) = rest.strip_prefix('"') {
        if let Some(end) = after.find('"') {
            rest = after[end + 1..].trim_start();
        }
    }
    let (kw, kind) = if let Some(r) = rest.strip_prefix("mod ") {
        (r, ItemKind::Mod)
    } else if let Some(r) = rest.strip_prefix("trait ") {
        (r, ItemKind::Trait)
    } else if rest.starts_with("fn ") {
        return Some((ItemKind::Fn, fn_name(raw)?));
    } else {
        return None;
    };
    let name: String = kw.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
    if name.is_empty() { None } else { Some((kind, name)) }
}

/// The 1-based column of an `impl` keyword on this line, if it has one.
///
/// The column is what rustc prints in `<impl at FILE:L:C: …>`, so it must match
/// rustc's own count: 1-based, counting characters from the start of the line.
/// Only a line whose first non-space token is `impl` (optionally after `unsafe`)
/// counts, so a nested `impl` inside a body is found but a mention of `impl` in a
/// comment or identifier is not.
pub(super) fn impl_keyword_col(raw: &str) -> Option<usize> {
    let trimmed = raw.trim_start();
    let offset = raw.len() - trimmed.len();
    let (rest, col0) = match trimmed.strip_prefix("unsafe ") {
        Some(r) => (r, offset + "unsafe ".len()),
        None => (trimmed, offset),
    };
    let rest = rest.strip_prefix("impl")?;
    // `impl` must be a whole word: `impl_thing` is an identifier.
    if rest.chars().next().is_some_and(|c| c.is_ascii_alphanumeric() || c == '_') {
        return None;
    }
    Some(raw[..col0].chars().count() + 1)
}

/// The owner type of an `impl` header, as the base type name rustc prints in a
/// call (`Foo` in `Foo::m`, `Slot` in `<Slot as Stow>::stash`).
///
/// `impl Foo` -> `Foo`; `impl Stow for Slot` -> `Slot` (the type after `for`);
/// `impl<T> Gen<T>` -> `Gen`; `impl From<u8> for Bar` -> `Bar`. A generic
/// parameter list is skipped before the first type name, and the base name is
/// taken so a call's `base_type` (which strips generics) compares equal.
pub(crate) fn impl_owner(header: &str) -> Option<String> {
    let after = header.trim_start().strip_prefix("unsafe ").unwrap_or(header.trim_start());
    let rest = after.strip_prefix("impl")?;
    // Skip an `impl<T, U>` parameter list.
    let rest = rest.trim_start();
    let rest = if let Some(r) = rest.strip_prefix('<') {
        let mut depth = 1usize;
        let mut end = 0usize;
        for (i, c) in r.char_indices() {
            match c {
                '<' => depth += 1,
                '>' => {
                    depth -= 1;
                    if depth == 0 {
                        end = i + 1;
                        break;
                    }
                }
                _ => {}
            }
        }
        &r[end..]
    } else {
        rest
    };
    // `for` selects the implementing type; otherwise the first type is the owner.
    let (before, after_for) = match rest.split_once(" for ") {
        Some((b, a)) => (b, Some(a)),
        None => (rest, None),
    };
    let source = after_for.unwrap_or(before);
    let name: String = source
        .trim_start()
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect();
    if name.is_empty() { None } else { Some(name) }
}

/// The text inside the first balanced `<…>` of `s`, or `None` when there is none.
///
/// Balanced rather than "up to the first `>`": a trait argument can itself be
/// generic (`impl Trait<Option<u8>> for Foo`), and cutting at the first `>` would
/// read `Option<u8` as the argument -- a different instantiation from the call's
/// `Option<u8>`, so a call to the impl would be refused. See [`impl_trait_args`].
pub(crate) fn angle_inner(s: &str) -> Option<&str> {
    let open = s.find('<')?;
    let mut depth = 0usize;
    for (i, c) in s[open..].char_indices() {
        match c {
            '<' => depth += 1,
            '>' => {
                depth -= 1;
                if depth == 0 {
                    return Some(s[open + 1..open + i].trim());
                }
            }
            _ => {}
        }
    }
    None
}

/// The text of an `impl` header's *trait clause*: everything between the skipped
/// `impl<…>` parameter list and the ` for `, or `None` for an inherent `impl`.
///
/// `impl<T> From<T> for Wrapper<T>` gives `From<T>`, `impl From<u8> for u16` gives
/// `From<u8>`, and `impl u16` gives `None`. This is the shared reading of the two
/// things an `impl` says about its trait: the path ([`impl_trait`]) and the
/// arguments ([`impl_trait_args`]).
fn impl_trait_clause(header: &str) -> Option<&str> {
    let after = header.trim_start().strip_prefix("unsafe ").unwrap_or(header.trim_start());
    let rest = after.strip_prefix("impl")?;
    // Skip an `impl<T, U>` parameter list, as `impl_owner` does.
    let rest = rest.trim_start();
    let rest = if let Some(r) = rest.strip_prefix('<') {
        let mut depth = 1usize;
        let mut end = 0usize;
        for (i, c) in r.char_indices() {
            match c {
                '<' => depth += 1,
                '>' => {
                    depth -= 1;
                    if depth == 0 {
                        end = i + 1;
                        break;
                    }
                }
                _ => {}
            }
        }
        &r[end..]
    } else {
        rest
    };
    // A trait impl has `Trait for Type`; an inherent one has only `Type`.
    let (before, _) = rest.split_once(" for ")?;
    Some(before)
}

/// The *trait* an `impl` block implements, read from its header, or `None` for an
/// inherent `impl`.
///
/// `impl From<u8> for u16` yields `Some("From")`, `impl std::convert::From<u8>
/// for u16` yields `Some("std::convert::From")` and `impl u16` yields `None`. The
/// full path is kept, not just the last segment, because that is exactly what
/// separates a local `impl From<u8> for u16` from the standard library's: a call
/// the compiler resolved to the library trait prints its path
/// (`<u16 as std::convert::From<u8>>::from`), which is *not* a suffix of the bare
/// `From` a local impl was written with. See [`Specs::impl_traits`].
///
/// The `impl`'s type parameters (`impl<T> From<T> for …`) are skipped first,
/// exactly as in [`impl_owner`], and the trait is the text *before* ` for ` when
/// there is one, up to (not including) its own `<…>` type-argument list.
pub(crate) fn impl_trait(header: &str) -> Option<String> {
    let before = impl_trait_clause(header)?;
    // The trait path is the leading `a::b::C` of the clause; its own `<…>` type
    // arguments and any `where` clause are dropped.
    let path: String = before
        .trim_start()
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == ':')
        .collect();
    let path = path.trim_end_matches(':').to_string();
    if path.is_empty() { None } else { Some(path) }
}

/// The *trait arguments* an `impl` block instantiates, as written, or `None` for an
/// inherent `impl` or one whose trait names no arguments.
///
/// `impl From<u8> for u16` yields `Some("u8")` and `impl From<Local> for u16` yields
/// `Some("Local")`. These are the one thing that separates two impls of a generic
/// trait that share a path, an owner and a method: the library's `From<u8> for u16`
/// and a local `From<Local> for u16` differ only here, so a call to one must not be
/// answered from the other's body. See [`Specs::impl_trait_args`].
pub(crate) fn impl_trait_args(header: &str) -> Option<String> {
    let before = impl_trait_clause(header)?;
    let inner = angle_inner(before)?;
    (!inner.is_empty()).then(|| inner.to_string())
}

/// Whether a trait path written in an `impl` header names an external crate, so
/// that prefixing the enclosing module would be wrong.
///
/// `std::convert::From`, `core::cmp::Ord`, `alloc::…` and a `crate::`/`self::`
/// path are already rooted; a bare `From` or a `super::m::From` is relative to the
/// module the `impl` sits in. See [`extract`]'s use of [`Specs::impl_traits`].
fn is_absolute_trait_path(path: &str) -> bool {
    let first = path.split("::").next().unwrap_or(path);
    matches!(first, "std" | "core" | "alloc" | "crate" | "self" | "super")
}

/// The traits the crate declares, as module-qualified paths (`Trait` for a
/// crate-root trait, `m::Trait` for one inside `mod m`).
///
/// rustc prints a trait in a call as its *shortest crate-unique* path, so a bare
/// name in a dump is this crate's crate-root trait only when one exists; when it
/// does not, a bare name is the shortening of the crate's only trait of that name
/// (or an external trait). Recording the declared set is what lets the executor
/// tell those apart instead of treating a same-named suffix as identity. See
/// [`Specs::declared_traits`].
pub(crate) fn declared_traits(scopes: &[LineScope], lines: &[&str]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for (idx, raw) in lines.iter().enumerate() {
        // `item_head` already ignores an `impl` line and every other item kind.
        let Some((ItemKind::Trait, name)) = item_head(raw) else {
            continue;
        };
        let qualified = if scopes[idx].path.is_empty() {
            name
        } else {
            format!("{}::{}", scopes[idx].path.join("::"), name)
        };
        out.insert(qualified);
    }
    out
}

/// Qualify a trait path written in an `impl` header the way rustc prints a call
/// to it: resolve a leading name through the module's imports, then prefix the
/// enclosing module path.
///
/// `use std::convert::From;` makes a bare `From` inside that module the standard
/// trait, whose call prints as `std::convert::From`; without resolving the import
/// the scanner would record `m::From` and no call would match -- a lost proof. A
/// path that already names a crate (`std::…`, `core::…`) is kept as written, and a
/// bare name with no import is prefixed with the module, which is how rustc prints
/// a module-local trait. See [`Specs::impl_traits`].
pub(super) fn qualify_trait(
    written: &str,
    scope: &[String],
    imports: &BTreeMap<String, String>,
) -> String {
    // Rust's leading `::` is the external-crate root: `::core::hash::Hasher` is ALWAYS the
    // external crate, even when this crate declares a local module `core`. Keep the `::` so
    // the key stays DISTINCT from a local `core::hash::Hasher` (an external impl must never
    // be checked against the local contract), while two `#[path]` inclusions still agree on
    // one spelling (so one std trait is not seen as two unresolved paths).
    if written.starts_with("::") {
        return written.to_string();
    }
    // A path written with a *relative* root names the same trait as the
    // module-qualified path the declaration is keyed by, so it has to be resolved
    // to that spelling or the two never meet:
    //
    // * `crate::T` at the crate root is `T`; inside `mod m` it is still `T`, since
    //   `crate` names the root and the root's module path is empty.
    // * `self::T` inside `mod m` is `m::T`.
    // * `super::T` inside `mod m::inner` is `m::T`.
    //
    // Without this, `impl crate::T for S` was never paired with `T`'s declaration
    // contract: the impl was not checked against it at all, and the declaration was
    // reported as having no implementation -- the promise silently unenforced, which
    // is the outcome this frontend treats as worse than a refusal.
    if let Some(normalized) = resolve_relative_trait_path(written, scope) {
        return normalized;
    }
    if is_absolute_trait_path(written) {
        return written.to_string();
    }
    let first = written.split("::").next().unwrap_or(written);
    if let Some(full) = imports.get(first) {
        return format!("{full}{}", &written[first.len()..]);
    }
    if scope.is_empty() {
        written.to_string()
    } else {
        format!("{}::{}", scope.join("::"), written)
    }
}

/// Resolve a trait path written with a leading `crate`/`self`/`super` to the
/// module-qualified path a declaration is keyed by.
///
/// `None` when the path has no such root, which leaves the caller's import and
/// module-prefix logic to handle it. A leading `self` at the crate root resolves to
/// the root, so `self::T` and `T` are the same key; a `super` with no enclosing
/// module cannot resolve and is left to the caller rather than guessed at.
fn resolve_relative_trait_path(written: &str, scope: &[String]) -> Option<String> {
    let mut segments: Vec<&str> = written.split("::").collect();
    let mut base: Vec<String> = scope.to_vec();
    let mut saw_root = false;
    while let Some(first) = segments.first().copied() {
        match first {
            "crate" => {
                base.clear();
                segments.remove(0);
                saw_root = true;
            }
            "self" => {
                segments.remove(0);
                saw_root = true;
            }
            "super" => {
                // A `super` past the root cannot resolve; the caller keeps the
                // written form, which will simply not match a declaration.
                base.pop()?;
                segments.remove(0);
                saw_root = true;
            }
            _ => break,
        }
    }
    if !saw_root {
        return None;
    }
    // `self::` / `crate::` with nothing after it names the module itself, which is
    // not a trait; keeping the written form makes it a non-match rather than a key.
    if segments.is_empty() {
        return None;
    }
    base.extend(segments.into_iter().map(|s| s.to_string()));
    Some(base.join("::"))
}

/// The text of an `impl` header, spanning lines until its body-opening `{` (or the
/// `;` of a bodyless item).
///
/// Rust permits the header to wrap, so `impl Trait\n    for Foo {` declares the
/// same impl as a one-line spelling. Reading only the `impl` keyword's own line
/// loses the trait there, and a lost trait is a refused projected call -- a lost
/// proof. See [`extract`].
pub(super) fn impl_header(lines: &[&str], start: usize) -> String {
    let mut out = String::new();
    let mut angle = 0i32;
    let mut seen_angle = false;
    for raw in &lines[start..] {
        let mut line = *raw;
        // Drop a trailing line comment so a `{` inside it is not the body brace.
        if let Some(i) = line.find("//") {
            line = &line[..i];
        }
        let mut cut = line.len();
        for (i, c) in line.char_indices() {
            match c {
                '<' if !seen_angle => {
                    angle += 1;
                    seen_angle = true;
                }
                '<' if angle > 0 => angle += 1,
                '>' if angle > 0 => angle -= 1,
                '{' if angle == 0 => {
                    cut = i;
                    break;
                }
                ';' if angle == 0 => {
                    cut = i;
                    break;
                }
                _ => {}
            }
        }
        out.push_str(&line[..cut]);
        if cut < line.len() {
            break;
        }
        out.push(' ');
    }
    out
}

/// The generic parameters an `impl` header declares and the type it is written for,
/// as written: `impl<T: Copy> Tr<u8> for Wrap<T> where …` is `(["T"], "Wrap<T>")`.
pub(super) fn impl_parts(header: &str) -> Option<(Vec<String>, String)> {
    let rest = header.trim_start();
    let rest = rest.strip_prefix("unsafe ").unwrap_or(rest).trim_start().strip_prefix("impl")?;
    let (params, rest) = match rest.trim_start().strip_prefix('<') {
        Some(r) => {
            let list = angle_inner(&format!("<{r}"))?.to_string();
            let names = split_top_level(&list, ',').into_iter().filter_map(|p| {
                let p = p.strip_prefix("const ").unwrap_or(&p);
                let name = p.split([':', '=']).next()?.trim();
                (!name.starts_with('\'')).then(|| name.to_string())
            });
            (names.collect(), &r[list.len() + 1..])
        }
        None => (Vec::new(), rest),
    };
    // `for` separates the trait from the type unless it opens a `for<'a>` bound.
    let mut depth = 0i32;
    let mut start = 0;
    let mut end = rest.len();
    let mut prev = ' ';
    for (i, c) in rest.char_indices() {
        match c {
            '<' | '(' | '[' => depth += 1,
            '>' if prev != '-' => depth -= 1,
            ')' | ']' => depth -= 1,
            c if c.is_whitespace() && depth == 0 => {
                let word = rest[i..].split_whitespace().next().unwrap_or("");
                if word == "for" {
                    start = i + rest[i..].find("for")? + 3;
                } else if word == "where" {
                    end = i;
                    break;
                }
            }
            _ => {}
        }
        prev = c;
    }
    let ty = rest.get(start..end)?.trim().trim_start_matches('!').to_string();
    (!ty.is_empty()).then_some((params, ty))
}
