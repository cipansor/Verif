//! Which `const` names are items of the crate rather than parameters or locals.

use crate::mir::spec::lexer::comment_mask;
use std::collections::BTreeSet;

/// The names of `const` generic parameters declared anywhere in the source.
///
/// A `const` generic parameter (`fn f<const N: usize>()`) is erased from the MIR
/// dump's function header, but its *uses* print as a bare `const N` -- the same
/// spelling a crate-level `const N` item's use site gets. That collides with the
/// whole-crate heuristic [`crate_level_consts`] and `parse::bare_const_uses` use to
/// tell a crate-level item from a function-local one: a const-generic `N` makes
/// `N` look "used bare", so a function-local `const N` in some *other* function
/// keeps a bare program-wide key, and an unrelated contract naming `N` resolves to
/// that local's value -- a false proof (or a spurious vacuous-precondition
/// failure). The names are read here so both passes can ignore them.
///
/// The tell is positional: a `const` generic parameter is always written
/// `const NAME:` after a `<` (first parameter) or a `,` (a later one), whereas a
/// `const` *item* is never preceded by either. So a `const NAME:` whose
/// preceding non-space character is `<` or `,` is a parameter.
///
/// Rust allows arbitrary whitespace and comments between the `const` keyword and
/// the name, so `const\n    N: usize` and `const/*c*/N: usize` are the same
/// parameter as `const N: usize`. Matching a literal `"const "` would miss both,
/// leaving the name in `const_generics` absent and its bare uses in the parser's
/// heuristic -- the leak this function exists to close. So the keyword is read as
/// a token and the name is taken after any run of whitespace and comments.
pub fn const_generic_params(source: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let bytes = source.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        // Skip comments and string/char literals so a `const N:` in text is not read.
        if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'/') {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i += 2;
            continue;
        }
        if bytes[i] == b'"' {
            i += 1;
            while i < bytes.len() && bytes[i] != b'"' {
                if bytes[i] == b'\\' {
                    i += 1;
                }
                i += 1;
            }
            i += 1;
            continue;
        }
        // The `const` keyword must be a whole word: `constant` is not one.
        if bytes[i..].starts_with(b"const")
            && !bytes.get(i + 5).is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_')
        {
            // The preceding non-space character decides: `<`/`,` means a generic
            // parameter, anything else (or the start of the file) an item.
            let before = source[..i].trim_end().as_bytes().last().copied();
            if matches!(before, Some(b'<') | Some(b',')) {
                // Skip whitespace and comments between `const` and the name.
                let mut j = i + "const".len();
                loop {
                    while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                        j += 1;
                    }
                    if bytes.get(j) == Some(&b'/') && bytes.get(j + 1) == Some(&b'/') {
                        while j < bytes.len() && bytes[j] != b'\n' {
                            j += 1;
                        }
                        continue;
                    }
                    if bytes.get(j) == Some(&b'/') && bytes.get(j + 1) == Some(&b'*') {
                        j += 2;
                        while j + 1 < bytes.len() && !(bytes[j] == b'*' && bytes[j + 1] == b'/') {
                            j += 1;
                        }
                        // An unterminated block comment runs to the end of the
                        // source; `j` must not pass `bytes.len()`, or the slice
                        // below panics. `verify_file_with` scans contracts before
                        // it invokes rustc, so malformed source must not crash
                        // verification -- it is rustc's error to report.
                        j = (j + 2).min(bytes.len());
                        continue;
                    }
                    break;
                }
                let after = &source[j..];
                let name: String =
                    after.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
                let plain =
                    name.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_');
                if plain && after[name.len()..].trim_start().starts_with(':') {
                    out.insert(name);
                }
            }
            i += "const".len();
            continue;
        }
        i += 1;
    }
    out
}

/// The names of `const` items declared at module scope -- outside any brace.
///
/// The MIR dump prints a crate-level `const` and a function-local one
/// identically, so the definition alone cannot say which it is; the use site
/// (`const L` bare vs `const f::L` qualified) is the usual tell. A crate-level
/// constant that a *contract* names but the body never uses has no use site at
/// all, so that tell is silent and the definition would be dropped, leaving the
/// contract unreadable. The source, though, says plainly whether the item is
/// inside a `fn` body: a crate-level item sits at brace depth zero.
///
/// The scan tracks brace depth over the whole file, ignoring braces inside string
/// and character literals and inside comments, and records the name of every
/// `const NAME: …` seen at depth zero. It deliberately does not try to be a Rust
/// parser: a `const` generic parameter or an associated constant inside an `impl`
/// is at depth > 0 and so is not recorded, which is the safe direction (recording
/// too much would re-open the local-leak false proof).
pub fn crate_level_consts(source: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut depth: i32 = 0;
    // An open block comment's depth, carried across lines by the mask below.
    let mut block_comment_depth = 0u32;
    // The last non-whitespace byte of the preceding lines, so a `const NAME:`
    // that starts a line can still be told a generic parameter (the `<` or `,`
    // sits on an earlier line) from an item. See [`const_generic_params`].
    let mut prev_last: Option<u8> = None;
    for raw in source.lines() {
        // A comment is not code, and masking rather than deleting keeps every
        // column -- the `impl` location this pass records is a column. A `{` inside
        // a comment then cannot change the depth a real declaration below is read at.
        let masked = comment_mask(raw, &mut block_comment_depth);
        let line = masked.trim_end();
        // A `const NAME: …` at depth zero is a crate-level item. The name is read
        // before the braces on the line are counted, so `const L: u8 = 3;` is
        // caught while a `const` inside a `fn` body (depth > 0) is not. A
        // `const` generic parameter is not an item, and is told apart by what
        // precedes it: a parameter follows a `<` or `,`, an item never does. The
        // `<`/`,` may sit on an earlier line (a multi-line parameter list), which
        // is what `prev_last` carries. See [`const_generic_params`].
        if depth == 0 {
            let t = line.trim_start();
            let t = t.strip_prefix("pub(crate) ").or_else(|| t.strip_prefix("pub ")).unwrap_or(t);
            if let Some(after) = t.strip_prefix("const ") {
                let preceded = line[..line.len() - t.len()].trim_end().as_bytes().last().copied();
                let before = preceded.or(prev_last);
                let name: String =
                    after.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
                let plain =
                    name.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_');
                if plain
                    && !matches!(before, Some(b'<') | Some(b','))
                    && after[name.len()..].trim_start().starts_with(':')
                {
                    out.insert(name);
                }
            }
        }
        // Count braces outside strings, chars and line comments.
        let bytes = line.as_bytes();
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
                    i += 1;
                    while i < bytes.len() && bytes[i] != b'\'' {
                        if bytes[i] == b'\\' {
                            i += 1;
                        }
                        i += 1;
                    }
                }
                b'{' => depth += 1,
                b'}' => depth -= 1,
                _ => {}
            }
            i += 1;
        }
        if let Some(c) = line.trim_end().as_bytes().last() {
            prev_last = Some(*c);
        }
    }
    out
}
