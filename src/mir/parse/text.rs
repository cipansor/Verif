//! Lexical helpers: comments, literals, balanced splitting, annotations.

/// Split a struct-literal field `name: value` at the first top-level `:`, and
/// return `(name, value)`.
///
/// A `::` inside the value (a path in a constant, say) is not the separator, so
/// the scan skips a `:` that is immediately followed or preceded by another `:`.
/// Returns `None` when there is no separator at all, which is a shape the
/// printer does not produce for a struct literal.
pub(super) fn split_field_name(field: &str) -> Option<(&str, &str)> {
    let bytes = field.as_bytes();
    let mut depth = 0i32;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'(' | b'[' | b'{' | b'<' => depth += 1,
            b')' | b']' | b'}' | b'>' => depth -= 1,
            b':' if depth == 0 => {
                let prev_is_colon = i > 0 && bytes[i - 1] == b':';
                let next_is_colon = bytes.get(i + 1) == Some(&b':');
                if !prev_is_colon && !next_is_colon {
                    return Some((&field[..i], &field[i + 1..]));
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Split `s` on `sep`, ignoring separators nested in `()`, `[]`, `{}`, `<…>` or
/// string literals.
/// The index just past a literal or comment that starts at `k`, or `None` if none
/// does. One definition of Rust's literal syntax for both readers that need it: the
/// field splitter here and the struct-head lexer in `spec`.
///
/// A brace, comma or semicolon inside a literal is *data*, and a comment's
/// punctuation is not code. Counting either as a delimiter gives a struct the wrong
/// field list -- which hides a panicking field destructor from the drop check -- or
/// leaves a one-line body looking unclosed, so the struct cursor swallows the
/// contracts that follow it.
pub(crate) fn skip_literal_or_comment(bytes: &[char], k: usize) -> Option<usize> {
    match bytes.get(k)? {
        '"' => {
            let mut i = k + 1;
            while i < bytes.len() {
                match bytes[i] {
                    '\\' => i += 2,
                    '"' => return Some(i + 1),
                    _ => i += 1,
                }
            }
            Some(bytes.len())
        }
        // A raw string (`r"…"`, `r#"…"#`, `br#"…"#`) or a byte string (`b"…"`). The
        // closing quote of a raw string must be followed by the same number of `#`s,
        // so a `"` inside it does not end it -- read as an ordinary string, the rest
        // of the raw text became code, and a `#[cfg]`-looking line in a doc string
        // hid the enum variants behind it.
        'r' | 'b' => {
            let mut i = k + 1;
            // A **byte string** (`b"…"`) is escaped like an ordinary string, not
            // terminated by hashes: `b"\""` read by the raw path ended at the escaped
            // quote, so the real closing quote started a phantom string and the
            // struct's `}` was lost -- the cursor then swallowed the next contract.
            if bytes[k] == 'b' && bytes.get(i) == Some(&'"') {
                return skip_literal_or_comment(bytes, i);
            }
            if bytes.get(i) == Some(&'r') {
                i += 1;
            }
            let mut hashes = 0;
            while bytes.get(i) == Some(&'#') {
                hashes += 1;
                i += 1;
            }
            if bytes.get(i) != Some(&'"') {
                return None;
            }
            i += 1;
            while i < bytes.len() {
                if bytes[i] == '"' {
                    let mut j = i + 1;
                    let mut seen = 0;
                    while seen < hashes && bytes.get(j) == Some(&'#') {
                        seen += 1;
                        j += 1;
                    }
                    if seen == hashes {
                        return Some(j);
                    }
                }
                i += 1;
            }
            Some(bytes.len())
        }
        // A char or byte literal -- but not a lifetime, which has no closing quote.
        // The escape is consumed as a unit, so `'\''` does not end at its inner
        // apostrophe and leave the real closing quote to open a fake literal.
        '\'' => {
            let mut i = k + 1;
            let mut steps = 0;
            while i < bytes.len() && steps < 12 {
                match bytes[i] {
                    '\\' => i += 2,
                    '\'' => return Some(i + 1),
                    c if c.is_whitespace() || matches!(c, ',' | ';' | '>' | ')' | ']' | '=') => {
                        return None;
                    }
                    _ => i += 1,
                }
                steps += 1;
            }
            None
        }
        '/' => match bytes.get(k + 1) {
            Some('/') => Some(bytes.len()),
            // Rust block comments nest.
            Some('*') => {
                let mut depth = 1i32;
                let mut i = k + 2;
                while i < bytes.len() {
                    if bytes[i] == '/' && bytes.get(i + 1) == Some(&'*') {
                        depth += 1;
                        i += 2;
                    } else if bytes[i] == '*' && bytes.get(i + 1) == Some(&'/') {
                        depth -= 1;
                        i += 2;
                        if depth == 0 {
                            return Some(i);
                        }
                    } else {
                        i += 1;
                    }
                }
                Some(bytes.len())
            }
            _ => None,
        },
        _ => None,
    }
}

pub fn split_top_level(s: &str, sep: char) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    // A `->` is a token, not a `>`: counting the arrow as a closing bracket drove
    // the depth negative, so a field returning a tuple (`fn() -> (u8, u8)`) had its
    // return type's commas read as field separators -- a field list with the wrong
    // types at the wrong indices. A literal's or comment's punctuation is not a
    // separator either, for the same reason.
    let chars: Vec<char> = s.chars().collect();
    let mut prev_dash = false;
    let mut i = 0;
    while i < chars.len() {
        if let Some(next) = skip_literal_or_comment(&chars, i) {
            cur.extend(&chars[i..next.min(chars.len())]);
            i = next;
            continue;
        }
        let ch = chars[i];
        i += 1;
        if prev_dash && ch == '>' {
            prev_dash = false;
            cur.push(ch);
            continue;
        }
        prev_dash = ch == '-';
        match ch {
            '(' | '[' | '{' | '<' => {
                depth += 1;
                cur.push(ch);
            }
            ')' | ']' | '}' | '>' => {
                depth -= 1;
                cur.push(ch);
            }
            c if c == sep && depth == 0 => {
                out.push(cur.trim().to_string());
                cur.clear();
            }
            _ => cur.push(ch),
        }
    }
    if !cur.trim().is_empty() || !out.is_empty() {
        out.push(cur.trim().to_string());
    }
    out.retain(|p| !p.is_empty());
    out
}

/// Drop a trailing `: Ty` annotation from `(place: ty)`.
pub(super) fn strip_annot(s: &str) -> &str {
    let t = s.trim();
    if t.starts_with('(') && t.ends_with(')') {
        let inner = &t[1..t.len() - 1];
        if let Some(i) = find_top_level_colon(inner) {
            return inner[..i].trim();
        }
        // `(*_2)` is a bare dereference, not an annotated place. Stripping the
        // parentheses here would leave `*_2`, which no place parser reads -- the
        // deref arm matches the `(*` prefix and the parens are part of it -- so a
        // whole-place deref would parse as `None` and the read become unknown.
        // The parens are kept for that shape and stripped for every other, which
        // is what `parse_place` expects.
        if inner.trim_start().starts_with('*') {
            return t;
        }
        return inner.trim();
    }
    t
}

pub(super) fn find_top_level_colon(s: &str) -> Option<usize> {
    let mut depth = 0i32;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ':' if depth == 0 => return Some(i),
            _ => {}
        }
    }
    None
}

/// Drop the single closing paren that ends an rvalue's argument list.
///
/// `trim_end_matches(')')` is the wrong tool here: it strips *every* trailing
/// paren, so `Len((*_1))` -- how a compiler before 1.99 prints a slice's length --
/// loses both and leaves the unparseable `(*_1`, which makes the length `Unknown`
/// and the bounds check above `a[i]` unmodelled. One `strip_suffix` keeps the
/// place's own parens, so `(*_1)` survives to `parse_place`.
pub(super) fn close_paren(s: &str) -> &str {
    s.trim().strip_suffix(')').unwrap_or(s.trim())
}

/// Drop a leading `copy ` / `move ` from a place expression.
///
/// `Len(copy _1)` and `PtrMetadata(copy _1)` print the operand the same way any
/// other rvalue does, so the marker has to be removed before the place parses.
/// Only those two rvalues are routed through here; a plain `copy _1` is handled
/// by `parse_operand`, which keeps the marker as part of the operand.
pub(super) fn strip_copy(s: &str) -> &str {
    let t = s.trim();
    t.strip_prefix("copy ").or_else(|| t.strip_prefix("move ")).unwrap_or(t)
}

/// Drop balanced `<…>` generic arguments from a path, so `Option::<u8>::Some`
/// reads as `Option::::Some` (empty segments are filtered by the caller).
pub(crate) fn strip_generics(s: &str) -> String {
    let mut out = String::new();
    let mut depth = 0i32;
    for c in s.chars() {
        match c {
            '<' => depth += 1,
            '>' => {
                if depth > 0 {
                    depth -= 1;
                } else {
                    out.push(c);
                }
            }
            _ if depth == 0 => out.push(c),
            _ => {}
        }
    }
    out
}

/// Given text positioned *after* an opening `(`, return `(inner, rest)` where
/// `inner` ends at the matching `)` and `rest` is everything after it. Nested
/// brackets are tracked, so a message containing `(…)` does not end the scan.
pub(super) fn take_until_close(s: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' => {
                if depth == 0 {
                    return Some((&s[..i], &s[i + 1..]));
                }
                depth -= 1;
            }
            ']' | '}' => depth -= 1,
            _ => {}
        }
    }
    None
}

pub(super) fn matching_paren(s: &str, open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (i, ch) in s.char_indices().skip(open) {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

pub(super) fn unquote(s: &str) -> String {
    let t = s.trim();
    let inner = t.strip_prefix('"').and_then(|x| x.strip_suffix('"')).unwrap_or(t);
    inner.replace("\\\"", "\"").replace("\\n", "\n")
}

/// Whether `s` has a space that is not inside a `<...>` generic list.
///
/// rustc prints a generic argument list with a space after the comma
/// (`Result::<u8, u8>::Ok`), so a plain `contains(' ')` rejects a variant
/// construction this parser can read. A space *outside* the angle brackets is a
/// different shape (a call expression), so it is still refused.
pub(super) fn has_top_level_space(s: &str) -> bool {
    let mut depth = 0i32;
    for c in s.chars() {
        match c {
            '<' => depth += 1,
            '>' => depth -= 1,
            ' ' if depth <= 0 => return true,
            _ => {}
        }
    }
    false
}

/// Strip a cast's trailing kind annotation (` (IntToInt)`, ` (Transmute)`,
/// ` (BoxDerefTransmute)`, …) from its printed type.
///
/// The kind is a non-empty parenthesised identifier beginning with an uppercase
/// letter, so `*const ()`'s empty `()` is kept while `*const () (PtrToPtr)` loses
/// only the `(PtrToPtr)`.
pub(super) fn strip_cast_kind(s: &str) -> &str {
    let s = s.trim();
    if s.ends_with(')') {
        if let Some(i) = s.rfind(" (") {
            let inner = &s[i + 2..s.len() - 1];
            if !inner.is_empty() && inner.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                return s[..i].trim();
            }
        }
    }
    s
}

/// The byte offset of the first ` as ` that is not inside `<...>` or `(...)`.
///
/// The cast arm needs the *cast's* ` as `, but a promoted constant's use-site
/// spelling contains one of its own inside the `<T as Trait>` projection
/// (`const <Self as range_shim::a::Custom>::into_iter::promoted[0]`). A plain
/// `find(" as ")` matched that one, so the whole operand was read as a cast of the
/// string `const <Self` and the promoted constant was never recorded -- an
/// MSRV-only failure, because current stable prints a plain `from_str` instead.
/// The search skips `<>` and `()` nesting, so the projection's ` as ` is invisible
/// and a real cast (`const 3_i32 as u32 (IntToInt)`) is still found.
pub(super) fn find_top_level_as(s: &str) -> Option<usize> {
    let b = s.as_bytes();
    let mut angle = 0i32;
    let mut paren = 0i32;
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'<' => angle += 1,
            b'>' => angle -= 1,
            b'(' => paren += 1,
            b')' => paren -= 1,
            b' ' if angle <= 0 && paren <= 0 && s[i..].starts_with(" as ") => {
                return Some(i);
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Find the ` = ` that separates destination from rvalue, skipping `==`.
pub(super) fn find_assign_eq(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut depth = 0i32;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'(' | b'[' => depth += 1,
            b')' | b']' => depth -= 1,
            b'=' if depth == 0 => {
                let prev = if i == 0 { b' ' } else { bytes[i - 1] };
                let next = *bytes.get(i + 1).unwrap_or(&b' ');
                if prev != b'=' && prev != b'!' && prev != b'<' && prev != b'>' && next != b'=' {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}
