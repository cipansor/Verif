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

/// The characters of `s` that are code, with their byte offsets: string, byte and
/// character literals are skipped whole, so a bracket inside one is not counted.
pub(super) fn code_chars(s: &str) -> Vec<(usize, char)> {
    let chars: Vec<char> = s.chars().collect();
    let mut out = Vec::with_capacity(chars.len());
    let mut offset = 0;
    let mut i = 0;
    while i < chars.len() {
        match skip_literal_or_comment(&chars, i) {
            Some(next) => {
                let next = next.clamp(i + 1, chars.len());
                offset += chars[i..next].iter().map(|c| c.len_utf8()).sum::<usize>();
                i = next;
            }
            None => {
                out.push((offset, chars[i]));
                offset += chars[i].len_utf8();
                i += 1;
            }
        }
    }
    out
}

/// The byte offset of the first `:` outside every bracket.
pub(super) fn find_top_level_colon(s: &str) -> Option<usize> {
    let mut depth = 0i32;
    for (i, ch) in code_chars(s) {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ':' if depth == 0 => return Some(i),
            _ => {}
        }
    }
    None
}

/// Split `s`, which follows an opening `(`, at the parenthesis that closes it.
pub(super) fn take_until_close(s: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    for (i, ch) in code_chars(s) {
        match ch {
            '(' => depth += 1,
            ')' if depth == 0 => return Some((&s[..i], &s[i + 1..])),
            ')' => depth -= 1,
            _ => {}
        }
    }
    None
}

/// The byte offset of the `)` that closes the `(` at byte offset `open`.
pub(super) fn matching_paren(s: &str, open: usize) -> Option<usize> {
    let (inner, _) = take_until_close(s.get(open + 1..)?)?;
    Some(open + 1 + inner.len())
}

/// The byte offset of the first ` as ` outside every bracket.
///
/// One inside brackets belongs to a downcast place, `(_2 as Some)`, or to a trait
/// path, `<Self as Tr>::m`, and is not the cast this looks for.
pub(super) fn find_top_level_as(s: &str) -> Option<usize> {
    let mut depth = 0i32;
    let mut prev = ' ';
    for (i, ch) in code_chars(s) {
        match ch {
            '<' | '(' | '[' | '{' => depth += 1,
            '>' if prev != '-' => depth -= 1,
            ')' | ']' | '}' => depth -= 1,
            ' ' if depth <= 0 && s[i..].starts_with(" as ") => return Some(i),
            _ => {}
        }
        prev = ch;
    }
    None
}

/// The byte offset of the `=` that separates a destination from its rvalue.
pub(super) fn find_assign_eq(s: &str) -> Option<usize> {
    let mut depth = 0i32;
    for (i, ch) in code_chars(s) {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '=' if depth == 0 && s[..i].ends_with(' ') && s[i + 1..].starts_with(' ') => {
                return Some(i);
            }
            _ => {}
        }
    }
    None
}
