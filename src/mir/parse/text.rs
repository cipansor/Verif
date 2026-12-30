//! Lexical helpers: comments, literals, balanced splitting, annotations.

/// The byte after the string, byte or character literal that starts at `at`, or `None` if
/// none does. A `'` that does not close starts a lifetime.
pub(crate) fn literal_end(s: &str, at: usize) -> Option<usize> {
    let mut rest = s[at..].char_indices();
    let (_, quote) = rest.next()?;
    let escaped = match quote {
        '"' => true,
        '\'' => rest.clone().next()?.1 == '\\',
        _ => return None,
    };
    if !escaped {
        rest.next();
        return rest.next().filter(|(_, c)| *c == '\'').map(|(i, _)| at + i + 1);
    }
    while let Some((i, c)) = rest.next() {
        match c {
            '\\' => _ = rest.next(),
            c if c == quote => return Some(at + i + 1),
            _ => {}
        }
    }
    None
}

/// The characters of `s` that are code, with their byte offsets. A bracket or a comma in a
/// literal is not one.
pub(super) fn code_chars(s: &str) -> impl Iterator<Item = (usize, char)> + '_ {
    let mut at = 0;
    std::iter::from_fn(move || {
        while let Some(end) = literal_end(s, at) {
            at = end;
        }
        let c = s[at..].chars().next()?;
        at += c.len_utf8();
        Some((at - c.len_utf8(), c))
    })
}

/// The code of `s` that is in no bracket. The `>` of a `->` closes none.
fn top_level(s: &str) -> impl Iterator<Item = (usize, char)> + '_ {
    let (mut depth, mut before) = (0i32, ' ');
    code_chars(s).filter(move |(_, c)| {
        let arrow = std::mem::replace(&mut before, *c) == '-' && *c == '>';
        match c {
            '(' | '[' | '{' | '<' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '>' if !arrow => depth -= 1,
            _ => return depth == 0,
        }
        false
    })
}

/// The parts of `s` between each `sep` that is in no bracket and no literal.
pub(crate) fn split_top_level(s: &str, sep: char) -> Vec<&str> {
    let ends = top_level(s).filter(|(_, c)| *c == sep).map(|(i, _)| i);
    let mut from = 0;
    let parts = ends.chain([s.len()]).map(|end| {
        let part = s[from..end].trim();
        from = (end + sep.len_utf8()).min(s.len());
        part
    });
    parts.filter(|p| !p.is_empty()).collect()
}

/// `name: value` at the first `:` that is no part of a `::`.
pub(super) fn split_field_name(field: &str) -> Option<(&str, &str)> {
    let b = field.as_bytes();
    let alone = |i: usize| b.get(i + 1) != Some(&b':') && (i == 0 || b[i - 1] != b':');
    let (i, _) = top_level(field).find(|(i, c)| *c == ':' && alone(*i))?;
    Some((&field[..i], &field[i + 1..]))
}

pub(super) fn unquote(s: &str) -> String {
    let t = s.trim();
    let inner = t.strip_prefix('"').and_then(|x| x.strip_suffix('"')).unwrap_or(t);
    inner.replace("\\\"", "\"").replace("\\n", "\n")
}

/// Whether `s` has a space that is not in a list of generic arguments, as an expression has
/// and the name of a constructor does not.
pub(super) fn has_top_level_space(s: &str) -> bool {
    top_level(s).any(|(_, c)| c == ' ')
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
pub(crate) fn matching_paren(s: &str, open: usize) -> Option<usize> {
    let (inner, _) = take_until_close(s.get(open + 1..)?)?;
    Some(open + 1 + inner.len())
}

/// The byte offset of the first ` as ` outside every bracket.
///
/// One inside brackets belongs to a downcast place, `(_2 as Some)`, or to a trait
/// path, `<Self as Tr>::m`, and is not the cast this looks for.
pub(super) fn find_top_level_as(s: &str) -> Option<usize> {
    top_level(s).map(|(i, _)| i).find(|i| s[*i..].starts_with(" as "))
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
