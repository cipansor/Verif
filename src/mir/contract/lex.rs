//! Tokens of a contract clause.

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Tok {
    /// A name or a `::` path.
    Name(String),
    /// An integer literal and its type suffix.
    Num(u128, Option<String>),
    /// A literal with a point, an exponent or the suffix of a floating point type: the number
    /// as it is written, and the suffix.
    Float(String, Option<String>),
    Char(char),
    Str(String),
    /// `b'a'`
    Byte(u8),
    /// `b"abc"`
    Bytes(Vec<u8>),
    Op(&'static str),
}

impl std::fmt::Display for Tok {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Tok::Name(n) => write!(f, "{n}"),
            Tok::Num(k, suffix) => write!(f, "{k}{}", suffix.as_deref().unwrap_or("")),
            Tok::Float(x, suffix) => write!(f, "{x}{}", suffix.as_deref().unwrap_or("")),
            Tok::Char(c) => write!(f, "{c:?}"),
            Tok::Str(s) => write!(f, "{s:?}"),
            Tok::Byte(b) => write!(f, "b'{}'", b.escape_ascii()),
            Tok::Bytes(b) => write!(f, "b\"{}\"", b.escape_ascii()),
            Tok::Op(o) => write!(f, "{o}"),
        }
    }
}

/// Longest first, so `<<` is not read as two `<`.
const OPS: [&str; 33] = [
    "..=", "<<", ">>", "<=", ">=", "==", "!=", "=>", "&&", "||", "..", "+", "-", "*", "/", "%",
    "&", "|", "^", "<", ">", "!", "(", ")", "[", "]", "{", "}", ".", ",", ";", ":", "@",
];

fn is_name_start(c: char) -> bool {
    c == '_' || c.is_alphabetic()
}

fn is_name(c: char) -> bool {
    c == '_' || c.is_alphanumeric()
}

pub(super) fn tokens(text: &str) -> Result<Vec<Tok>, String> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        if c.is_whitespace() {
            rest = &rest[c.len_utf8()..];
        } else if rest.starts_with("//") {
            rest = rest.find('\n').map_or("", |i| &rest[i..]);
        } else if rest.starts_with("/*") {
            rest = &rest[comment_end(rest).ok_or("a comment is not closed")?..];
        } else if c.is_ascii_digit() {
            // `x.0.1` is a field of a field.
            let field = out.last() == Some(&Tok::Op("."));
            if let Some((float, end)) = float(rest).filter(|_| !field) {
                out.push(float);
                rest = &rest[end..];
                continue;
            }
            let end = rest.find(|c| !is_name(c)).unwrap_or(rest.len());
            out.push(number(&rest[..end])?);
            rest = &rest[end..];
        } else if let Some(inside) = rest.strip_prefix("b'") {
            let byte = byte(inside).filter(|(_, len)| inside[*len..].starts_with('\''));
            let byte = byte.filter(|_| !inside.starts_with('\''));
            let (b, len) = byte.ok_or("a byte literal cannot be read")?;
            out.push(Tok::Byte(b));
            rest = &inside[len + 1..];
        } else if let Some(mut inside) = rest.strip_prefix("b\"") {
            let mut bytes = Vec::new();
            while !inside.starts_with('"') {
                let (b, len) = byte(inside).ok_or("a byte string cannot be read")?;
                bytes.push(b);
                inside = &inside[len..];
            }
            out.push(Tok::Bytes(bytes));
            rest = &inside[1..];
        } else if is_name_start(c) {
            let mut end = 0;
            loop {
                end += rest[end..].find(|c| !is_name(c)).unwrap_or(rest.len() - end);
                match rest[end..].strip_prefix("::").and_then(|r| r.chars().next()) {
                    Some(c) if is_name_start(c) => end += 2,
                    _ => break,
                }
            }
            out.push(Tok::Name(rest[..end].to_string()));
            rest = &rest[end..];
        } else if c == '\'' {
            let (c, len) = char_literal(rest).ok_or("a character literal cannot be read")?;
            out.push(Tok::Char(c));
            rest = &rest[len..];
        } else if c == '"' {
            let (s, len) = string_literal(rest).ok_or("a string literal cannot be read")?;
            out.push(Tok::Str(s));
            rest = &rest[len..];
        } else {
            let op = OPS.iter().find(|o| rest.starts_with(**o));
            let op = op.ok_or_else(|| match c {
                '$' => "unexpected character `$`: a macro replaces nothing in documentation, and \
                        what is said there is said by `spec! { … }`"
                    .to_string(),
                c => format!("unexpected character `{c}`"),
            })?;
            out.push(Tok::Op(op));
            rest = &rest[op.len()..];
        }
    }
    Ok(out)
}

fn comment_end(s: &str) -> Option<usize> {
    let mut depth = 0;
    let mut i = 0;
    while i < s.len() {
        if s[i..].starts_with("/*") {
            depth += 1;
            i += 2;
        } else if s[i..].starts_with("*/") {
            depth -= 1;
            i += 2;
            if depth == 0 {
                return Some(i);
            }
        } else {
            i += s[i..].chars().next()?.len_utf8();
        }
    }
    None
}

/// The floating point literal at the start of `s`, such as `1.5`, `2e-3` or `1f32`, and its
/// length.
fn float(s: &str) -> Option<(Tok, usize)> {
    let digits = |at: usize| {
        let end = s[at..].find(|c: char| c != '_' && !c.is_ascii_digit());
        end.map_or(s.len(), |end| at + end)
    };
    let mut end = digits(0);
    let whole = end;
    if let Some(after) = s[end..].strip_prefix('.') {
        // `1..2` is a range, and `1.max(2)` calls a method.
        match after.chars().next() {
            Some(c) if c == '.' || is_name_start(c) => {}
            _ => end = digits(end + 1),
        }
    }
    if s[end..].starts_with(['e', 'E']) {
        let sign = usize::from(s[end + 1..].starts_with(['+', '-']));
        let from = end + 1 + sign;
        let to = digits(from);
        if s[from..to].contains(|c: char| c.is_ascii_digit()) {
            end = to;
        }
    }
    let name = s[end..].find(|c| !is_name(c)).unwrap_or(s.len() - end);
    let suffix = Some(&s[end..end + name]).filter(|n| !n.is_empty());
    let named = suffix.is_none_or(|n| matches!(n, "f32" | "f64"));
    let is_one = named && (end > whole || suffix.is_some());
    let text = s[..end].replace('_', "");
    is_one.then(|| (Tok::Float(text, suffix.map(String::from)), end + name))
}

/// Read a literal such as `255`, `0xFF_u8` or `1_000`.
fn number(s: &str) -> Result<Tok, String> {
    let bad = || format!("`{s}` is a numeric literal that is not an exact integer");
    let (radix, body) = match s.get(..2) {
        Some("0x") => (16, &s[2..]),
        Some("0o") => (8, &s[2..]),
        Some("0b") => (2, &s[2..]),
        _ => (10, s),
    };
    // A hex literal's digits run into its suffix, and no suffix starts with one.
    let end = body.find(|c: char| c != '_' && !c.is_digit(radix)).unwrap_or(body.len());
    let digits: String = body[..end].chars().filter(|c| *c != '_').collect();
    let value = u128::from_str_radix(&digits, radix).map_err(|_| bad())?;
    let suffix = &body[end..];
    let known = ["u8", "u16", "u32", "u64", "u128", "usize"];
    let signed = ["i8", "i16", "i32", "i64", "i128", "isize"];
    if suffix.is_empty() {
        return Ok(Tok::Num(value, None));
    }
    if !known.contains(&suffix) && !signed.contains(&suffix) {
        return Err(bad());
    }
    Ok(Tok::Num(value, Some(suffix.to_string())))
}

/// The character a literal at the start of `s` spells, and the literal's length.
fn char_literal(s: &str) -> Option<(char, usize)> {
    let (c, len) = character(s.strip_prefix('\'').filter(|r| !r.starts_with('\''))?)?;
    s[1 + len..].starts_with('\'').then_some((c, len + 2))
}

/// What a string literal at the start of `s` spells, and the literal's length.
fn string_literal(s: &str) -> Option<(String, usize)> {
    let mut out = String::new();
    let mut at = 1;
    while !s[at..].starts_with('"') {
        let (c, len) = character(&s[at..])?;
        out.push(c);
        at += len;
    }
    Some((out, at + 1))
}

/// The byte at the start of the inside of a byte literal, and how much of the text it is.
fn byte(s: &str) -> Option<(u8, usize)> {
    if let Some(digits) = s.strip_prefix("\\x") {
        let digits = digits.get(..2).filter(|d| d.chars().all(|c| c.is_ascii_hexdigit()))?;
        return Some((u8::from_str_radix(digits, 16).ok()?, 4));
    }
    let (c, len) = character(s).filter(|_| !s.starts_with("\\u"))?;
    Some((u8::try_from(c).ok().filter(u8::is_ascii)?, len))
}

/// The character at the start of the inside of a literal, and how much of the text it is.
fn character(s: &str) -> Option<(char, usize)> {
    let mut chars = s.char_indices();
    let (_, first) = chars.next()?;
    if first != '\\' {
        return Some((first, first.len_utf8()));
    }
    let c = match chars.next()?.1 {
        'n' => '\n',
        'r' => '\r',
        't' => '\t',
        '0' => '\0',
        '\\' => '\\',
        '\'' => '\'',
        '"' => '"',
        'x' => {
            let digits: String = chars.by_ref().take(2).map(|(_, c)| c).collect();
            let code = u8::from_str_radix(&digits, 16).ok().filter(u8::is_ascii)?;
            (digits.len() == 2).then_some(char::from(code))?
        }
        'u' => {
            (chars.next()?.1 == '{').then_some(())?;
            let digits = chars.by_ref().map(|(_, c)| c).take_while(|c| *c != '}');
            let digits: String = digits.filter(|c| *c != '_').collect();
            char::from_u32(u32::from_str_radix(&digits, 16).ok()?)?
        }
        _ => return None,
    };
    Some((c, chars.next().map_or(s.len(), |(i, _)| i)))
}
