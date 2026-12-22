//! Strings, characters and comments in raw source: what is code and what is not.

/// Whether a raw string literal opens at byte `i`, returning its `#` count and the
/// offset just past the opening `"`.
///
/// A raw string is `r"…"`, `r#"…"#`, `r##"…"##`, … with an optional `b` or `c`
/// prefix (`br#"…"#`, `cr#"…"#`). Inside one a backslash is *not* an escape, so the
/// closing `"` plus `#`s is the only thing that ends it -- `r"\"` is the two bytes
/// `\` and `"`, the `"` closing the string. Reading it as an ordinary string, the
/// `\` would escape that `"`, the real end would be missed, and a following
/// `#[cfg]` would go unread -- the lost proof this reader prevents. See
/// [`attr_close_offset`].
pub(super) fn raw_string_start(bytes: &[u8], i: usize) -> Option<(usize, usize)> {
    let mut j = i;
    // An optional `b` or `c` prefix in front of the `r`.
    if matches!(bytes.get(j), Some(b'b') | Some(b'c')) {
        j += 1;
    }
    if bytes.get(j) != Some(&b'r') {
        return None;
    }
    j += 1;
    let mut hashes = 0;
    while bytes.get(j) == Some(&b'#') {
        hashes += 1;
        j += 1;
    }
    if bytes.get(j) != Some(&b'"') {
        return None;
    }
    Some((hashes, j + 1))
}

/// Whether the `'` at byte `i` opens a character literal rather than a lifetime.
///
/// A char literal holds one character (`'('`) or a backslash escape (`'\n'`,
/// `'\''`), so it opens only when a `\` follows or a closing `'` follows the next
/// character. A lifetime (`'a`, `'static`) has no closing quote and is left alone.
/// See [`attr_close_offset`].
pub(super) fn is_char_literal_start_bytes(bytes: &[u8], i: usize) -> bool {
    match bytes.get(i + 1) {
        Some(b'\\') => true,
        Some(_) => bytes.get(i + 2) == Some(&b'\''),
        None => false,
    }
}

/// The offset just past the closing `"` of an ordinary string opening at `i`.
pub(super) fn skip_string(bytes: &[u8], i: usize) -> usize {
    let mut j = i + 1;
    while j < bytes.len() {
        match bytes[j] {
            b'\\' => j += 2,
            b'"' => return j + 1,
            _ => j += 1,
        }
    }
    bytes.len()
}

/// The offset just past the closing `'` of a char literal opening at `i`.
pub(super) fn skip_char(bytes: &[u8], i: usize) -> usize {
    let mut j = i + 1;
    if bytes.get(j) == Some(&b'\\') {
        j += 1;
    }
    j += 1;
    if bytes.get(j) == Some(&b'\'') { j + 1 } else { j }
}

/// The offset just past a raw string's closing `"` + `#`s, whose opening `"` is at
/// `after_quote` and whose `#` count is `hashes`.
pub(super) fn skip_raw_string(bytes: &[u8], after_quote: usize, hashes: usize) -> usize {
    let mut j = after_quote;
    while j < bytes.len() {
        if bytes[j] == b'"' {
            let mut h = 0;
            let mut k = j + 1;
            while h < hashes && bytes.get(k) == Some(&b'#') {
                h += 1;
                k += 1;
            }
            if h == hashes {
                return k;
            }
        }
        j += 1;
    }
    bytes.len()
}

/// `text` with comments removed, respecting string and character literals.
///
/// Every scanner here -- the bracket depth, the top-level comma count, a `cfg`
/// predicate -- must agree on what is code, and a second, simpler stripper is a
/// second answer. `/* } */` is no brace, `"a//b"` is one value, and `'"'` is not
/// the start of a literal.
pub(super) fn strip_comments(text: &str) -> String {
    let mut depth = 0u32;
    strip_comments_with(text, &mut depth)
}

/// The byte offset of each char index, plus `len` at the end, so a raw-string
/// helper (which works in bytes) can be spliced into a char-indexed scan.
fn char_byte_offsets(text: &str) -> Vec<usize> {
    let mut v: Vec<usize> = text.char_indices().map(|(k, _)| k).collect();
    v.push(text.len());
    v
}

/// The lexical state that outlives one source line, for the clause reader: whether
/// the line *begins* inside a string literal, and which delimiter closes it.
///
/// The reader walks the source line by line, and a string can span lines
/// (`const OPEN: &str = r#"\n/*\n"#;`). Without this, the `/*` inside the literal
/// opened a block comment that swallowed every contract below it -- and a function
/// whose contract is never read is not refuted, it is *dropped from the check set*,
/// which reads as a clean run.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum StrOpen {
    Code,
    Plain,
    Raw(usize),
}

/// The string state at the end of `line`, given the state it began in.
pub(super) fn str_state(line: &str, mut st: StrOpen) -> StrOpen {
    let b: Vec<char> = line.chars().collect();
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        match st {
            StrOpen::Plain => {
                if c == '\\' {
                    i += 2;
                    continue;
                }
                if c == '"' {
                    st = StrOpen::Code;
                }
                i += 1;
            }
            StrOpen::Raw(hashes) => {
                if c == '"'
                    && b.len() >= i + 1 + hashes
                    && b[i + 1..i + 1 + hashes].iter().all(|&h| h == '#')
                {
                    i += 1 + hashes;
                    st = StrOpen::Code;
                } else {
                    i += 1;
                }
            }
            StrOpen::Code => {
                // A comment runs to the end of the line, so a `"` after it is text.
                if c == '/' && matches!(b.get(i + 1), Some('/') | Some('*')) {
                    return StrOpen::Code;
                }
                if c == '\'' && is_char_literal_start(&b, i) {
                    i += 1;
                    while i < b.len() {
                        if b[i] == '\\' {
                            i += 2;
                            continue;
                        }
                        let done = b[i] == '\'';
                        i += 1;
                        if done {
                            break;
                        }
                    }
                    continue;
                }
                let mut j = i;
                if matches!(c, 'b' | 'c') {
                    j += 1;
                }
                if b.get(j) == Some(&'r') {
                    let mut k = j + 1;
                    let mut hashes = 0;
                    while b.get(k) == Some(&'#') {
                        hashes += 1;
                        k += 1;
                    }
                    if b.get(k) == Some(&'"') {
                        st = StrOpen::Raw(hashes);
                        i = k + 1;
                        continue;
                    }
                }
                if c == '"' {
                    st = StrOpen::Plain;
                }
                i += 1;
            }
        }
    }
    st
}

/// Mask the block comments that open *and* close at the start of `line`, leaving
/// everything else at its own offset.
///
/// Three things depend on this being a *mask* rather than a strip, and each was a
/// finding:
///
/// * Rust nests block comments, so the run ends at the *matching* `*/`. Closing at
///   the first one left `option */ A,` for the enum cursor, which read no variant
///   there and shifted every later tag -- a contract naming `B` was checked against
///   rustc's `A` arm.
/// * The macro reader re-reads the line and looks for its first `{`; a stripped
///   line shifts nothing but a `{` left in a comment is still there, so the comment
///   had to be blanked for it to find the macro's own brace.
/// * A comment still open at the end of the line is returned unchanged, for the
///   caller's block-comment state machine.
pub(super) fn mask_leading_comments(line: &str) -> std::borrow::Cow<'_, str> {
    let b = line.as_bytes();
    let mut i = 0;
    let mut end = 0usize;
    loop {
        while i < b.len() && b[i].is_ascii_whitespace() {
            i += 1;
        }
        if b.get(i) != Some(&b'/') || b.get(i + 1) != Some(&b'*') {
            break;
        }
        i += 2;
        let mut depth = 1u32;
        while i < b.len() && depth > 0 {
            if b[i] == b'/' && b.get(i + 1) == Some(&b'*') {
                depth += 1;
                i += 2;
            } else if b[i] == b'*' && b.get(i + 1) == Some(&b'/') {
                depth -= 1;
                i += 2;
            } else {
                i += 1;
            }
        }
        if depth > 0 {
            // Still open: the caller's state machine owns the rest of it.
            return std::borrow::Cow::Borrowed(line);
        }
        end = i;
    }
    if end == 0 {
        return std::borrow::Cow::Borrowed(line);
    }
    std::borrow::Cow::Owned(mask_prefix(line, end))
}

/// Blank `line[..end]`, one space per char, so the result keeps its offsets.
fn mask_prefix(line: &str, end: usize) -> String {
    let mut out = String::with_capacity(line.len());
    for (idx, ch) in line.char_indices() {
        if idx < end {
            out.push(' ');
        } else {
            out.push(ch);
        }
    }
    out
}

/// Mask a block comment that is already open at the start of `line`, through its
/// *matching* `*/`. `None` means the comment runs past the end of the line.
///
/// The closing line carries code as well as the closer (`*/ const TEMPLATE: &str =
/// "`), and that code can open a multi-line string. Discarding the whole line lost
/// the opener, so the string's *closing* quote read as an opener and every later
/// contract vanished -- a dropped contract is a function that silently leaves the
/// check set, not a refusal.
pub(super) fn mask_open_comment(line: &str) -> Option<String> {
    let b = line.as_bytes();
    let mut i = 0;
    let mut depth = 1u32;
    while i < b.len() {
        if b[i] == b'/' && b.get(i + 1) == Some(&b'*') {
            depth += 1;
            i += 2;
        } else if b[i] == b'*' && b.get(i + 1) == Some(&b'/') {
            depth -= 1;
            i += 2;
            if depth == 0 {
                return Some(mask_prefix(line, i));
            }
        } else {
            i += 1;
        }
    }
    None
}

/// [`strip_comments`]'s *masking* sibling: comment characters become spaces, so the
/// result has the same length and the same columns, and a brace or a header inside a
/// comment is not code.
///
/// The pre-passes that track scope and crate-level items read source lines and count
/// braces; deleting a comment would shift every column after it, and the `impl`
/// locations those passes record are columns.
pub(super) fn comment_mask(text: &str, depth: &mut u32) -> String {
    let b: Vec<char> = text.chars().collect();
    let bytes: Vec<u8> = text.bytes().collect();
    // The raw-string helpers index *bytes*; this scan indexes chars, so every splice
    // goes through the char's byte offset -- a non-ASCII raw string otherwise copied
    // extra source, and a comment after it stayed unmasked.
    let offsets = char_byte_offsets(text);
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        if *depth > 0 {
            if c == '/' && b.get(i + 1) == Some(&'*') {
                *depth += 1;
                out.push_str("  ");
                i += 2;
                continue;
            }
            if c == '*' && b.get(i + 1) == Some(&'/') {
                *depth -= 1;
                out.push_str("  ");
                i += 2;
                continue;
            }
            out.push(' ');
            i += 1;
            continue;
        }
        if matches!(c, 'r' | 'b' | 'c') {
            if let Some((hashes, after)) = raw_string_start(&bytes, offsets[i]) {
                let end = skip_raw_string(&bytes, after, hashes).min(bytes.len());
                if end > offsets[i] {
                    let copy = &text[offsets[i]..end];
                    out.push_str(copy);
                    i += copy.chars().count();
                    continue;
                }
            }
        }
        // A character literal is not a string: `'"'` must not open one, or the
        // comment after it stays unmasked and its braces count as code. A lifetime
        // (`'a`) is not a char literal, so it is left alone.
        if c == '\'' && is_char_literal_start(&b, i) {
            out.push(c);
            i += 1;
            while i < b.len() {
                if b[i] == '\\' {
                    out.push(b[i]);
                    if i + 1 < b.len() {
                        out.push(b[i + 1]);
                    }
                    i += 2;
                    continue;
                }
                out.push(b[i]);
                i += 1;
                if i > 0 && b[i - 1] == '\'' {
                    break;
                }
            }
            continue;
        }
        if c == '"' {
            out.push(c);
            i += 1;
            while i < b.len() {
                if b[i] == '\\' {
                    out.push(b[i]);
                    if i + 1 < b.len() {
                        out.push(b[i + 1]);
                    }
                    i += 2;
                    continue;
                }
                out.push(b[i]);
                i += 1;
                if i > 0 && b[i - 1] == '"' {
                    break;
                }
            }
            continue;
        }
        if c == '/' && b.get(i + 1) == Some(&'/') {
            while i < b.len() {
                out.push(' ');
                i += 1;
            }
            continue;
        }
        if c == '/' && b.get(i + 1) == Some(&'*') {
            *depth = 1;
            out.push_str("  ");
            i += 2;
            while i + 1 < b.len() && *depth > 0 {
                if b[i] == '/' && b[i + 1] == '*' {
                    *depth += 1;
                    out.push_str("  ");
                    i += 2;
                    continue;
                }
                if b[i] == '*' && b[i + 1] == '/' {
                    *depth -= 1;
                    out.push_str("  ");
                    i += 2;
                    continue;
                }
                out.push(' ');
                i += 1;
            }
            continue;
        }
        out.push(c);
        i += 1;
    }
    out
}

/// [`strip_comments`], carrying an open block comment's depth across calls.
///
/// The enum reader works one source line at a time, and a block comment can open
/// after a variant's attribute and close on a later line. A per-line stripper
/// cannot see that, so the continuation text read as code and `enum_variant` took
/// its first word as a phantom variant -- which numbered the real variants one
/// higher than rustc did, so a contract naming `B` was checked against `C`'s arm.
pub(super) fn strip_comments_with(text: &str, depth: &mut u32) -> String {
    let b: Vec<char> = text.chars().collect();
    let bytes: Vec<u8> = text.bytes().collect();
    // The raw-string helpers index *bytes*; this scan indexes chars, so every splice
    // goes through the char's byte offset -- a non-ASCII raw string otherwise copied
    // extra source, and a comment after it stayed unmasked.
    let offsets = char_byte_offsets(text);
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        if *depth > 0 {
            if c == '/' && b.get(i + 1) == Some(&'*') {
                *depth += 1;
                i += 2;
                continue;
            }
            if c == '*' && b.get(i + 1) == Some(&'/') {
                *depth -= 1;
                i += 2;
                continue;
            }
            i += 1;
            continue;
        }
        // A raw string (`r"…"`, `r#"…"#`) is not a string with a quote in it: its
        // contents are copied verbatim, so `r#"a "//" b"#` keeps its markers.
        if matches!(c, 'r' | 'b' | 'c') {
            if let Some((hashes, after)) = raw_string_start(&bytes, offsets[i]) {
                let end = skip_raw_string(&bytes, after, hashes).min(bytes.len());
                if end > offsets[i] {
                    let copy = &text[offsets[i]..end];
                    out.push_str(copy);
                    i += copy.chars().count();
                    continue;
                }
            }
        }
        // A character literal is not a string: `'"'` must not open one, or the
        // comment after it stays unmasked and its braces count as code. A lifetime
        // (`'a`) is not a char literal, so it is left alone.
        if c == '\'' && is_char_literal_start(&b, i) {
            out.push(c);
            i += 1;
            while i < b.len() {
                if b[i] == '\\' {
                    out.push(b[i]);
                    if i + 1 < b.len() {
                        out.push(b[i + 1]);
                    }
                    i += 2;
                    continue;
                }
                out.push(b[i]);
                i += 1;
                if i > 0 && b[i - 1] == '\'' {
                    break;
                }
            }
            continue;
        }
        if c == '"' {
            out.push(c);
            i += 1;
            while i < b.len() {
                if b[i] == '\\' {
                    out.push(b[i]);
                    if i + 1 < b.len() {
                        out.push(b[i + 1]);
                    }
                    i += 2;
                    continue;
                }
                out.push(b[i]);
                i += 1;
                if b[i - 1] == '"' {
                    break;
                }
            }
            continue;
        }
        // A char literal (`'('`, `'\''`) but not a lifetime (`'a`).
        if c == '\'' && i + 2 < b.len() && (b[i + 1] == '\\' || b[i + 2] == '\'') {
            out.push(c);
            i += 1;
            while i < b.len() {
                if b[i] == '\\' {
                    out.push(b[i]);
                    if i + 1 < b.len() {
                        out.push(b[i + 1]);
                    }
                    i += 2;
                    continue;
                }
                out.push(b[i]);
                i += 1;
                if b[i - 1] == '\'' {
                    break;
                }
            }
            continue;
        }
        if c == '/' && b.get(i + 1) == Some(&'/') {
            break;
        }
        if c == '/' && b.get(i + 1) == Some(&'*') {
            // Rust nests block comments, so only the *outermost* closer ends one:
            // `/* /* */ ) */` keeps the `)` inside the comment, and ending at the
            // inner closer let that parenthesis close a declaration early.
            *depth = 1;
            i += 2;
            while i + 1 < b.len() && *depth > 0 {
                if b[i] == '/' && b[i + 1] == '*' {
                    *depth += 1;
                    i += 2;
                    continue;
                }
                if b[i] == '*' && b[i + 1] == '/' {
                    *depth -= 1;
                    i += 2;
                    continue;
                }
                i += 1;
            }
            out.push(' ');
            continue;
        }
        out.push(c);
        i += 1;
    }
    out
}

/// How many commas `text` has outside brackets, strings and a trailing one.
///
/// Two variants on one line (`A, B,`) are read as one declaration by
/// `enum_variant`, so the second is silently omitted and every later tag shifts.
/// The reader refuses a layout when this is non-zero. A comment is not code, so a
/// `}` inside one must not close a brace: `Token { /* } */ pos: u8, len: u8 }` is
/// one declaration with one field separator.
pub(super) fn top_level_commas(text: &str) -> usize {
    let masked = strip_comments(text);
    let masked = masked.trim();
    let masked = masked.strip_suffix(',').unwrap_or(masked);
    let mut depth = 0i32;
    let mut in_str = false;
    let mut count = 0;
    let mut chars = masked.chars();
    while let Some(c) = chars.next() {
        if in_str {
            if c == '\\' {
                chars.next();
            } else if c == '"' {
                in_str = false;
            }
            continue;
        }
        match c {
            '"' => in_str = true,
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => count += 1,
            _ => {}
        }
    }
    count
}

/// Replace each `mod name;` line with an inline `mod name { <file contents> }`.
///
/// A `#[path = "…"]` attribute on the line above (or on the same line as) the `mod`
/// names the file directly; the attribute is dropped, because `#[path]` is only valid
/// on an out-of-line `mod`, so leaving it above an inlined `mod name { … }` would be a
/// compile error. A `#[path]` whose file cannot be read leaves a bare `mod name;` (its
/// functions are then reported `missing`, which is visible), never a silently empty
/// module. A `mod child;` *inside* an inline `mod parent { … }` is not inlined here (the
/// scanner is line-based, not brace-aware) and is left as `mod child;` -- also a visible
/// `missing`; see `ROADMAP.md`.
/// The net brace depth change of one line, with strings and comments masked so a `{`
/// or `}` inside them does not miscount. `in_block` carries an open `/* */` across lines.
/// Char literals are not tracked: a `{`/`}` inside one is rare and would only shift the
/// inliner's file-scope heuristic, never a verdict on a body that parses.
/// The net brace depth change of a *masked* code line (see [`code_of_line`]): strings and
/// comments are already spaces, so only real code braces are counted.
pub(super) fn brace_delta_code(code: &str) -> i32 {
    code.bytes().fold(0, |d, c| match c {
        b'{' => d + 1,
        b'}' => d - 1,
        _ => d,
    })
}

/// The carried lexer state for [`code_of_line`]: block-comment depth and the open literal.
#[derive(Clone, Copy)]
pub(super) struct Lex {
    pub(super) block: i32,
    pub(super) lit: Lit,
}

#[derive(Clone, Copy)]
pub(super) enum Lit {
    None,
    Str,
    Chr,
    Raw(usize),
}

/// The code part of a line, for declaration search and brace counting: line and block
/// comments are removed and **literal contents are masked to spaces**, so a `{` or a
/// `fn bad(` inside a string cannot contribute a brace or a fake signature. The `Lex`
/// state is carried across lines (nested block comments, multiline literals). Masking
/// keeps one space per char, so an offset into the result is the same offset in the
/// original for the code spans, and the real signature is read back from that offset.
pub(super) fn code_of_line(line: &str, lex: &mut Lex) -> String {
    let chars: Vec<char> = line.chars().collect();
    let mut out = String::with_capacity(line.len());
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if lex.block > 0 {
            if c == '/' && chars.get(i + 1) == Some(&'*') {
                lex.block += 1;
                i += 2;
            } else if c == '*' && chars.get(i + 1) == Some(&'/') {
                lex.block -= 1;
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        match lex.lit {
            Lit::Str => {
                out.push(' ');
                if c == '\\' {
                    if chars.get(i + 1).is_some() {
                        out.push(' ');
                        i += 2;
                        continue;
                    }
                } else if c == '"' {
                    lex.lit = Lit::None;
                }
                i += 1;
                continue;
            }
            Lit::Chr => {
                out.push(' ');
                if c == '\\' {
                    if chars.get(i + 1).is_some() {
                        out.push(' ');
                        i += 2;
                        continue;
                    }
                } else if c == '\'' {
                    lex.lit = Lit::None;
                }
                i += 1;
                continue;
            }
            Lit::Raw(n) => {
                out.push(' ');
                if c == '"' && (1..=n).all(|k| chars.get(i + k) == Some(&'#')) {
                    for _ in 0..n {
                        out.push(' ');
                    }
                    i += n + 1;
                    lex.lit = Lit::None;
                    continue;
                }
                i += 1;
                continue;
            }
            Lit::None => {}
        }
        if c == '/' && chars.get(i + 1) == Some(&'/') {
            break;
        }
        if c == '/' && chars.get(i + 1) == Some(&'*') {
            lex.block = 1;
            i += 2;
            continue;
        }
        // A raw string `r#*"..."#*` (or `br#*"..."#*`), which may span lines.
        let raw_from = if c == 'r' {
            Some(i + 1)
        } else if c == 'b' && chars.get(i + 1) == Some(&'r') {
            Some(i + 2)
        } else {
            None
        };
        if let Some(from) = raw_from {
            let mut h = from;
            while chars.get(h) == Some(&'#') {
                h += 1;
            }
            if chars.get(h) == Some(&'"') {
                for _ in i..=h {
                    out.push(' ');
                }
                lex.lit = Lit::Raw(h - from);
                i = h + 1;
                continue;
            }
        }
        if c == 'b' && chars.get(i + 1) == Some(&'"') {
            out.push(' ');
            out.push(' ');
            lex.lit = Lit::Str;
            i += 2;
            continue;
        }
        if c == '"' {
            lex.lit = Lit::Str;
            out.push(' ');
            i += 1;
            continue;
        }
        if c == '\'' && is_char_literal_start(&chars, i) {
            lex.lit = Lit::Chr;
            out.push(' ');
            i += 1;
            continue;
        }
        out.push(c);
        i += 1;
    }
    out
}

/// Is the `'` at `i` the start of a char literal (`'x'`, `'\n'`) rather than a lifetime
/// (`'a`, `'static`)? A lifetime has no closing `'` a couple of chars on.
fn is_char_literal_start(chars: &[char], i: usize) -> bool {
    match chars.get(i + 1) {
        Some('\\') => true,
        Some(_) => chars.get(i + 2) == Some(&'\''),
        None => false,
    }
}

/// The net `{` minus `}` count of a `code_of_line`-masked line.
///
/// `code_of_line` has already replaced string/char literal contents and comments with
/// spaces, so every `{`/`}` left in `code` is structural and a direct count is correct.
/// Re-interpreting quotes here is not: a lifetime (`&'static str`) has an apostrophe that
/// a quote scanner mistakes for a char literal's opening delimiter, masking the `{` after
/// it -- which mis-counted the depth and let a same-named function in the wrong scope
/// supply the signature (a panic replay with the wrong arguments).
pub(super) fn count_braces(code: &str) -> i32 {
    let mut d = 0i32;
    for c in code.chars() {
        match c {
            '{' => d += 1,
            '}' => d -= 1,
            _ => {}
        }
    }
    d
}

/// Drop a trailing `// …` line comment, respecting string and char literals.
///
/// The enum reader is handed one trimmed source line at a time, and a comment on
/// that line is not part of the variant. A `//` inside a string or character
/// literal is not a comment, so the scan tracks those; a variant line has no such
/// literal in practice, but the scan keeps the rule true by construction rather
/// than by luck.
pub(super) fn strip_line_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    let mut i = 0;
    let mut in_str = false;
    let mut in_char = false;
    while i < bytes.len() {
        let c = bytes[i];
        if in_str {
            if c == b'\\' {
                i += 2;
                continue;
            }
            if c == b'"' {
                in_str = false;
            }
        } else if in_char {
            if c == b'\\' {
                i += 2;
                continue;
            }
            if c == b'\'' {
                in_char = false;
            }
        } else if c == b'"' {
            in_str = true;
        } else if c == b'\'' {
            in_char = true;
        } else if c == b'/' && bytes.get(i + 1) == Some(&b'/') {
            return &line[..i];
        }
        i += 1;
    }
    line
}
