//! Rust source as tokens.
//!
//! Everything this crate reads out of a source file is read from here, so a brace in a
//! string, a `//` in a raw string or a `fn` in a comment is what it is and nothing
//! else. The lexer is Rust's own at the level of detail the item reader needs: it does
//! not split a number into its parts, and it joins only `::`, `->` and `=>`.

/// Where a token starts, counted the way rustc prints a location: from one, a column
/// per character.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Pos {
    pub line: usize,
    pub col: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind {
    /// A name or a keyword. A raw one (`r#type`) has its prefix in the text.
    Ident,
    Lifetime,
    /// A number, a character or a string.
    Literal,
    /// `(`, `[` or `{`
    Open,
    /// `)`, `]` or `}`
    Close,
    Punct,
    /// `/// …` or `/** … */`: documentation of what follows.
    Doc,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Token<'s> {
    pub(super) kind: Kind,
    pub(super) text: &'s str,
    pub(super) at: Pos,
    /// The file it is in, by its number in the crate.
    pub(super) file: usize,
    /// The byte offset it starts at.
    pub(super) start: usize,
    /// The part of a macro's input that it came with, when a macro was handed that as one
    /// thing: what `$e:expr` stands for is an expression, and no longer its tokens.
    pub(super) part: Option<Part>,
}

impl Token<'_> {
    pub(super) fn end(&self) -> usize {
        self.start + self.text.len()
    }
}

/// See [`Token::part`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Part {
    pub(super) id: usize,
    pub(super) kind: Fragment,
}

/// What a macro asks for with `$x:ident`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Fragment {
    Ident,
    Lifetime,
    Literal,
    Tt,
    Ty,
    Path,
    Expr,
    Block,
    Item,
    Vis,
    Meta,
    /// One that is not read here.
    Other,
}

/// A file's tokens, with every bracket matched.
#[derive(Debug)]
pub(super) struct Tokens<'s> {
    pub(super) list: Vec<Token<'s>>,
    /// For the token at each index, the index of the bracket that closes it. A token
    /// that opens nothing is its own.
    close: Vec<usize>,
}

impl<'s> Tokens<'s> {
    /// Read some text. `Err` says what could not be read, and where.
    pub(super) fn read(text: &'s str) -> Result<Tokens<'s>, String> {
        Self::of_file(text, 0)
    }

    /// Read a whole file of the crate.
    pub(super) fn of_file(text: &'s str, file: usize) -> Result<Tokens<'s>, String> {
        let mut list = Lexer::new(text).run()?;
        list.iter_mut().for_each(|t| t.file = file);
        Self::of(list)
    }

    /// Match the brackets of some tokens.
    pub(super) fn of(list: Vec<Token<'s>>) -> Result<Tokens<'s>, String> {
        let mut close: Vec<usize> = (0..list.len()).collect();
        let mut open: Vec<usize> = Vec::new();
        for (i, t) in list.iter().enumerate() {
            match t.kind {
                Kind::Open => open.push(i),
                Kind::Close => {
                    let o = open.pop().filter(|o| {
                        matches!((list[*o].text, t.text), ("(", ")") | ("[", "]") | ("{", "}"))
                    });
                    let o =
                        o.ok_or_else(|| format!("line {}: unmatched `{}`", t.at.line, t.text))?;
                    close[o] = i;
                }
                _ => {}
            }
        }
        match open.last() {
            Some(&o) => {
                Err(format!("line {}: `{}` is never closed", list[o].at.line, list[o].text))
            }
            None => Ok(Tokens { list, close }),
        }
    }

    /// The bracket that closes the one at `i`.
    ///
    /// This and the rest take any index. A file need not be Rust to be read, and one that
    /// ends in the middle of an item is the compiler's to complain about.
    pub(super) fn close(&self, i: usize) -> usize {
        self.close.get(i).copied().unwrap_or(i)
    }

    /// The index after the token or bracketed group at `i`.
    pub(super) fn after(&self, i: usize) -> usize {
        self.close(i) + 1
    }

    /// The text of the token at `i`, empty past the end.
    pub(super) fn text(&self, i: usize) -> &'s str {
        self.list.get(i).map_or("", |t| t.text)
    }

    pub(super) fn kind(&self, i: usize) -> Option<Kind> {
        self.list.get(i).map(|t| t.kind)
    }

    pub(super) fn at(&self, i: usize) -> Pos {
        self.list.get(i).or(self.list.last()).map(|t| t.at).unwrap_or_default()
    }

    /// The file that the token at `i` is in.
    pub(super) fn file(&self, i: usize) -> usize {
        self.list.get(i).or(self.list.last()).map(|t| t.file).unwrap_or_default()
    }

    /// The name at `i`, without a raw one's prefix, or `None` for any other token.
    pub(super) fn ident(&self, i: usize) -> Option<&'s str> {
        let t = self.list.get(i).filter(|t| t.kind == Kind::Ident)?;
        Some(plain(t.text))
    }

    /// The tokens of a range as one line of source, with the comments gone and a space
    /// wherever the source had room between two tokens.
    pub(super) fn source(&self, from: usize, to: usize) -> String {
        let mut out = String::new();
        let mut end = None;
        let to = to.min(self.list.len());
        for t in &self.list[from.min(to)..to] {
            if t.kind == Kind::Doc {
                continue;
            }
            if end.is_some_and(|e| e != t.start) {
                out.push(' ');
            }
            out.push_str(t.text);
            end = Some(t.end());
        }
        out
    }

    /// Split a range at each `sep` outside every bracket. `<…>` counts as one when the
    /// range holds types.
    pub(super) fn split(
        &self,
        from: usize,
        to: usize,
        sep: &str,
        types: bool,
    ) -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        let mut start = from;
        let mut angles = 0usize;
        let mut i = from;
        while i < to {
            match self.text(i) {
                "<" if types => angles += 1,
                ">" if types => angles = angles.saturating_sub(1),
                t if t == sep && angles == 0 && self.kind(i) == Some(Kind::Punct) => {
                    out.push((start, i));
                    start = i + 1;
                }
                _ => {}
            }
            i = self.after(i);
        }
        if start < to {
            out.push((start, to));
        }
        out
    }

    /// The first `what` in a range outside every bracket and outside `<…>`.
    pub(super) fn find(&self, from: usize, to: usize, what: &str) -> Option<usize> {
        let mut angles = 0usize;
        let mut i = from;
        while i < to {
            match self.text(i) {
                t if t == what && angles == 0 => return Some(i),
                "<" => angles += 1,
                ">" => angles = angles.saturating_sub(1),
                _ => {}
            }
            i = self.after(i);
        }
        None
    }

    /// The index after a `<…>` that opens at `i`.
    pub(super) fn after_angles(&self, i: usize, end: usize) -> usize {
        let mut depth = 0usize;
        let mut j = i;
        while j < end {
            match self.text(j) {
                "<" => depth += 1,
                ">" => {
                    depth -= 1;
                    if depth == 0 {
                        return j + 1;
                    }
                }
                _ => {}
            }
            j = self.after(j);
        }
        end
    }
}

/// A name without the prefix a raw one has.
pub(crate) fn plain(name: &str) -> &str {
    name.strip_prefix("r#").unwrap_or(name)
}

struct Lexer<'s> {
    text: &'s str,
    at: usize,
    pos: Pos,
    out: Vec<Token<'s>>,
}

impl<'s> Lexer<'s> {
    fn new(text: &'s str) -> Self {
        let mut l = Lexer { text, at: 0, pos: Pos { line: 1, col: 1 }, out: Vec::new() };
        // rustc takes a byte order mark off before it counts anything.
        if text.starts_with('\u{feff}') {
            l.at = '\u{feff}'.len_utf8();
        }
        if l.rest().starts_with("#!") && !l.rest()[2..].trim_start().starts_with('[') {
            l.take_while(|c| c != '\n');
        }
        l
    }

    fn rest(&self) -> &'s str {
        &self.text[self.at..]
    }

    fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.at += c.len_utf8();
        match c {
            '\n' => self.pos = Pos { line: self.pos.line + 1, col: 1 },
            _ => self.pos.col += 1,
        }
        Some(c)
    }

    fn take(&mut self, n: usize) {
        for _ in 0..n {
            self.bump();
        }
    }

    fn take_while(&mut self, ok: impl Fn(char) -> bool) {
        while self.peek().is_some_and(&ok) {
            self.bump();
        }
    }

    fn run(mut self) -> Result<Vec<Token<'s>>, String> {
        while let Some(c) = self.peek() {
            if c.is_whitespace() {
                self.bump();
                continue;
            }
            let (start, at) = (self.at, self.pos);
            let Some(kind) = self.token(c).map_err(|e| format!("line {}: {e}", at.line))? else {
                continue;
            };
            let text = &self.text[start..self.at];
            self.out.push(Token { kind, text, at, file: 0, start, part: None });
        }
        Ok(self.out)
    }

    /// Read one token. `None` is a comment that documents nothing.
    fn token(&mut self, c: char) -> Result<Option<Kind>, String> {
        let rest = self.rest();
        if rest.starts_with("//") {
            let doc = rest.starts_with("///") && !rest.starts_with("////");
            self.take_while(|c| c != '\n');
            return Ok(doc.then_some(Kind::Doc));
        }
        if rest.starts_with("/*") {
            let doc =
                rest.starts_with("/**") && !rest.starts_with("/***") && !rest.starts_with("/**/");
            self.block_comment()?;
            return Ok(doc.then_some(Kind::Doc));
        }
        if let Some(hashes) = raw_string(rest) {
            self.raw_string(hashes)?;
            return Ok(Some(Kind::Literal));
        }
        for (prefix, quote) in [("b'", '\''), ("b\"", '"'), ("c\"", '"')] {
            if rest.starts_with(prefix) {
                self.bump();
                self.quoted(quote)?;
                return Ok(Some(Kind::Literal));
            }
        }
        let word = |c: char| c.is_alphanumeric() || c == '_';
        Ok(Some(match c {
            '"' => {
                self.quoted('"')?;
                Kind::Literal
            }
            '\'' => {
                let mut ahead = rest.chars().skip(1);
                match (ahead.next(), ahead.next()) {
                    (Some('\\'), _) | (Some(_), Some('\'')) => {
                        self.quoted('\'')?;
                        Kind::Literal
                    }
                    _ => {
                        self.bump();
                        self.take_while(word);
                        Kind::Lifetime
                    }
                }
            }
            c if c.is_ascii_digit() => {
                self.number();
                Kind::Literal
            }
            c if word(c) => {
                if rest.starts_with("r#") {
                    self.take(2);
                }
                self.take_while(word);
                Kind::Ident
            }
            '(' | '[' | '{' => {
                self.bump();
                Kind::Open
            }
            ')' | ']' | '}' => {
                self.bump();
                Kind::Close
            }
            _ => {
                let joined = ["::", "->", "=>"].iter().any(|p| rest.starts_with(p));
                self.take(if joined { 2 } else { 1 });
                Kind::Punct
            }
        }))
    }

    fn block_comment(&mut self) -> Result<(), String> {
        let mut depth = 0usize;
        loop {
            if self.rest().starts_with("/*") {
                depth += 1;
                self.take(2);
            } else if self.rest().starts_with("*/") {
                depth -= 1;
                self.take(2);
                if depth == 0 {
                    return Ok(());
                }
            } else if self.bump().is_none() {
                return Err("a block comment is never closed".into());
            }
        }
    }

    /// A literal between two `quote`s, starting at the first.
    fn quoted(&mut self, quote: char) -> Result<(), String> {
        self.bump();
        loop {
            match self.bump() {
                Some('\\') => {
                    self.bump();
                }
                Some(c) if c == quote => return Ok(()),
                Some(_) => {}
                None => return Err("a literal is never closed".into()),
            }
        }
    }

    fn raw_string(&mut self, hashes: usize) -> Result<(), String> {
        self.take_while(|c| c != '"');
        self.bump();
        let end = format!("\"{}", "#".repeat(hashes));
        let len = self.rest().find(&end).ok_or("a raw string is never closed")? + end.len();
        let chars = self.rest()[..len].chars().count();
        self.take(chars);
        Ok(())
    }

    /// `1`, `0xff_u8`, `1.5e-3`. A dot belongs to the number only when a digit follows,
    /// so `1..2` and `1.max(2)` are not one token.
    fn number(&mut self) {
        let word = |c: char| c.is_alphanumeric() || c == '_';
        let radix = ["0x", "0b", "0o"].iter().any(|p| self.rest().starts_with(p));
        self.take_while(word);
        let digit_after = |s: &str| s.chars().nth(1).is_some_and(|c| c.is_ascii_digit());
        if self.peek() == Some('.') && digit_after(self.rest()) {
            self.bump();
            self.take_while(word);
        }
        let exponent = self.text[..self.at].ends_with(['e', 'E']);
        if !radix && exponent && matches!(self.peek(), Some('+' | '-')) && digit_after(self.rest())
        {
            self.bump();
            self.take_while(word);
        }
    }
}

/// The number of `#` in the raw string `s` starts with, if it starts with one.
fn raw_string(s: &str) -> Option<usize> {
    let s = s.strip_prefix(['b', 'c']).unwrap_or(s).strip_prefix('r')?;
    let hashes = s.len() - s.trim_start_matches('#').len();
    s[hashes..].starts_with('"').then_some(hashes)
}

/// The value of a string literal token, with its escapes undone. Documentation that a macro
/// was handed is one too.
pub(super) fn string_value(literal: &str) -> Option<String> {
    if let Some(line) = literal.strip_prefix("///") {
        return Some(line.to_string());
    }
    if let Some(block) = literal.strip_prefix("/**") {
        return Some(block.trim_end_matches("*/").to_string());
    }
    if let Some(hashes) = raw_string(literal) {
        let open = literal.find('"')? + 1;
        return Some(literal[open..literal.len() - 1 - hashes].to_string());
    }
    let inner = literal.strip_prefix('"')?.strip_suffix('"')?;
    let mut out = String::new();
    let mut chars = inner.chars().peekable();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next()? {
            'n' => out.push('\n'),
            't' => out.push('\t'),
            'r' => out.push('\r'),
            '0' => out.push('\0'),
            '\n' => while chars.next_if(|c| c.is_whitespace()).is_some() {},
            c @ ('\\' | '"' | '\'') => out.push(c),
            // `\x41` and `\u{41}` do not occur where a string's value matters here.
            _ => return None,
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn texts(s: &str) -> Vec<&str> {
        Tokens::read(s).unwrap().list.iter().map(|t| t.text).collect()
    }

    #[test]
    fn tokens_are_rusts() {
        assert_eq!(texts("a::b->c=>d"), ["a", "::", "b", "->", "c", "=>", "d"]);
        assert_eq!(
            texts("1..2 1.0 1.max 0xfe+1 2e-3"),
            ["1", ".", ".", "2", "1.0", "1", ".", "max", "0xfe", "+", "1", "2e-3"]
        );
        assert_eq!(texts("'a 'b' '\\'' b'x' '('"), ["'a", "'b'", "'\\''", "b'x'", "'('"]);
        assert_eq!(
            texts("r#type r\"\\\" r#\"\"\"# br\"}\""),
            ["r#type", "r\"\\\"", "r#\"\"\"#", "br\"}\""]
        );
        assert_eq!(texts("Vec<Vec<u8>>"), ["Vec", "<", "Vec", "<", "u8", ">", ">"]);
    }

    #[test]
    fn comments_are_not_code_and_documentation_is_kept() {
        let s = "/* { /* nested } */ */ a // }\n//// no\n/// yes\n//! no\n/** two\n */ b /**/";
        let t = Tokens::read(s).unwrap();
        let docs: Vec<_> = t.list.iter().filter(|t| t.kind == Kind::Doc).collect();
        assert_eq!(docs.iter().map(|t| t.at.line).collect::<Vec<_>>(), [3, 5]);
        assert_eq!(texts(s), ["a", "/// yes", "/** two\n */", "b"]);
    }

    #[test]
    fn a_location_is_the_one_rustc_prints() {
        let t = Tokens::read("\u{feff}/* é */ impl X {\n\tfn é() {} fn b() {} }").unwrap();
        let at = |name: &str| t.list.iter().find(|t| t.text == name).unwrap().at;
        assert_eq!(at("impl"), Pos { line: 1, col: 9 });
        assert_eq!(at("fn"), Pos { line: 2, col: 2 });
        assert_eq!(at("b"), Pos { line: 2, col: 15 });
    }

    #[test]
    fn what_cannot_be_read_is_an_error() {
        for s in ["fn f() {", "a ) b", "( ]", "\"open", "/* open", "r#\"open\""] {
            assert!(Tokens::read(s).is_err(), "{s:?}");
        }
    }

    #[test]
    fn a_strings_value_is_unescaped() {
        assert_eq!(string_value(r#""a\n\"b""#).as_deref(), Some("a\n\"b"));
        assert_eq!(string_value("r#\"a\\n\"#").as_deref(), Some("a\\n"));
        assert_eq!(string_value("\"\\x41\""), None);
    }
}
