//! How far each kind of fragment of a macro goes: what `$x:expr` takes of the tokens it is given.
//!
//! `rustc` parses the fragment and goes on with the rule from where that ends. What follows is
//! then not what the rule wants, and the next rule is tried. An end that is too far takes a rule
//! that `rustc` does not, and with it a contract that is not the function's, so this follows the
//! compiler's own parser token by token. Where that would take more than is here, a closure say
//! or a pattern, or depends on the edition, the answer is [`Unsure`].
//!
//! What the compiler refuses to compile does not matter: there is no function to verify then.

use crate::mir::spec::token::{Fragment, Kind, Tokens};

/// Why a macro is not expanded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Unsure;

/// The several characters that `rustc` reads as one token.
const JOINT: [&str; 22] = [
    "<<=", ">>=", "...", "..=", "&&", "||", "==", "!=", "<=", ">=", "+=", "-=", "*=", "/=", "%=",
    "^=", "&=", "|=", "<<", ">>", "<-", "..",
];

/// The words that are no name in any edition, and that neither a type nor an expression starts with.
const RESERVED: [&str; 24] = [
    "abstract", "as", "else", "enum", "extern", "final", "fn", "impl", "in", "let", "macro", "mod",
    "mut", "override", "priv", "pub", "ref", "struct", "trait", "type", "typeof", "unsized", "use",
    "where",
];

/// Those of an expression, which no type starts with.
const OF_EXPRESSIONS: [&str; 18] = [
    "become", "box", "break", "const", "continue", "do", "false", "for", "if", "loop", "match",
    "move", "return", "static", "true", "unsafe", "while", "yield",
];

/// Those that are a name in some edition.
const OF_AN_EDITION: [&str; 5] = ["async", "await", "dyn", "gen", "try"];

/// How many tokens from `i` on are one of `rustc`'s.
pub(super) fn joint(t: &Tokens<'_>, i: usize) -> usize {
    if t.kind(i) != Some(Kind::Punct) {
        return 1;
    }
    let mut n = 1;
    let mut text = t.text(i).to_string();
    while n < 3
        && t.kind(i + n) == Some(Kind::Punct)
        && t.list[i + n].start == t.list[i].end() + n - 1
    {
        text.push_str(t.text(i + n));
        if !JOINT.iter().any(|j| j.starts_with(&text)) {
            break;
        }
        n += 1;
    }
    while n > 1 {
        let text: String = (i..i + n).map(|j| t.text(j)).collect();
        if JOINT.iter().any(|j| **j == text) {
            return n;
        }
        n -= 1;
    }
    1
}

/// The index after the fragment at `i`. `None` when there is none, and `Err` when how far it goes
/// is not certain.
pub(super) fn end(t: &Tokens<'_>, kind: Fragment, i: usize) -> Result<Option<usize>, Unsure> {
    Reader { t }.fragment(kind, i)
}

/// The index after an item that starts at `k`: after its body, or after its `;`.
pub(super) fn item_end(t: &Tokens<'_>, k: usize, end: usize) -> usize {
    // Only these end at a brace; the brace in `const X: T = { … };` is a value's.
    let value = match t.text(k) {
        "const" => !matches!(t.text(k + 1), "fn" | "unsafe" | "async" | "extern"),
        word => matches!(word, "static" | "type" | "use"),
    };
    let mut i = k;
    let mut angles = 0usize;
    while i < end {
        match t.text(i) {
            ";" => return i + 1,
            // The braces of `Ring<{ N }>` are not a body.
            "{" if !value && angles == 0 => return t.after(i),
            "<" if !value => angles += 1,
            ">" => angles = angles.saturating_sub(1),
            _ => {}
        }
        // `name!(…);` and `struct S(…);` go on to the semicolon.
        i = t.after(i);
    }
    end
}

/// The path of what: which arguments a segment of it can have.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Of {
    /// `Vec<u8>` and `Fn(u8) -> u8`
    Type,
    /// `Vec::<u8>`, for `Vec < u8` compares two values.
    Value,
    /// None.
    Attribute,
}

struct Reader<'t> {
    t: &'t Tokens<'t>,
}

impl Reader<'_> {
    fn fragment(&self, kind: Fragment, i: usize) -> Result<Option<usize>, Unsure> {
        let t = self.t;
        if i >= t.list.len() || t.kind(i) == Some(Kind::Close) {
            return Ok(None);
        }
        if kind == Fragment::Expr {
            return self.expression(i);
        }
        if let Some(part) = t.list[i].part {
            return match kind {
                Fragment::Tt => Ok(Some(self.after_part(i))),
                k if k == part.kind => Ok(Some(self.after_part(i))),
                _ => Err(Unsure),
            };
        }
        let group = t.kind(i) == Some(Kind::Open);
        let is_word = t.ident(i).is_some_and(|w| !w.is_empty());
        let next = match kind {
            Fragment::Ident => (is_word && t.text(i) != "_").then_some(i + 1),
            Fragment::Lifetime => (t.kind(i) == Some(Kind::Lifetime)).then_some(i + 1),
            Fragment::Literal => match (t.kind(i), t.text(i)) {
                (Some(Kind::Literal), _) | (_, "true" | "false") => Some(i + 1),
                (_, "-") if t.kind(i + 1) == Some(Kind::Literal) => Some(i + 2),
                _ => None,
            },
            Fragment::Tt if group => Some(t.after(i)),
            Fragment::Tt => Some(i + joint(t, i)),
            Fragment::Block => (t.text(i) == "{").then(|| t.after(i)),
            Fragment::Ty => match self.ty(i)? {
                Some(end) if t.text(end) == "+" => return Err(Unsure),
                end => end,
            },
            Fragment::Path if is_word || t.text(i) == "::" => Some(self.path(i, Of::Type)?),
            Fragment::Path => None,
            Fragment::Vis => match t.text(i) {
                "pub" => {
                    let limited = t.text(i + 1) == "("
                        && matches!(t.text(i + 2), "crate" | "self" | "super" | "in")
                        && (t.text(i + 2) == "in" || t.close(i + 1) == i + 3);
                    Some(if limited { t.after(i + 1) } else { i + 1 })
                }
                "crate" => return Err(Unsure),
                "," | "(" | "[" | "!" | "*" | "&" | "?" | "<" | "::" => Some(i),
                _ if is_word || t.kind(i) == Some(Kind::Lifetime) => Some(i),
                _ => None,
            },
            Fragment::Meta if is_word => {
                let end = self.path(i, Of::Attribute)?;
                match t.text(end) {
                    "(" | "[" | "{" => Some(t.after(end)),
                    "=" if t.kind(end + 1) == Some(Kind::Literal) && self.is_end(end + 2) => {
                        Some(end + 2)
                    }
                    "=" => return Err(Unsure),
                    _ => Some(end),
                }
            }
            Fragment::Meta => None,
            Fragment::Item => self.item(i)?,
            Fragment::Expr | Fragment::Other => return Err(Unsure),
        };
        self.whole(next)
    }

    /// Something that ends inside of what is one part does not end there.
    fn whole(&self, end: Option<usize>) -> Result<Option<usize>, Unsure> {
        let part = |i: usize| self.t.list.get(i).and_then(|t| t.part);
        match end {
            Some(e) if e > 0 && part(e).is_some() && part(e) == part(e - 1) => Err(Unsure),
            _ => Ok(end),
        }
    }

    /// What a macro was handed as one thing, if that is what is at `i`.
    fn part(&self, i: usize) -> Option<Fragment> {
        self.t.list.get(i).and_then(|t| t.part).map(|p| p.kind)
    }

    /// The index after the part at `i`.
    fn after_part(&self, i: usize) -> usize {
        let list = &self.t.list;
        (i..list.len()).find(|&j| list[j].part != list[i].part).unwrap_or(list.len())
    }

    /// The operator at `i`: as many characters as are one token, and none of a part.
    fn sign(&self, i: usize) -> (String, usize) {
        if self.part(i).is_some() || self.t.kind(i) != Some(Kind::Punct) {
            return (String::new(), i);
        }
        let end = i + joint(self.t, i);
        ((i..end).map(|j| self.t.text(j)).collect(), end)
    }

    /// The word at `i`: nothing for a raw one, which is a name whatever it is.
    fn word(&self, i: usize) -> &str {
        match self.t.kind(i) {
            Some(Kind::Ident) if self.part(i).is_none() => self.t.text(i),
            _ => "",
        }
    }

    /// Whether nothing is left at `i` that could be more of what is before it.
    fn is_end(&self, i: usize) -> bool {
        matches!(self.t.kind(i), None | Some(Kind::Close))
            || matches!(self.t.text(i), "," | ";" | "=>")
    }

    /// The index after a path.
    fn path(&self, mut i: usize, of: Of) -> Result<usize, Unsure> {
        let t = self.t;
        if t.text(i) == "::" {
            i += 1;
        }
        loop {
            if self.part(i).is_some() || t.ident(i).is_none() {
                return Err(Unsure);
            }
            i += 1;
            let open = i + usize::from(t.text(i) == "::");
            if of != Of::Attribute && (of == Of::Type || open > i) && self.opens(open) {
                i = self.angles(open)?;
            } else if of == Of::Type && t.text(open) == "(" {
                // `Fn(u8) -> u8`
                i = t.after(open);
                if t.text(i) == "->" {
                    i = self.ty(i + 1)?.ok_or(Unsure)?;
                }
            }
            if t.text(i) != "::" {
                return Ok(i);
            }
            match t.text(i + 1) {
                // It ends before these.
                "*" | "{" => return Ok(i),
                _ => i += 1,
            }
        }
    }

    /// Whether arguments of a type start at `i`, and not a comparison.
    fn opens(&self, i: usize) -> bool {
        matches!(self.sign(i).0.as_str(), "<" | "<<" | "<-")
    }

    /// The index after the type at `i`.
    fn ty(&self, i: usize) -> Result<Option<usize>, Unsure> {
        match self.ty_but_no_macro(i)? {
            // `name!(…)` can be a type.
            Some(end) if self.sign(end).0 == "!" => Err(Unsure),
            end => Ok(end),
        }
    }

    fn ty_but_no_macro(&self, i: usize) -> Result<Option<usize>, Unsure> {
        let t = self.t;
        match self.part(i) {
            Some(Fragment::Ty) => return Ok(Some(self.after_part(i))),
            Some(_) => return Err(Unsure),
            None => {}
        }
        match t.text(i) {
            "&" => {
                let mut i = i + 1;
                while t.kind(i) == Some(Kind::Lifetime) || t.text(i) == "mut" {
                    i += 1;
                }
                self.ty(i)
            }
            "*" if self.sign(i).0 != "*" => Ok(None),
            "*" if matches!(t.text(i + 1), "const" | "mut") => self.ty(i + 2),
            "(" | "[" => Ok(Some(t.after(i))),
            "_" => Ok(Some(i + 1)),
            "!" => Ok((self.sign(i).0 == "!").then_some(i + 1)),
            // `<T as Tr>::Out`
            "<" if self.opens(i) => match self.angles(i)? {
                i if t.text(i) == "::" => self.path(i + 1, Of::Type).map(Some),
                _ => Err(Unsure),
            },
            "::" => self.path(i, Of::Type).map(Some),
            "fn" | "unsafe" | "extern" | "for" => self.function(i),
            "impl" | "typeof" | "*" | "?" => Err(Unsure),
            word if OF_AN_EDITION.contains(&word) => Err(Unsure),
            word if RESERVED.contains(&word) || OF_EXPRESSIONS.contains(&word) => Ok(None),
            _ if t.kind(i) == Some(Kind::Lifetime) => Err(Unsure),
            _ if t.ident(i).is_some() => self.path(i, Of::Type).map(Some),
            _ => Ok(None),
        }
    }

    /// The index after the type of a function: `for<'a> unsafe extern "C" fn(&'a u8) -> u8`.
    fn function(&self, i: usize) -> Result<Option<usize>, Unsure> {
        let t = self.t;
        let mut i = match t.text(i) {
            "for" => self.angles(i + 1)?,
            _ => i,
        };
        if t.text(i) == "unsafe" {
            i += 1;
        }
        if t.text(i) == "extern" {
            i += 1 + usize::from(t.kind(i + 1) == Some(Kind::Literal));
        }
        // `for<'a> Tr<'a>`, a function itself, or half of one of these.
        if t.text(i) != "fn" || t.text(i + 1) != "(" {
            return Err(Unsure);
        }
        let next = t.after(i + 1);
        match t.text(next) {
            "->" => self.ty(next + 1)?.map(Some).ok_or(Unsure),
            _ => Ok(Some(next)),
        }
    }

    /// The index after the `<…>` at `i`.
    fn angles(&self, i: usize) -> Result<usize, Unsure> {
        if self.t.text(i) != "<" {
            return Err(Unsure);
        }
        let mut depth = 0usize;
        let mut j = i;
        loop {
            match (self.t.kind(j), self.t.text(j)) {
                (None | Some(Kind::Close), _) => return Err(Unsure),
                (_, "<") => depth += 1,
                (_, ">") => depth -= 1,
                _ => {}
            }
            j = self.t.after(j);
            if depth == 0 {
                return Ok(j);
            }
        }
    }

    /// The index after the expression at `i`.
    fn expression(&self, i: usize) -> Result<Option<usize>, Unsure> {
        if !self.is_operand(i)? {
            return Ok(None);
        }
        self.whole(Some(self.operation(i, true)?))
    }

    /// Whether an expression can start at `i`.
    fn is_operand(&self, i: usize) -> Result<bool, Unsure> {
        let t = self.t;
        if let Some(part) = self.part(i) {
            use Fragment::{Block, Expr, Literal, Path};
            return Ok(matches!(part, Block | Expr | Literal | Path));
        }
        match t.kind(i) {
            None | Some(Kind::Close) => Ok(false),
            Some(Kind::Open | Kind::Literal) => Ok(true),
            // A label, and an attribute.
            Some(Kind::Lifetime | Kind::Doc) => Err(Unsure),
            Some(Kind::Punct) => match self.sign(i).0.as_str() {
                "&" | "&&" | "*" | "-" | "!" | "<" | "<<" | "::" | ".." | "..=" => Ok(true),
                // Closures, and an attribute.
                "|" | "||" | "#" | "..." => Err(Unsure),
                _ => Ok(false),
            },
            Some(Kind::Ident) => match self.word(i) {
                "true" | "false" | "if" | "match" | "loop" | "unsafe" => Ok(true),
                word if RESERVED.contains(&word) => Ok(false),
                // `_` is one from 2024 on, and so is `const { … }`.
                "_" => Err(Unsure),
                word => {
                    let is_other = OF_EXPRESSIONS.contains(&word) || OF_AN_EDITION.contains(&word);
                    if is_other { Err(Unsure) } else { Ok(true) }
                }
            },
        }
    }

    /// The index after operands and what is between them. `braces` for whether `S { … }` can be
    /// one: it cannot in the condition of an `if`.
    fn operation(&self, mut i: usize, braces: bool) -> Result<usize, Unsure> {
        let is_range = |sign: &str| matches!(sign, ".." | "..=");
        let (mut ranged, mut assigned) = (false, false);
        if !is_range(&self.sign(i).0) {
            i = self.operand(i, braces)?;
        }
        loop {
            let (sign, next) = self.sign(i);
            let assigns = match sign.as_str() {
                ".." | "..=" => false,
                "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "^=" | "&=" | "|=" | "<<=" | ">>=" => true,
                "+" | "-" | "*" | "/" | "%" | "^" | "&" | "|" | "&&" | "||" | "<<" | ">>"
                | "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                    i = self.operand(next, braces)?;
                    continue;
                }
                "<-" | "..." => return Err(Unsure),
                _ => return Ok(i),
            };
            // `a..b` is a whole one, also when a `= c` or a `..c` follows.
            if ranged {
                return if assigned { Err(Unsure) } else { Ok(i) };
            }
            i = next;
            if assigns {
                assigned = true;
            } else {
                ranged = true;
                if self.is_end(i) || self.t.text(i) == "{" && !braces || !self.is_operand(i)? {
                    return if assigned && !self.is_end(i) { Err(Unsure) } else { Ok(i) };
                }
            }
            i = self.operand(i, braces)?;
        }
    }

    /// The index after one operand, with what is before it and behind it.
    fn operand(&self, mut i: usize, braces: bool) -> Result<usize, Unsure> {
        let t = self.t;
        loop {
            let (sign, next) = self.sign(i);
            match sign.as_str() {
                "-" | "!" | "*" => i = next,
                "&" | "&&" => {
                    let is_raw = matches!(self.word(next + 1), "const" | "mut");
                    i = match self.word(next) {
                        "raw" if is_raw => next + 2,
                        "mut" => next + 1,
                        _ => next,
                    };
                }
                _ => break,
            }
        }
        i = self.first(i, braces)?;
        while self.part(i).is_none() {
            i = match t.text(i) {
                "?" => i + 1,
                "(" | "[" => t.after(i),
                "." if self.sign(i).0 == "." && self.part(i + 1).is_none() => {
                    match (t.kind(i + 1), t.text(i + 2)) {
                        (Some(Kind::Ident), "::") => self.angles(i + 3)?,
                        (Some(Kind::Ident | Kind::Literal), _) => i + 2,
                        _ => return Err(Unsure),
                    }
                }
                _ if self.word(i) == "as" => {
                    let end = self.ty(i + 1)?.ok_or(Unsure)?;
                    if matches!(t.text(end), "(" | "[" | "?") || self.sign(end).0 == "." {
                        return Err(Unsure);
                    }
                    if self.word(end) != "as" {
                        return Ok(end);
                    }
                    end
                }
                _ => break,
            };
        }
        Ok(i)
    }

    /// The index after what an operand starts with.
    fn first(&self, i: usize, braces: bool) -> Result<usize, Unsure> {
        let t = self.t;
        if !self.is_operand(i)? {
            return Err(Unsure);
        }
        if self.part(i).is_some() {
            let end = self.after_part(i);
            // `$p!(…)` and `$p::x` of a path.
            return if matches!(t.text(end), "!" | "::") { Err(Unsure) } else { Ok(end) };
        }
        let path = match (t.kind(i), t.text(i)) {
            (Some(Kind::Open), _) => return Ok(t.after(i)),
            (Some(Kind::Literal), _) | (_, "true" | "false") => return Ok(i + 1),
            (_, "unsafe" | "loop") => return self.block(i + 1),
            (_, "match") => return self.block(self.operation(i + 1, false)?),
            (_, "if") => {
                let end = self.block(self.operation(i + 1, false)?)?;
                return match (self.word(end), self.word(end + 1)) {
                    ("else", "if") => self.first(end + 1, braces),
                    ("else", _) => self.block(end + 1),
                    _ => Ok(end),
                };
            }
            // `<T as Tr>::K`
            (_, "<") => match self.angles(i)? {
                i if t.text(i) == "::" => i,
                _ => return Err(Unsure),
            },
            (Some(Kind::Ident), _) | (_, "::") => i,
            _ => return Err(Unsure),
        };
        let end = self.path(path, Of::Value)?;
        let is_group = |i: usize| t.kind(i) == Some(Kind::Open) && self.part(i).is_none();
        match self.sign(end).0.as_str() {
            "!" if is_group(end + 1) => Ok(t.after(end + 1)),
            "!" => Err(Unsure),
            _ if braces && is_group(end) && t.text(end) == "{" => Ok(t.after(end)),
            _ => Ok(end),
        }
    }

    /// The index after the `{ … }` at `i`.
    fn block(&self, i: usize) -> Result<usize, Unsure> {
        let is_one = self.t.text(i) == "{" && self.part(i).is_none_or(|p| p == Fragment::Block);
        if is_one { Ok(self.t.after(i)) } else { Err(Unsure) }
    }

    /// The index after the item at `i`.
    fn item(&self, i: usize) -> Result<Option<usize>, Unsure> {
        let t = self.t;
        let len = t.list.len();
        let mut k = i;
        while t.text(k) == "#" && t.text(k + 1) == "[" {
            k = t.after(k + 1);
        }
        if t.text(k) == "pub" {
            k = self.fragment(Fragment::Vis, k)?.unwrap_or(k + 1);
        }
        if (i..k + 1).any(|j| t.list.get(j).is_some_and(|t| t.part.is_some())) {
            return Err(Unsure);
        }
        let first = match t.text(k) {
            "struct" | "enum" | "trait" | "mod" | "use" | "type" | "impl" | "fn" | "const"
            | "static" | "unsafe" | "async" | "extern" => true,
            "macro_rules" => t.text(k + 1) == "!",
            _ => false,
        };
        if !first {
            // A call of a macro is an item too, and `union` can be a name.
            return if k == i && !matches!(t.text(k + 1), "!" | "::") && t.ident(k + 1).is_none() {
                Ok(None)
            } else {
                Err(Unsure)
            };
        }
        Ok(Some(item_end(t, k, len)))
    }
}
