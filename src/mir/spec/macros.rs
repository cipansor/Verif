//! What the crate's own `macro_rules!` macros expand to.
//!
//! An item that a macro makes is one like any other: it can have a contract, a type can get
//! its methods from it, and a trait its implementations. This is the matching and the
//! substitution of the language, over the tokens of [`crate::mir::spec::token`]. Each token
//! stays where it was written, which is also where `rustc` says that it is.
//!
//! `rustc` has accepted the program, so of the rules that match the first is the one, and
//! what a fragment takes is what it can take and no more. Where that is not certain, a
//! pattern or half of a statement say, the macro is not expanded, and the reader says so.

use crate::mir::spec::token::{Fragment, Kind, Part, Token, Tokens};
use std::collections::BTreeSet;

/// How many steps a match may take, and how many tokens an expansion may have.
const MAX_STEPS: usize = 200_000;
const MAX_TOKENS: usize = 1_000_000;

/// A macro that the crate defines.
#[derive(Debug)]
pub(super) struct Macro {
    pub(super) name: String,
    /// Whether it says `#[macro_export]`.
    pub(super) exported: bool,
    /// `None` for one that is not to be expanded: it cannot be read, or whether it is there
    /// is not known.
    rules: Option<Vec<Rule>>,
    /// Every name in it.
    pub(super) words: BTreeSet<String>,
    /// Those that a `!` follows.
    pub(super) calls: BTreeSet<String>,
    /// Whether it calls a macro whose name is a parameter.
    pub(super) calls_what_it_is_given: bool,
}

#[derive(Debug)]
struct Rule {
    matcher: Vec<Pattern>,
    body: Vec<Owned>,
}

/// A token that has its text.
#[derive(Clone, Debug)]
struct Owned {
    text: String,
    of: Token<'static>,
}

impl Owned {
    fn new(t: &Token<'_>) -> Owned {
        let Token { kind, at, file, start, part, .. } = *t;
        Owned { text: t.text.to_string(), of: Token { kind, text: "", at, file, start, part } }
    }

    fn token(&self) -> Token<'_> {
        Token { text: &self.text, ..self.of }
    }
}

#[derive(Debug)]
enum Pattern {
    /// Tokens that have to be there as they are: one of `rustc`'s.
    Exact(String),
    Group(String, Vec<Pattern>),
    Var(String, Fragment),
    Repeat(Repeat),
}

/// `$( … ) sep op`
#[derive(Debug)]
struct Repeat {
    inner: Vec<Pattern>,
    separator: Option<String>,
    op: char,
    /// The names bound in it.
    names: Vec<String>,
}

/// Why a macro is not expanded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Unsure;

/// What was matched, in the order of the input.
#[derive(Clone, Debug)]
enum Event<'p> {
    Bound(&'p str, Fragment, usize, usize),
    /// A repetition starts, takes one more turn, and ends.
    Open(&'p Repeat),
    Turn,
    Close,
}

/// What a name stands for: tokens, or one such thing for each turn of a repetition.
#[derive(Clone, Debug)]
enum Bound {
    One(Fragment, usize, usize),
    Many(Vec<Bound>),
}

type Names = Vec<(String, Bound)>;

/// The several characters that `rustc` reads as one token.
const JOINT: [&str; 20] = [
    "<<=", ">>=", "...", "..=", "&&", "||", "==", "!=", "<=", ">=", "+=", "-=", "*=", "/=", "%=",
    "^=", "&=", "|=", "<<", ">>",
];

/// The words that neither a type nor an expression starts with.
const RESERVED: [&str; 16] = [
    "as", "else", "enum", "extern", "fn", "in", "let", "mod", "mut", "pub", "ref", "struct",
    "trait", "type", "use", "where",
];

/// How many tokens from `i` on are one of `rustc`'s.
fn joint(t: &Tokens<'_>, i: usize) -> usize {
    if t.kind(i) != Some(Kind::Punct) {
        return 1;
    }
    let mut n = 1;
    let mut text = t.text(i).to_string();
    let all = || JOINT.iter().chain(&[".."]);
    while n < 3
        && t.kind(i + n) == Some(Kind::Punct)
        && t.list[i + n].start == t.list[i].end() + n - 1
    {
        text.push_str(t.text(i + n));
        if !all().any(|j| j.starts_with(&text)) {
            break;
        }
        n += 1;
    }
    while n > 1 {
        let text: String = (i..i + n).map(|j| t.text(j)).collect();
        if all().any(|j| **j == text) {
            return n;
        }
        n -= 1;
    }
    1
}

impl Macro {
    /// Read the rules in the brackets at `open`. `sure` is false for a macro that may not be
    /// there.
    pub(super) fn read(
        name: &str,
        t: &Tokens<'_>,
        open: usize,
        sure: bool,
        exported: bool,
    ) -> Macro {
        let (from, to) = (open + 1, t.close(open));
        let words = (from..to).filter_map(|i| t.ident(i)).map(str::to_string).collect();
        let calls = (from..to).filter(|&i| t.ident(i).is_some() && t.text(i + 1) == "!");
        let given = |i: &usize| t.text(i - 1) == "$";
        let calls_what_it_is_given = calls.clone().any(|i| given(&i));
        let calls = calls.filter(|i| !given(i)).filter_map(|i| t.ident(i));
        let calls = calls.map(str::to_string).collect();
        let rules = if sure { rules(t, from, to) } else { None };
        Macro { name: name.to_string(), exported, rules, words, calls, calls_what_it_is_given }
    }

    /// What it expands to on the tokens between the brackets at `open`.
    pub(super) fn expand<'e>(
        &'e self,
        t: &'e Tokens<'_>,
        open: usize,
        parts: &mut usize,
    ) -> Result<Tokens<'e>, Unsure> {
        let rules = self.rules.as_ref().ok_or(Unsure)?;
        let input = Tokens::of(attributes(&t.list[open + 1..t.close(open)])).map_err(|_| Unsure)?;
        for rule in rules {
            let mut m = Matching { t: &input, events: Vec::new(), steps: 0 };
            if !m.run(&rule.matcher, 0, &Then::End)? {
                continue;
            }
            let names = bind(&mut m.events.iter());
            let body: Vec<Token<'e>> = rule.body.iter().map(Owned::token).collect();
            let body = Tokens::of(body).map_err(|_| Unsure)?;
            let mut out = Writer { input: &input, out: Vec::new(), last: None, parts };
            out.write(&body, 0, body.list.len(), &names)?;
            return Tokens::of(out.out).map_err(|_| Unsure);
        }
        Err(Unsure)
    }
}

/// Documentation as the attribute that it is.
fn attributes<'t>(list: &[Token<'t>]) -> Vec<Token<'t>> {
    let mut out = Vec::with_capacity(list.len());
    for t in list {
        if t.kind != Kind::Doc || t.part.is_some() {
            out.push(*t);
            continue;
        }
        let one = |kind, text| Token { kind, text, ..*t };
        out.extend([
            one(Kind::Punct, "#"),
            one(Kind::Open, "["),
            one(Kind::Ident, "doc"),
            one(Kind::Punct, "="),
            one(Kind::Literal, t.text),
            one(Kind::Close, "]"),
        ]);
    }
    out
}

/// `(matcher) => { body }; …`
fn rules(t: &Tokens<'_>, from: usize, to: usize) -> Option<Vec<Rule>> {
    let mut out = Vec::new();
    let mut i = from;
    while i < to {
        let arrow = t.after(i);
        let body = arrow + 1;
        let shape = t.kind(i) == Some(Kind::Open)
            && t.text(arrow) == "=>"
            && t.kind(body) == Some(Kind::Open);
        if !shape {
            return None;
        }
        let of = Tokens::of(attributes(&t.list[i + 1..t.close(i)])).ok()?;
        let matcher = patterns(&of, 0, of.list.len())?;
        let body_tokens = t.list[body + 1..t.close(body)].iter().map(Owned::new).collect();
        out.push(Rule { matcher, body: body_tokens });
        i = t.after(body);
        if i < to {
            if t.text(i) != ";" {
                return None;
            }
            i += 1;
        }
    }
    Some(out)
}

fn patterns(t: &Tokens<'_>, from: usize, to: usize) -> Option<Vec<Pattern>> {
    let mut out = Vec::new();
    let mut i = from;
    while i < to {
        if t.kind(i) == Some(Kind::Open) {
            out.push(Pattern::Group(t.text(i).into(), patterns(t, i + 1, t.close(i))?));
            i = t.after(i);
        } else if t.text(i) != "$" {
            let n = joint(t, i);
            out.push(Pattern::Exact((i..i + n).map(|j| t.text(j)).collect()));
            i += n;
        } else if t.text(i + 1) == "(" {
            let inner = patterns(t, i + 2, t.close(i + 1))?;
            let (separator, op, next) = repetition(t, t.after(i + 1))?;
            let mut names = Vec::new();
            bound_in(&inner, &mut names);
            out.push(Pattern::Repeat(Repeat { inner, separator, op, names }));
            i = next;
        } else {
            let name = t.ident(i + 1).filter(|_| t.text(i + 2) == ":")?;
            out.push(Pattern::Var(name.to_string(), fragment(t.ident(i + 3)?)));
            i += 4;
        }
    }
    Some(out)
}

fn fragment(name: &str) -> Fragment {
    match name {
        "ident" => Fragment::Ident,
        "lifetime" => Fragment::Lifetime,
        "literal" => Fragment::Literal,
        "tt" => Fragment::Tt,
        "ty" => Fragment::Ty,
        "path" => Fragment::Path,
        "expr" | "expr_2021" => Fragment::Expr,
        "block" => Fragment::Block,
        "item" => Fragment::Item,
        "vis" => Fragment::Vis,
        "meta" => Fragment::Meta,
        _ => Fragment::Other,
    }
}

/// The separator and the operator after `$( … )`, and what comes after them.
fn repetition(t: &Tokens<'_>, i: usize) -> Option<(Option<String>, char, usize)> {
    let op = |i: usize| match t.text(i) {
        "*" => Some('*'),
        "+" => Some('+'),
        "?" => Some('?'),
        _ => None,
    };
    if let Some(op) = op(i) {
        return Some((None, op, i + 1));
    }
    let n = joint(t, i);
    let separator = (i..i + n).map(|j| t.text(j)).collect();
    // `$( … )||*`: what is joined is the separator and the operator.
    match op(i + n) {
        Some(op) if t.kind(i) != Some(Kind::Open) => Some((Some(separator), op, i + n + 1)),
        _ => None,
    }
}

fn bound_in(of: &[Pattern], out: &mut Vec<String>) {
    for p in of {
        match p {
            Pattern::Exact(_) => {}
            Pattern::Group(_, inner) => bound_in(inner, out),
            Pattern::Var(name, _) => out.push(name.clone()),
            Pattern::Repeat(r) => out.extend(r.names.iter().cloned()),
        }
    }
}

/// What is to be matched after the patterns at hand.
enum Then<'p, 'k> {
    End,
    /// The group that closes here, and then the rest.
    Leave(usize, &'p [Pattern], &'k Then<'p, 'k>),
    /// Another turn of a repetition whose last one started here, or the rest.
    Again(&'p Repeat, usize, &'p [Pattern], &'k Then<'p, 'k>),
}

struct Matching<'t> {
    t: &'t Tokens<'t>,
    events: Vec<Event<'t>>,
    steps: usize,
}

impl<'t> Matching<'t> {
    /// Whether the patterns, and then what comes after them, take all that is left at `i`.
    fn run(&mut self, of: &'t [Pattern], i: usize, then: &Then<'t, '_>) -> Result<bool, Unsure> {
        self.steps += 1;
        if self.steps > MAX_STEPS {
            return Err(Unsure);
        }
        let Some((first, rest)) = of.split_first() else {
            return match *then {
                Then::End => Ok(i == self.t.list.len()),
                Then::Leave(close, rest, then) => Ok(i == close && self.run(rest, i + 1, then)?),
                Then::Again(r, from, rest, then) => {
                    Ok(i > from && self.turn(r, true, i, rest, then)?)
                }
            };
        };
        match first {
            Pattern::Exact(text) => match self.exact(text, i)? {
                Some(next) => self.run(rest, next, then),
                None => Ok(false),
            },
            Pattern::Group(open, inner) => {
                let own = self.t.list.get(i).is_some_and(|t| t.part.is_none());
                let is = own && self.t.kind(i) == Some(Kind::Open) && self.t.text(i) == open;
                Ok(is && self.run(inner, i + 1, &Then::Leave(self.t.close(i), rest, then))?)
            }
            Pattern::Var(name, kind) => {
                let Some(next) = self.fragment(*kind, i)? else { return Ok(false) };
                self.events.push(Event::Bound(name, *kind, i, next));
                Ok(self.run(rest, next, then)? || self.back(1))
            }
            Pattern::Repeat(r) => {
                self.events.push(Event::Open(r));
                Ok(self.turn(r, false, i, rest, then)? || self.back(1))
            }
        }
    }

    /// Forget the last events. It is the answer of what did not match.
    fn back(&mut self, n: usize) -> bool {
        self.events.truncate(self.events.len() - n);
        false
    }

    /// One more turn of a repetition, or what comes after it.
    fn turn(
        &mut self,
        r: &'t Repeat,
        again: bool,
        i: usize,
        rest: &'t [Pattern],
        then: &Then<'t, '_>,
    ) -> Result<bool, Unsure> {
        let start = match &r.separator {
            Some(s) if again => self.exact(s, i)?,
            _ => Some(i),
        };
        if let Some(start) = start.filter(|_| r.op != '?' || !again) {
            self.events.push(Event::Turn);
            if self.run(&r.inner, start, &Then::Again(r, start, rest, then))? || self.back(1) {
                return Ok(true);
            }
        }
        if r.op == '+' && !again {
            return Ok(false);
        }
        self.events.push(Event::Close);
        Ok(self.run(rest, i, then)? || self.back(1))
    }

    /// The index after this token, when it is the one at `i`.
    fn exact(&self, text: &str, i: usize) -> Result<Option<usize>, Unsure> {
        let t = self.t;
        if i >= t.list.len() || matches!(t.kind(i), Some(Kind::Open | Kind::Close)) {
            return Ok(None);
        }
        if t.list[i].part.is_some() {
            // An expression is none of the tokens it was made of.
            return Ok(None);
        }
        let n = joint(t, i);
        let here: String = (i..i + n).map(|j| t.text(j)).collect();
        Ok((here == text).then_some(i + n))
    }

    /// The index after the fragment at `i`. `None` when there is none, and `Err` when how far
    /// it goes is not certain.
    fn fragment(&self, kind: Fragment, i: usize) -> Result<Option<usize>, Unsure> {
        let t = self.t;
        let len = t.list.len();
        let there = i < len && t.kind(i) != Some(Kind::Close);
        if !there {
            return Ok(None);
        }
        if let Some(part) = t.list[i].part {
            let end = (i..len).find(|&j| t.list[j].part != Some(part)).unwrap_or(len);
            let ends = end == len
                || t.kind(end) == Some(Kind::Close)
                || matches!(t.text(end), "," | ";" | "=>");
            return match kind {
                Fragment::Tt => Ok(Some(end)),
                k if k == part.kind && (k != Fragment::Expr || ends) => Ok(Some(end)),
                Fragment::Expr if ends && part.kind == Fragment::Literal => Ok(Some(end)),
                _ => Err(Unsure),
            };
        }
        let group = t.kind(i) == Some(Kind::Open);
        let word = t.ident(i).filter(|w| !w.is_empty());
        let next = match kind {
            Fragment::Ident => word.filter(|w| !matches!(*w, "_" | "$crate")).map(|_| i + 1),
            Fragment::Lifetime => (t.kind(i) == Some(Kind::Lifetime)).then_some(i + 1),
            Fragment::Literal => match (t.kind(i), t.text(i)) {
                (Some(Kind::Literal), _) | (_, "true" | "false") => Some(i + 1),
                (_, "-") if t.kind(i + 1) == Some(Kind::Literal) => Some(i + 2),
                _ => None,
            },
            Fragment::Tt if group => Some(t.after(i)),
            Fragment::Tt => Some(i + joint(t, i)),
            Fragment::Block => (t.text(i) == "{").then(|| t.after(i)),
            Fragment::Ty => {
                return match self.whole(self.ty(i)?)? {
                    Some(end) if matches!(t.text(end), "+" | "!") => Err(Unsure),
                    end => Ok(end),
                };
            }
            Fragment::Path => match word.is_some() || t.text(i) == "::" {
                true => self.path(i)?,
                false => None,
            },
            Fragment::Vis => match t.text(i) {
                "pub" => {
                    let limited = t.text(i + 1) == "("
                        && matches!(t.text(i + 2), "crate" | "self" | "super" | "in")
                        && (t.text(i + 2) == "in" || t.close(i + 1) == i + 3);
                    Some(if limited { t.after(i + 1) } else { i + 1 })
                }
                "crate" => return Err(Unsure),
                "," | "(" | "[" | "!" | "*" | "&" | "?" | "<" | "::" => Some(i),
                _ if word.is_some() || t.kind(i) == Some(Kind::Lifetime) => Some(i),
                _ => None,
            },
            Fragment::Meta => {
                let Some(end) = self.path(i)?.filter(|_| word.is_some()) else { return Ok(None) };
                match t.text(end) {
                    "(" | "[" | "{" => Some(t.after(end)),
                    "=" => match t.kind(end + 1) {
                        Some(Kind::Literal) => Some(end + 2),
                        _ => return Err(Unsure),
                    },
                    _ => Some(end),
                }
            }
            Fragment::Expr => return self.expression(i),
            Fragment::Item => return self.item(i),
            Fragment::Other => return Err(Unsure),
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

    /// The index after a path, with the arguments of its types.
    fn path(&self, mut i: usize) -> Result<Option<usize>, Unsure> {
        let t = self.t;
        if t.text(i) == "::" {
            i += 1;
        }
        loop {
            if t.ident(i).is_none() {
                return Ok(None);
            }
            i += 1;
            if t.text(i) == "::" && t.text(i + 1) == "<" {
                i += 1;
            }
            match t.text(i) {
                "<" => i = self.angles(i)?,
                // `Fn(u8) -> u8`
                "(" if matches!(t.ident(i - 1), Some("Fn" | "FnMut" | "FnOnce")) => {
                    i = t.after(i);
                    if t.text(i) == "->" {
                        let Some(end) = self.ty(i + 1)? else { return Ok(None) };
                        i = end;
                    }
                }
                _ => {}
            }
            if t.text(i) != "::" {
                return Ok(Some(i));
            }
            i += 1;
        }
    }

    /// The index after the type at `i`.
    fn ty(&self, i: usize) -> Result<Option<usize>, Unsure> {
        let t = self.t;
        if t.list.get(i).is_some_and(|t| t.part.is_some_and(|p| p.kind != Fragment::Ty)) {
            return Err(Unsure);
        }
        if let Some(part) = t.list.get(i).and_then(|t| t.part) {
            let len = t.list.len();
            return Ok((i..=len).find(|&j| j == len || t.list[j].part != Some(part)));
        }
        match t.text(i) {
            "&" => {
                let mut i = i + 1;
                while t.kind(i) == Some(Kind::Lifetime) || t.text(i) == "mut" {
                    i += 1;
                }
                self.ty(i)
            }
            "*" if matches!(t.text(i + 1), "const" | "mut") => self.ty(i + 2),
            "(" | "[" => Ok(Some(t.after(i))),
            "!" | "_" => Ok(Some(i + 1)),
            // `<T as Tr>::Out`
            "<" => {
                let i = self.angles(i)?;
                if t.text(i) == "::" { self.path(i + 1) } else { Ok(None) }
            }
            "dyn" | "impl" | "fn" | "unsafe" | "extern" | "for" => Err(Unsure),
            "::" => self.path(i),
            word if t.ident(i).is_some() && !RESERVED.contains(&word) => self.path(i),
            _ => Ok(None),
        }
    }

    /// The index after the `<…>` at `i`.
    fn angles(&self, i: usize) -> Result<usize, Unsure> {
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

    /// The index after the expression at `i`, which only `,`, `;` and `=>` can follow.
    fn expression(&self, i: usize) -> Result<Option<usize>, Unsure> {
        let t = self.t;
        let len = t.list.len();
        let starts = match t.kind(i) {
            Some(Kind::Punct) => {
                matches!(t.text(i), "&" | "*" | "-" | "!" | "|" | "." | "<" | "::")
            }
            Some(Kind::Ident) => {
                !RESERVED.contains(&t.text(i)) && !matches!(t.text(i), "_" | "impl")
            }
            Some(kind) => kind != Kind::Close,
            None => false,
        };
        if !starts {
            return Ok(None);
        }
        // `$($n:expr)+` takes `1 2 3` for three of them.
        let end = i + usize::from(t.text(i) == "-") + 1;
        if (end - 1..=end).all(|j| t.kind(j) == Some(Kind::Literal)) {
            return self.whole(Some(end));
        }
        let mut j = i;
        while j < len && t.kind(j) != Some(Kind::Close) && !matches!(t.text(j), "," | ";" | "=>") {
            // An operator before it: what comes is the start of an operand.
            let first = j == i
                || (t.kind(j - 1) == Some(Kind::Punct) && !matches!(t.text(j - 1), ">" | "?"))
                || matches!(t.ident(j - 1), Some("move" | "return" | "break" | "in" | "async"));
            match t.text(j) {
                "|" if first => return Err(Unsure),
                "<" if first && !matches!(t.text(j.saturating_sub(1)), "<" | "::") => {
                    j = self.angles(j)?;
                }
                "::" if t.text(j + 1) == "<" => j = self.angles(j + 1)?,
                "as" => match self.ty(j + 1)? {
                    Some(end) => j = end,
                    None => return Err(Unsure),
                },
                _ => j = t.after(j),
            }
        }
        self.whole(Some(j))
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
        self.whole(Some(item_end(t, k, len)))
    }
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

/// The names that some events bind, up to the end of the turn that they are in.
fn bind<'p>(events: &mut std::slice::Iter<'_, Event<'p>>) -> Names {
    let mut out = Names::new();
    while let Some(e) = events.as_slice().first() {
        match e {
            Event::Turn | Event::Close => break,
            Event::Bound(name, kind, from, to) => {
                events.next();
                out.push((name.to_string(), Bound::One(*kind, *from, *to)));
            }
            Event::Open(r) => {
                events.next();
                let mut turns = Vec::new();
                while let Some(Event::Turn) = events.next() {
                    turns.push(bind(events));
                }
                let of = |name: &String| {
                    let each = turns.iter().filter_map(|t| find(t, name).cloned());
                    (name.clone(), Bound::Many(each.collect()))
                };
                out.extend(r.names.iter().map(of));
            }
        }
    }
    out
}

fn find<'n>(names: &'n Names, name: &str) -> Option<&'n Bound> {
    names.iter().find(|(n, _)| n == name).map(|(_, b)| b)
}

/// Writes what a rule's body becomes.
struct Writer<'w, 'e> {
    input: &'w Tokens<'e>,
    out: Vec<Token<'e>>,
    /// Where the token written last ends, and in which file.
    last: Option<(usize, usize)>,
    parts: &'w mut usize,
}

impl<'e> Writer<'_, 'e> {
    /// Write a token, next to the one before it if they were next to one another.
    fn push(&mut self, t: Token<'e>) {
        let end = self.out.last().map_or(0, Token::end);
        let joined = self.last == Some((t.file, t.start));
        self.last = Some((t.file, t.end()));
        self.out.push(Token { start: if joined { end } else { end + 1 }, ..t });
    }

    fn write(
        &mut self,
        body: &Tokens<'e>,
        from: usize,
        to: usize,
        names: &Names,
    ) -> Result<(), Unsure> {
        let mut i = from;
        while i < to {
            if self.out.len() > MAX_TOKENS {
                return Err(Unsure);
            }
            if body.text(i) != "$" || i + 1 >= to {
                self.push(body.list[i]);
                i += 1;
                continue;
            }
            i = match (body.kind(i + 1), body.ident(i + 1)) {
                (_, Some("crate")) => {
                    let at = body.list[i];
                    self.push(Token { kind: Kind::Ident, text: "$crate", ..at });
                    self.last = Some((at.file, body.list[i + 1].end()));
                    i + 2
                }
                (_, Some(name)) => match find(names, name) {
                    Some(Bound::One(kind, from, to)) => {
                        self.part(*kind, *from, *to);
                        i + 2
                    }
                    Some(Bound::Many(_)) => return Err(Unsure),
                    // Another macro's, defined in this one.
                    None => {
                        self.push(body.list[i]);
                        self.push(body.list[i + 1]);
                        i + 2
                    }
                },
                (Some(Kind::Open), _) if body.text(i + 1) == "(" => {
                    self.repeat(body, i + 1, names)?
                }
                _ => return Err(Unsure),
            };
        }
        Ok(())
    }

    /// Write what a name stands for.
    fn part(&mut self, kind: Fragment, from: usize, to: usize) {
        let own = matches!(kind, Fragment::Ident | Fragment::Lifetime | Fragment::Tt);
        *self.parts += 1;
        let part = Some(Part { id: *self.parts, kind });
        let list = &self.input.list[from..to];
        // `$a * 2` of `1 + 2` is `(1 + 2) * 2`.
        let grouped = kind == Fragment::Expr && to - from > 1;
        let around =
            |t: Token<'e>, kind, text| Token { kind, text, start: usize::MAX - 9, part, ..t };
        if let Some(first) = list.first().filter(|_| grouped) {
            self.push(around(*first, Kind::Open, "("));
        }
        for t in list {
            self.push(if own { *t } else { Token { part, ..*t } });
        }
        if let Some(last) = list.last().filter(|_| grouped) {
            self.push(around(*last, Kind::Close, ")"));
        }
        self.last = None;
    }

    /// Write the repetition whose group opens at `open`, and return the index after it.
    fn repeat(&mut self, body: &Tokens<'e>, open: usize, names: &Names) -> Result<usize, Unsure> {
        let (separator, op, next) = repetition(body, body.after(open)).ok_or(Unsure)?;
        let close = body.close(open);
        let used = |i: usize| (body.text(i) == "$").then(|| body.ident(i + 1)).flatten();
        let mut turns: Option<usize> = None;
        let mut over = Vec::new();
        for name in (open + 1..close).filter_map(used) {
            if let Some(Bound::Many(each)) = find(names, name) {
                if turns.is_some_and(|n| n != each.len()) {
                    return Err(Unsure);
                }
                turns = Some(each.len());
                over.push(name);
            }
        }
        let turns = turns.ok_or(Unsure)?;
        if op == '?' && turns > 1 {
            return Err(Unsure);
        }
        for n in 0..turns {
            if let Some(s) = separator.as_ref().filter(|_| n > 0) {
                let first = body.after(open);
                let len = joint(body, first);
                debug_assert_eq!(s.len(), (first..first + len).map(|i| body.text(i).len()).sum());
                (first..first + len).for_each(|i| self.push(body.list[i]));
            }
            let own = names.iter().map(|(name, b)| {
                let b = match b {
                    Bound::Many(each) if over.contains(&name.as_str()) => each[n].clone(),
                    b => b.clone(),
                };
                (name.clone(), b)
            });
            let own: Names = own.collect();
            self.write(body, open + 1, close, &own)?;
        }
        Ok(next)
    }
}
