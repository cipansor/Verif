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

use crate::mir::spec::fragment::{self, Unsure, joint};
use crate::mir::spec::read::is_a_call;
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

/// The names as one turn of a repetition has them. Each turn has all of them, and one can stand
/// for as many things as there are turns, so that they are not copied.
type InTurn<'n> = Vec<(&'n str, &'n Bound)>;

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
        let calls = (from..to).filter(|&i| is_a_call(t, i));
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
            let Some(events) = Matching::run(&input, &rule.matcher)? else { continue };
            let names = bind(&mut events.iter());
            let names: InTurn<'_> = names.iter().map(|(name, b)| (name.as_str(), b)).collect();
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

/// What is to be matched after the patterns at hand. What follows that is the one at an index
/// of [`Matching::after`].
#[derive(Clone, Copy)]
enum Then<'p> {
    End,
    /// The group that closes here, and then the rest.
    Leave(usize, &'p [Pattern], usize),
    /// Another turn of a repetition whose last one started here, or the rest.
    Again(&'p Repeat, usize, &'p [Pattern], usize),
}

/// Where a match has come to: these patterns have to take what there is from `at` on, and then
/// comes what is at `then`.
#[derive(Clone, Copy)]
struct State<'p> {
    of: &'p [Pattern],
    at: usize,
    then: usize,
}

/// A repetition that took one more turn, and could have ended. It goes on like this if that turn
/// leads nowhere.
struct Other<'p> {
    state: State<'p>,
    /// How many there were.
    events: usize,
    after: usize,
}

/// A match in progress. It tries every way there is, and remembers on the heap those that are
/// left, for a macro can be given as many things as there is memory for. How a turn of a
/// repetition was matched is one of them: for `$( a $(b)? )* b c`, what comes after the
/// repetition can need the `b` that the turn took.
struct Matching<'t> {
    t: &'t Tokens<'t>,
    events: Vec<Event<'t>>,
    after: Vec<Then<'t>>,
    others: Vec<Other<'t>>,
}

impl<'t> Matching<'t> {
    /// What the patterns bind when they take all there is, if they do.
    fn run(t: &'t Tokens<'t>, of: &'t [Pattern]) -> Result<Option<Vec<Event<'t>>>, Unsure> {
        let mut m = Matching { t, events: Vec::new(), after: vec![Then::End], others: Vec::new() };
        let mut state = State { of, at: 0, then: 0 };
        for _ in 0..MAX_STEPS {
            if state.of.is_empty() && matches!(m.after[state.then], Then::End) {
                if state.at == t.list.len() {
                    return Ok(Some(m.events));
                }
            } else if let Some(next) = m.step(state)? {
                state = next;
                continue;
            }
            let Some(other) = m.others.pop() else { return Ok(None) };
            m.events.truncate(other.events);
            m.after.truncate(other.after);
            m.events.push(Event::Close);
            state = other.state;
        }
        Err(Unsure)
    }

    /// One pattern further, or `None` where that is not what is there.
    fn step(&mut self, State { of, at, then }: State<'t>) -> Result<Option<State<'t>>, Unsure> {
        let Some((first, rest)) = of.split_first() else {
            return match self.after[then] {
                Then::End => Ok(None),
                Then::Leave(close, rest, then) => {
                    Ok((at == close).then_some(State { of: rest, at: at + 1, then }))
                }
                // Of nothing there is one turn between two separators, and without one there is
                // no end to them, so `rustc` does not take such a rule.
                Then::Again(r, from, rest, then) if at > from || r.separator.is_some() => {
                    self.turn(r, true, State { of: rest, at, then })
                }
                Then::Again(..) => Ok(None),
            };
        };
        match first {
            Pattern::Exact(text) => {
                Ok(self.exact(text, at)?.map(|next| State { of: rest, at: next, then }))
            }
            Pattern::Group(open, inner) => {
                let t = self.t;
                let own = t.list.get(at).is_some_and(|t| t.part.is_none());
                if !own || t.kind(at) != Some(Kind::Open) || t.text(at) != open {
                    return Ok(None);
                }
                let then = self.then(Then::Leave(t.close(at), rest, then));
                Ok(Some(State { of: inner, at: at + 1, then }))
            }
            Pattern::Var(name, kind) => {
                let Some(next) = fragment::end(self.t, *kind, at)? else { return Ok(None) };
                self.events.push(Event::Bound(name, *kind, at, next));
                Ok(Some(State { of: rest, at: next, then }))
            }
            Pattern::Repeat(r) => {
                self.events.push(Event::Open(r));
                self.turn(r, false, State { of: rest, at, then })
            }
        }
    }

    /// One more turn of a repetition, and if that leads nowhere `end`, which is what comes after
    /// it. `again` says that there was a turn.
    fn turn(
        &mut self,
        r: &'t Repeat,
        again: bool,
        end: State<'t>,
    ) -> Result<Option<State<'t>>, Unsure> {
        let start = match &r.separator {
            _ if again && r.op == '?' => None,
            Some(s) if again => self.exact(s, end.at)?,
            _ => Some(end.at),
        };
        let can_end = again || r.op != '+';
        let Some(start) = start else {
            self.events.push(Event::Close);
            return Ok(can_end.then_some(end));
        };
        if can_end {
            let (events, after) = (self.events.len(), self.after.len());
            self.others.push(Other { state: end, events, after });
        }
        self.events.push(Event::Turn);
        let then = self.then(Then::Again(r, start, end.of, end.then));
        Ok(Some(State { of: &r.inner, at: start, then }))
    }

    fn then(&mut self, then: Then<'t>) -> usize {
        self.after.push(then);
        self.after.len() - 1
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
                    let each = turns.iter().filter_map(|t| t.iter().find(|(n, _)| n == name));
                    (name.clone(), Bound::Many(each.map(|(_, b)| b.clone()).collect()))
                };
                out.extend(r.names.iter().map(of));
            }
        }
    }
    out
}

fn find<'n>(names: &[(&str, &'n Bound)], name: &str) -> Option<&'n Bound> {
    names.iter().find(|(n, _)| *n == name).map(|(_, b)| *b)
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
        names: &InTurn<'_>,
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
    fn repeat(
        &mut self,
        body: &Tokens<'e>,
        open: usize,
        names: &InTurn<'_>,
    ) -> Result<usize, Unsure> {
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
            let own = names.iter().map(|&(name, b)| match b {
                Bound::Many(each) if over.contains(&name) => (name, &each[n]),
                b => (name, b),
            });
            let own: InTurn<'_> = own.collect();
            self.write(body, open + 1, close, &own)?;
        }
        Ok(next)
    }
}
