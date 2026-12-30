//! Methods of `str` and `String` that go by characters.
//!
//! A text is its bytes, and a character is read from the ones that it has: see
//! [`crate::mir::exec::text`]. What is searched for is a [`Pattern`], and where it is found is
//! the one position that has it and none before it, or none behind it.
//!
//! All of it is said only of what is known to be UTF-8. Bytes that somebody took for a `str`
//! by an `unsafe` function are refused.

use crate::mir::exec::later::less;
use crate::mir::exec::layout::Shape;
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::models::numeric::{enum_def, one};
use crate::mir::exec::models::open::{Test, Tested, when, within};
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::quantifier::Range;
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::text::{encoded, is_white, lower, upper, width_of};
use crate::mir::exec::value::{
    Chars, Contents, Index, Iter, Seq, Step, Target, Text, Value, constant,
};
use crate::mir::parse::{Int, Ty};
use crate::smt::{self, Pred, Var};
use std::rc::Rc;

/// The longest text that another one is searched for, and the most characters of a set.
const MAX_SOUGHT: u64 = 32;

/// A text of up to so many bytes is searched one by one.
const FEW: u64 = 16;

/// What is searched for: one character of some, or a text.
#[derive(Clone)]
pub(super) struct Pattern {
    /// Whether a character is one of them.
    one: Option<Test>,
    /// The bytes, and how many there are.
    text: Option<(Seq, u64)>,
}

/// A pattern at one place.
pub(super) struct Found {
    pub(super) here: Pred,
    pub(super) width: Var,
    /// When finding that out panics, and how.
    pub(super) panics: Vec<(Pred, String)>,
}

/// Where a pattern is, if it is anywhere.
pub(super) struct Hit {
    pub(super) found: Pred,
    pub(super) at: Var,
    pub(super) width: Var,
}

fn lost() -> String {
    "a text that is not known".into()
}

impl Pattern {
    fn one(is: impl Fn(&Symbols<'_>, Var) -> Result<Tested, String> + 'static) -> Pattern {
        Pattern { one: Some(Rc::new(is)), text: None }
    }

    fn white() -> Pattern {
        Pattern::one(|_, c| Ok(Tested::is(is_white(c))))
    }

    /// Whether it is nothing at all, which is everywhere.
    pub(super) fn is_empty(&self) -> bool {
        matches!(self.text, Some((_, 0)))
    }

    /// Whether one can begin inside another one, so that not each is found by a search that
    /// goes on behind the last.
    pub(super) fn overlaps(&self, cx: &Symbols<'_>) -> bool {
        let Some((s, n)) = &self.text else { return false };
        let bytes: Option<Vec<u64>> =
            (0..*n).map(|k| constant(cx.byte_in(s, usize_word(k))?)).collect();
        // Every text that is a beginning and an end of itself.
        bytes.is_none_or(|b| (1..b.len()).any(|k| b[k..] == b[..b.len() - k]))
    }

    /// Whether the text goes on with it from an index in front of the end.
    fn at(&self, cx: &Symbols<'_>, s: &Seq, at: Var) -> Result<Found, String> {
        if let Some((sought, n)) = &self.text {
            let len = cx.settled(s.len);
            let mut same = vec![smt::ule(smt::add(at, usize_word(*n)), len)];
            for k in 0..*n {
                let have = cx.byte_in(s, smt::add(at, usize_word(k))).ok_or_else(lost)?;
                let want = cx.byte_in(sought, usize_word(k)).ok_or_else(lost)?;
                same.push(smt::eq(have, want));
            }
            return Ok(Found { here: smt::all(&same), width: usize_word(*n), panics: Vec::new() });
        }
        let begins = cx.begins(s, at).ok_or_else(lost)?;
        let c = cx.char_at(s, at).ok_or_else(lost)?;
        self.of_one(cx, begins, c.value, c.width)
    }

    /// Whether what is in front of the end of the text, which is not empty, is this.
    pub(super) fn before(&self, cx: &Symbols<'_>, s: &Seq, end: Var) -> Result<Found, String> {
        if let Some((_, n)) = &self.text {
            let found = self.at(cx, s, smt::sub(end, usize_word(*n)))?;
            return Ok(Found {
                here: smt::and(smt::ule(usize_word(*n), end), found.here),
                ..found
            });
        }
        let c = cx.char_before(s, end).ok_or_else(lost)?;
        self.of_one(cx, smt::truth(true), c.value, c.width)
    }

    fn of_one(&self, cx: &Symbols<'_>, is: Pred, c: Var, width: Var) -> Result<Found, String> {
        let tested = self.one.as_ref().ok_or_else(lost)?(cx, c)?;
        let panics = when(is, tested.panics).collect();
        Ok(Found { here: smt::and(is, tested.ends), width, panics })
    }

    /// Whether the search ends at an index.
    pub(super) fn test(&self, s: &Seq) -> Test {
        let (s, p) = (s.clone(), self.clone());
        Rc::new(move |cx, at| {
            let found = p.at(cx, &s, at)?;
            Ok(Tested { ends: found.here, panics: found.panics })
        })
    }

    /// Whether a character that begins at an index is not one of these.
    pub(super) fn other(&self, s: &Seq) -> Result<Test, String> {
        let is = self.one.clone().ok_or("by a text and not by its characters")?;
        let s = s.clone();
        Ok(Rc::new(move |cx, at| {
            let begins = cx.begins(&s, at).ok_or_else(lost)?;
            let tested = is(cx, cx.char_at(&s, at).ok_or_else(lost)?.value)?;
            let panics = when(begins, tested.panics).collect();
            Ok(Tested { ends: smt::and(begins, smt::not(tested.ends)), panics })
        }))
    }
}

/// Whether a method of `str` or of `String` goes by characters.
fn is_by_characters(method: &str) -> bool {
    matches!(
        method,
        "chars"
            | "char_indices"
            | "is_char_boundary"
            | "get"
            | "get_mut"
            | "split_at"
            | "split_at_mut"
            | "split_at_checked"
            | "find"
            | "rfind"
            | "contains"
            | "split_once"
            | "rsplit_once"
            | "starts_with"
            | "ends_with"
            | "strip_prefix"
            | "strip_suffix"
            | "push"
            | "pop"
            | "insert"
            | "insert_str"
            | "remove"
            | "truncate"
            | "split_off"
            | "lines"
            | "matches"
            | "match_indices"
            | "rsplit"
            | "rsplitn"
    ) || method.starts_with("trim")
        || method.starts_with("split")
}

impl Machine<'_, '_> {
    /// A method of `str` or of `String` that goes by characters, or `None` for another one.
    pub(super) fn text_method(
        &mut self,
        mut st: State,
        c: &StdCall<'_>,
        (at, s, len): (&Target, &Seq, Var),
    ) -> Option<Model> {
        if !is_by_characters(c.method()) {
            return None;
        }
        if matches!(c.method(), "starts_with" | "ends_with" | "strip_prefix" | "strip_suffix") {
            // A text is compared as its bytes are, however many it has.
            let by = self.follow(&st, &c.arg(1));
            if matches!(by, Value::Seq(by) if by.elem == Ty::U8) {
                return None;
            }
        }
        if !s.is_text() {
            return Some(Some(Err(c.refuse("of bytes that may not be UTF-8"))));
        }
        let done = match c.method() {
            "push" | "insert" | "insert_str" => self.longer_text(st, c, at, s, len),
            "pop" | "remove" | "truncate" | "split_off" => self.shorter_text(st, c, at, s, len),
            m if m.contains("split") && !m.contains("_once") && !m.contains("_at")
                || matches!(m, "lines" | "matches" | "match_indices") =>
            {
                let v = self.parts_of(c, at, s);
                v.map(|v| v.map(|v| vec![(st, v)]).map_err(|why| c.refuse(&why)))
            }
            _ => {
                let v = self.seen_in(&mut st, c, at, s, len);
                v.map(|v| v.map(|v| vec![(st, v)]).map_err(|why| c.refuse(&why)))
            }
        };
        Some(done)
    }

    /// What a method that changes nothing gives.
    fn seen_in(
        &mut self,
        st: &mut State,
        c: &StdCall<'_>,
        at: &Target,
        s: &Seq,
        len: Var,
    ) -> Option<Result<Value, String>> {
        let zero = usize_word(0);
        let part = |from: Var, to: Var| Value::Ref(at.step(Step::cut(from, smt::sub(to, from))));
        macro_rules! known {
            ($v:expr) => {
                match $v {
                    Ok(v) => v,
                    Err(why) => return Some(Err(why)),
                }
            };
        }
        let sides = |i: Var, w: Var| Value::tuple(vec![part(zero, i), part(smt::add(i, w), len)]);
        Some(Ok(match c.method() {
            m @ ("chars" | "char_indices") => Value::Iter(Box::new(Iter::Chars(Chars {
                at: at.clone(),
                of: s.clone(),
                front: zero,
                back: zero,
                placed: m == "char_indices",
            }))),
            "is_char_boundary" => {
                let i = self.word_of(&c.arg(1))?;
                Value::Bool(self.cx.is_boundary(s, i)?)
            }
            "get" | "get_mut" => {
                let def = enum_def(self, &c.call.ret)?;
                let Value::Record(range, ends) = self.cx.force(&c.arg(1)) else { return None };
                let ends = self.ends(&range, &ends, len)?;
                let whole = self.goes_between(s, range.name.ends_with("Inclusive"), ends)?;
                Value::some(&def, whole, part(ends.0, ends.1))
            }
            m @ ("split_at" | "split_at_mut" | "split_at_checked") => {
                let i = self.word_of(&c.arg(1))?;
                let there = self.cx.is_boundary(s, i)?;
                match m {
                    "split_at_checked" => {
                        Value::some(&enum_def(self, &c.call.ret)?, there, sides(i, zero))
                    }
                    _ => {
                        self.panic_if(st, smt::not(there), "failed to slice string");
                        sides(i, zero)
                    }
                }
            }
            "contains" => {
                let sought = known!(self.pattern(st, &c.arg(1)));
                Value::Bool(known!(self.is_anywhere(st, s, &sought)))
            }
            m @ ("find" | "rfind") => {
                let def = enum_def(self, &c.call.ret)?;
                let sought = known!(self.pattern(st, &c.arg(1)));
                let hit = known!(self.sought(st, s, &sought, m == "rfind"));
                Value::some(&def, hit.found, Value::usize(hit.at))
            }
            m @ ("split_once" | "rsplit_once") => {
                let def = enum_def(self, &c.call.ret)?;
                let sought = known!(self.pattern(st, &c.arg(1)));
                let hit = known!(self.sought(st, s, &sought, m == "rsplit_once"));
                Value::some(&def, hit.found, sides(hit.at, hit.width))
            }
            m @ ("starts_with" | "ends_with" | "strip_prefix" | "strip_suffix") => {
                let sought = known!(self.pattern(st, &c.arg(1)));
                let first = matches!(m, "starts_with" | "strip_prefix");
                let some = smt::not(smt::eq_const(len, 0));
                let nothing = sought.is_empty();
                let found = match first {
                    true => sought.at(self.cx, s, zero),
                    false => sought.before(self.cx, s, len),
                };
                let found = known!(found);
                for (panics, message) in found.panics {
                    self.panic_if(st, smt::and(some, panics), message);
                }
                let is = if nothing { found.here } else { smt::and(some, found.here) };
                match m {
                    "starts_with" | "ends_with" => Value::Bool(is),
                    _ => {
                        let def = enum_def(self, &c.call.ret)?;
                        let rest = match first {
                            true => part(found.width, len),
                            false => part(zero, smt::sub(len, found.width)),
                        };
                        Value::some(&def, is, rest)
                    }
                }
            }
            m => {
                let by = match m {
                    "trim" | "trim_start" | "trim_end" | "trim_left" | "trim_right" => {
                        Pattern::white()
                    }
                    "trim_matches" | "trim_start_matches" | "trim_end_matches"
                    | "trim_left_matches" | "trim_right_matches" => {
                        known!(self.pattern(st, &c.arg(1)))
                    }
                    _ => return None,
                };
                let only = |a: &str, b: &str| m.contains(a) || m.contains(b);
                if let (None, Some((sought, n))) = (&by.one, &by.text) {
                    let first = only("_start", "_left");
                    let end = known!(self.beyond(st, s, (sought, *n), first));
                    return Some(Ok(if first { part(end, len) } else { part(zero, end) }));
                }
                let (from, to) = match (only("_start", "_left"), only("_end", "_right")) {
                    (true, _) => (known!(self.first_other(st, s, &by)), len),
                    (_, true) => (zero, known!(self.last_other(st, s, &by, zero))),
                    _ => {
                        let from = known!(self.first_other(st, s, &by));
                        let to = known!(self.last_other(st, s, &by, from));
                        // One with nothing else in it is cut at its beginning.
                        let all = smt::eq(from, len);
                        (smt::ite(all, zero, from), smt::ite(all, zero, to))
                    }
                };
                part(from, to)
            }
        }))
    }

    /// Whether a range of a text goes over whole characters, and does not end behind it.
    pub(super) fn goes_between(
        &self,
        s: &Seq,
        inclusive: bool,
        (from, to): (Var, Var),
    ) -> Option<Pred> {
        // What follows the last `usize` is 0.
        let wraps = if inclusive { smt::eq_const(to, 0) } else { smt::truth(false) };
        let (begins, ends) = (self.cx.is_boundary(s, from)?, self.cx.is_boundary(s, to)?);
        Some(smt::all(&[smt::not(wraps), smt::ule(from, to), begins, ends]))
    }

    /// What a method of `str` was asked to look for.
    pub(super) fn pattern(&self, st: &State, v: &Value) -> Result<Pattern, String> {
        let v = self.follow(st, v);
        match &v {
            Value::Word(sought, Int::Char) => {
                let sought = *sought;
                let text = constant(sought).map(|_| encoded(sought));
                let text = text.and_then(|t| constant(t.len).map(|n| (t, n)));
                Ok(Pattern { text, ..Pattern::one(move |_, c| Ok(Tested::is(smt::eq(c, sought)))) })
            }
            Value::Seq(s) if s.elem == Ty::Char => {
                let n = self.fixed(s.len).filter(|n| *n <= MAX_SOUGHT);
                let n = n.ok_or("by a set of characters that is not known")?;
                let all = (0..n).map(|k| self.cx.element(s, Index::At(k)).word());
                let all = all.collect::<Option<Vec<Var>>>().ok_or("by an unknown character")?;
                Ok(Pattern::one(move |_, c| {
                    let any: Vec<Pred> = all.iter().map(|x| smt::eq(c, *x)).collect();
                    Ok(Tested::is(smt::any(&any)))
                }))
            }
            Value::Seq(s) if s.is_text() => {
                let n = self.fixed(s.len).filter(|n| *n <= MAX_SOUGHT);
                let n = n.ok_or("by a text whose length is not a constant")?;
                Ok(Pattern { one: None, text: Some((s.clone(), n)) })
            }
            Value::Fn(_) | Value::Closure(..) => {
                let (f, mem) = (v.clone(), st.mem.clone());
                Ok(Pattern::one(move |cx, c| {
                    let asked = cx.apply(&f, vec![Value::Word(c, Int::Char)], &mem)?;
                    match asked.value {
                        Value::Bool(ends) => Ok(Tested { ends, panics: asked.panics }),
                        _ => Err("a test that is not known".into()),
                    }
                }))
            }
            _ => Err("by a pattern that is not known".into()),
        }
    }

    /// Whether a pattern is anywhere in a text.
    fn is_anywhere(&mut self, st: &mut State, s: &Seq, sought: &Pattern) -> Result<Pred, String> {
        if sought.is_empty() {
            return Ok(smt::truth(true));
        }
        let len = self.cx.settled(s.len);
        if constant(len).is_some_and(|n| n <= FEW) {
            return Ok(self.sought(st, s, sought, false)?.found);
        }
        let test = sought.test(s);
        self.runs_through(st, len, &test, true)?;
        Ok(smt::not(self.none(within(len), &test)?))
    }

    /// The first place where a pattern is, or the `last` one.
    pub(super) fn sought(
        &mut self,
        st: &mut State,
        s: &Seq,
        sought: &Pattern,
        last: bool,
    ) -> Result<Hit, String> {
        let (zero, len) = (usize_word(0), self.cx.settled(s.len));
        if sought.is_empty() {
            let at = if last { len } else { zero };
            return Ok(Hit { found: smt::truth(true), at, width: zero });
        }
        if let Some(n) = constant(len).filter(|n| *n <= FEW) {
            let mut hit = Hit { found: smt::truth(false), at: zero, width: zero };
            for k in 0..n {
                let at = usize_word(if last { n - 1 - k } else { k });
                let one = sought.at(self.cx, s, at)?;
                let to_come = smt::not(hit.found);
                for (panics, message) in one.panics {
                    self.panic_if(st, smt::and(to_come, panics), message);
                }
                let new = smt::and(to_come, one.here);
                hit = Hit {
                    found: smt::or(hit.found, one.here),
                    at: smt::ite(new, at, hit.at),
                    width: smt::ite(new, one.width, hit.width),
                };
            }
            return Ok(hit);
        }
        let test = sought.test(s);
        match last {
            true => self.quiet(st, len, &test)?,
            false => self.runs_through(st, len, &test, true)?,
        }
        let found = smt::not(self.none(within(len), &test)?);
        let at = self.cx.hidden(64);
        let one = sought.at(self.cx, s, at)?;
        let beside = match last {
            true => self.none(Range { from: smt::add(at, usize_word(1)), ..within(len) }, &test)?,
            false => self.none(within(at), &test)?,
        };
        let inside = smt::ule(smt::add(at, one.width), len);
        let is = smt::all(&[smt::ult(at, len), inside, one.here, beside]);
        st.assume(smt::and(smt::implies(found, is), smt::or(found, smt::eq_const(at, 0))));
        Ok(Hit { found, at, width: one.width })
    }

    /// Where the first character begins that is not one of some, or the end.
    pub(super) fn first_other(
        &mut self,
        st: &mut State,
        s: &Seq,
        by: &Pattern,
    ) -> Result<Var, String> {
        let len = self.cx.settled(s.len);
        let test = by.other(s)?;
        self.runs_through(st, len, &test, true)?;
        let at = self.cx.hidden(64);
        let before = self.none(within(at), &test)?;
        let here = smt::or(smt::eq(at, len), (test)(self.cx, at)?.ends);
        st.assume(smt::all(&[smt::ule(at, len), before, here]));
        Ok(at)
    }

    /// Where the last character ends that is not one of some, or `from`, where one begins.
    pub(super) fn last_other(
        &mut self,
        st: &mut State,
        s: &Seq,
        by: &Pattern,
        from: Var,
    ) -> Result<Var, String> {
        let len = self.cx.settled(s.len);
        let test = by.other(s)?;
        self.quiet(st, len, &test)?;
        let end = self.cx.hidden(64);
        let behind = self.none(Range { from: end, ..within(len) }, &test)?;
        let is = by.one.as_ref().ok_or_else(lost)?;
        let last = is(self.cx, self.cx.char_before(s, end).ok_or_else(lost)?.value)?.ends;
        let there = self.cx.is_boundary(s, end).ok_or_else(lost)?;
        let here = smt::or(smt::eq(end, from), smt::not(last));
        st.assume(smt::all(&[smt::ule(from, end), smt::ule(end, len), there, behind, here]));
        Ok(end)
    }

    /// How far a text goes on being the same one over and over, from its beginning or from its
    /// end.
    fn beyond(
        &mut self,
        st: &mut State,
        s: &Seq,
        (sought, n): (&Seq, u64),
        first: bool,
    ) -> Result<Var, String> {
        let (zero, len) = (usize_word(0), self.cx.settled(s.len));
        if n == 0 {
            return Ok(if first { zero } else { len });
        }
        // So often, which is certain. There is less than one more.
        let times = self.cx.hidden(64);
        let gone = smt::mul(times, usize_word(n));
        let at = if first { gone } else { smt::sub(len, gone) };
        let (of, by) = (s.clone(), sought.clone());
        let same = Rc::new(move |cx: &Symbols<'_>, i: Var| {
            let place = smt::urem(if first { i } else { smt::sub(i, at) }, usize_word(n));
            let mut is = smt::truth(false);
            let have = cx.byte_in(&of, i).ok_or_else(lost)?;
            for k in 0..n {
                let want = cx.byte_in(&by, usize_word(k)).ok_or_else(lost)?;
                let here = smt::eq_const(place, k.into());
                is = smt::or(is, smt::and(here, smt::eq(have, want)));
            }
            Ok(is)
        });
        let (from, to) = if first { (zero, at) } else { (at, len) };
        let all = self.cx.all_in(from, to, same)?;
        let p = Pattern { one: None, text: Some((sought.clone(), n)) };
        let more = match first {
            true => p.at(self.cx, s, at)?.here,
            false => p.before(self.cx, s, at)?.here,
        };
        let inside = smt::ule(times, smt::udiv(len, usize_word(n)));
        st.assume(smt::all(&[inside, all, smt::not(more)]));
        Ok(at)
    }

    /// `push`, `insert` and `insert_str` of a `String`.
    fn longer_text(
        &mut self,
        mut st: State,
        c: &StdCall<'_>,
        at: &Target,
        s: &Seq,
        len: Var,
    ) -> Model {
        let more = match (c.method(), self.follow(&st, &c.arg(c.call.args.len() - 1))) {
            ("insert_str", Value::Seq(more)) => more,
            ("push" | "insert", Value::Word(v, Int::Char)) => encoded(v),
            _ => return Some(Err(c.refuse("of what is not known"))),
        };
        if c.method() == "push" {
            return self.pushed_text(st, c, at.clone(), s.clone(), more);
        }
        let i = self.word_of(&c.arg(1))?;
        let there = self.cx.is_boundary(s, i)?;
        let message = "assertion failed: self.is_char_boundary(idx)";
        self.panic_if(&mut st, smt::not(there), message);
        let n = self.cx.settled(more.len);
        let all = smt::add(len, n);
        let mut out = Vec::new();
        for (mut st, s, stays) in self.buffers(st, at, s.clone(), all) {
            let behind = Contents::Splice {
                from: smt::add(i, n),
                len: smt::sub(len, i),
                inner: Rc::new(Contents::From(i, s.contents.clone())),
                outer: s.contents.clone(),
            };
            let contents = Contents::Splice {
                from: i,
                len: n,
                inner: more.contents.clone(),
                outer: Rc::new(behind),
            };
            let s = Seq { len: all, contents: Rc::new(contents), text: Text::Utf8, ..s };
            let done = match stays {
                true => st.mem.refill(self.cx, at, s),
                false => st.mem.write_target(self.cx, at, Value::Seq(s)),
            };
            if done.is_err() {
                return Some(Err(c.refuse("on a receiver that could not be followed")));
            }
            out.push((st, Value::unit()));
        }
        Some(Ok(out))
    }

    /// `pop`, `remove`, `truncate` and `split_off` of a `String`.
    fn shorter_text(
        &mut self,
        mut st: State,
        c: &StdCall<'_>,
        at: &Target,
        s: &Seq,
        len: Var,
    ) -> Model {
        let text =
            |len: Var, contents: Rc<Contents>| Seq { len, contents, text: Text::Utf8, ..s.clone() };
        let from = |at: Var| Rc::new(Contents::From(at, s.contents.clone()));
        let (left, v) = match c.method() {
            "pop" => {
                let def = enum_def(self, &c.call.ret)?;
                let some = smt::not(smt::eq_const(len, 0));
                let last = self.cx.char_before(s, len)?;
                self.cx.assume(smt::implies(some, smt::ule(last.width, len)));
                let left = smt::ite(some, last.at, usize_word(0));
                let v = Value::some(&def, some, Value::Word(last.value, Int::Char));
                (text(left, s.contents.clone()), v)
            }
            "truncate" => {
                let n = self.word_of(&c.arg(1))?;
                let there = self.cx.is_boundary(s, n)?;
                let message = "assertion failed: self.is_char_boundary(new_len)";
                self.panic_if(&mut st, smt::and(smt::ule(n, len), smt::not(there)), message);
                let left = smt::ite(smt::ult(n, len), n, len);
                (text(left, s.contents.clone()), Value::unit())
            }
            "split_off" => {
                let i = self.word_of(&c.arg(1))?;
                let there = self.cx.is_boundary(s, i)?;
                let message = "assertion failed: self.is_char_boundary(at)";
                self.panic_if(&mut st, smt::not(there), message);
                let rest = self.cx.vec(text(smt::sub(len, i), from(i)));
                (text(i, s.contents.clone()), rest)
            }
            _ => {
                let i = self.word_of(&c.arg(1))?;
                let there = self.cx.is_boundary(s, i)?;
                self.panic_if(&mut st, smt::not(there), "byte index is not a char boundary");
                let message = "cannot remove a char from the end of a string";
                self.panic_if(&mut st, smt::eq(i, len), message);
                let gone = self.cx.char_at(s, i)?;
                let next = smt::add(i, gone.width);
                self.cx.assume(smt::implies(smt::ult(i, len), smt::ule(next, len)));
                let contents = Contents::Splice {
                    from: i,
                    len: less(len, next),
                    inner: from(next),
                    outer: s.contents.clone(),
                };
                let left = text(smt::sub(len, gone.width), Rc::new(contents));
                (left, Value::Word(gone.value, Int::Char))
            }
        };
        st.absorb(self.cx);
        let done = match c.method() {
            "remove" => st.mem.refill(self.cx, at, left),
            _ => st.mem.shorten(self.cx, at, left),
        };
        Some(match done {
            Ok(()) => one(st, v),
            Err(_) => Err(c.refuse("on a receiver that could not be followed")),
        })
    }

    /// `&s[a..b]` of a text.
    pub(super) fn cut_text(
        &mut self,
        mut st: State,
        c: &StdCall<'_>,
        (at, s, len): (&Target, &Seq, Var),
    ) -> Model {
        let Value::Record(def, ends) = self.cx.force(&c.arg(1)) else { return None };
        if !def.is_std() {
            return None;
        }
        if !s.is_text() {
            return Some(Err(c.refuse("of bytes that may not be UTF-8")));
        }
        let (from, to) = self.ends(&def, &ends, len)?;
        let whole = self.goes_between(s, def.name.ends_with("Inclusive"), (from, to))?;
        let message = "byte index is out of bounds or is not a char boundary";
        self.panic_if(&mut st, smt::not(whole), message);
        Some(one(st, Value::Ref(at.step(Step::cut(from, smt::sub(to, from))))))
    }

    /// A method of `[u8]` or of `str` about ASCII, which leaves every other byte alone.
    pub(super) fn ascii_method(
        &mut self,
        mut st: State,
        c: &StdCall<'_>,
        (at, s, len): (&Target, &Seq, Var),
    ) -> Model {
        if s.elem != Ty::U8 {
            return None;
        }
        let byte = |cx: &Symbols<'_>, s: &Seq, i: Var| cx.byte_in(s, i).ok_or_else(lost);
        let made = |m: &mut Self, st: &mut State| {
            let which = if c.method().ends_with("uppercase") { "upper" } else { "lower" };
            let f = Value::Fn(format!("core::num::<impl u8>::to_ascii_{which}case").into());
            let all = Self::items_of(s.clone(), len);
            m.gathered(st, Iter::Map(Box::new(all), f), Ty::U8, c.call.depth, c.name())
        };
        let v = match c.method() {
            "is_ascii" => {
                let of = s.clone();
                let is = Rc::new(move |cx: &Symbols<'_>, i: Var| {
                    Ok(smt::ult_const(byte(cx, &of, i)?, 0x80))
                });
                Value::Bool(self.cx.throughout(0, len, is).ok()?)
            }
            "eq_ignore_ascii_case" => {
                let Value::Seq(other) = self.follow(&st, &c.arg(1)) else { return None };
                let (a, b, n) = (s.clone(), other.clone(), self.cx.settled(other.len));
                let is = Rc::new(move |cx: &Symbols<'_>, i: Var| {
                    Ok(smt::eq(lower(byte(cx, &a, i)?), lower(byte(cx, &b, i)?)))
                });
                let few = constant(len).or(constant(n)).map_or(len, usize_word);
                let same = self.cx.throughout(0, few, is).ok()?;
                Value::Bool(smt::and(smt::eq(len, n), same))
            }
            "to_ascii_uppercase" | "to_ascii_lowercase" => match made(self, &mut st) {
                Ok(Value::Seq(all)) => {
                    let text = self.is_text_type(c);
                    self.cx.vec(if text { all.into_text() } else { all })
                }
                Ok(_) => return None,
                Err(why) => return Some(Err(why)),
            },
            "make_ascii_uppercase" | "make_ascii_lowercase" => {
                let contents = match made(self, &mut st) {
                    Ok(Value::Seq(all)) => all.contents,
                    Ok(_) => return None,
                    Err(why) => return Some(Err(why)),
                };
                let text = if s.is_text() { Text::Utf8 } else { Text::No };
                let all = Seq { contents, text, ..s.clone() };
                if st.mem.refill(self.cx, at, all).is_err() {
                    return Some(Err(c.refuse("of a place that could not be followed")));
                }
                Value::unit()
            }
            _ => return None,
        };
        Some(one(st, v))
    }

    /// A method of `char`, and of `u8` where it is one that ignores the case of letters.
    pub(super) fn char_method(
        &mut self,
        st: &mut State,
        c: &StdCall<'_>,
    ) -> Option<Result<Value, Stuck>> {
        let (v, int) = self.number(st, &c.arg(0))?;
        if c.method() == "eq_ignore_ascii_case" {
            let (w, _) = self.number(st, &c.arg(1))?;
            return Some(Ok(Value::Bool(smt::eq(lower(v), lower(w)))));
        }
        if int != Int::Char {
            return None;
        }
        let from = |a: u128, b: u128| smt::and(smt::uge_const(v, a), smt::ule_const(v, b));
        Some(Ok(match c.method() {
            "len_utf8" => Value::usize(width_of(v)),
            "encode_utf8" => {
                let Value::Ref(at) = self.cx.force(&c.arg(1)) else { return None };
                let Value::Seq(s) = st.mem.read_target(self.cx, &at) else { return None };
                let text = encoded(v);
                let short = smt::ult(self.cx.settled(s.len), text.len);
                self.panic_if(st, short, "encode_utf8: the buffer is too short for the character");
                let at = at.step(Step::cut(usize_word(0), text.len));
                let all = Seq { len: text.len, contents: text.contents, text: Text::No, ..s };
                if st.mem.refill(self.cx, &at, all).is_err() {
                    return Some(Err(c.refuse("of a place that could not be followed")));
                }
                Value::Ref(at)
            }
            "len_utf16" => {
                let is_long = smt::uge_const(v, 0x1_0000);
                Value::usize(smt::ite(is_long, usize_word(2), usize_word(1)))
            }
            "is_whitespace" => Value::Bool(is_white(v)),
            // What Unicode calls `Cc`, and that will not change.
            "is_control" => Value::Bool(smt::or(from(0, 0x1F), from(0x7F, 0x9F))),
            "to_ascii_uppercase" => Value::Word(upper(v), int),
            "to_ascii_lowercase" => Value::Word(lower(v), int),
            m @ ("make_ascii_uppercase" | "make_ascii_lowercase") => {
                let Value::Ref(at) = self.cx.force(&c.arg(0)) else { return None };
                let v = if m.ends_with("uppercase") { upper(v) } else { lower(v) };
                if st.mem.put(self.cx, &at, Value::Word(v, int)).is_err() {
                    return Some(Err(c.refuse("of a place that could not be followed")));
                }
                Value::unit()
            }
            // Which of the others are letters is for the tables of the library to say, and
            // they change with Unicode.
            m @ ("is_alphabetic" | "is_alphanumeric" | "is_numeric" | "is_lowercase"
            | "is_uppercase") => {
                let digit = from(0x30, 0x39);
                let (capital, small) = (from(0x41, 0x5A), from(0x61, 0x7A));
                let is = match m {
                    "is_alphabetic" => smt::or(capital, small),
                    "is_alphanumeric" => smt::any(&[digit, capital, small]),
                    "is_numeric" => digit,
                    "is_lowercase" => small,
                    _ => capital,
                };
                let is_other = smt::uge_const(v, 0x80);
                if smt::truth_of(is_other) != Some(false) {
                    if !self.chooses() {
                        return Some(Err(c.refuse("of a character that may not be ASCII")));
                    }
                    let why = c.refuse("of a character that is not ASCII, which is not known");
                    self.unsaid.push((smt::and(st.path, is_other), why));
                }
                let any = self.cx.hidden(1).eq_val(1);
                Value::Bool(smt::or(smt::and(is_other, any), is))
            }
            _ => return None,
        }))
    }

    /// Whether a type is `str` or `String`.
    pub(super) fn is_text_type(&self, c: &StdCall<'_>) -> bool {
        let shape = c.path.self_ty.as_ref().map(|t| self.cx.layouts.shape(t));
        matches!(shape, Some(Shape::Str | Shape::String))
    }
}
