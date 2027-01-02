//! Contracts that call a closure or a function which a variable holds, as a loop that goes on for
//! as long as it says.

use crate::support::{pick, sorted, verify_all_src};
use verif::mir::verify::FnOutcome;

/// Such a function with the loop that is meant. Alone nothing is known of `p`.
const PAST: &str = "
/// invariant: i <= at && at <= s.len() && (i..at).all(|k| p(s[k]))
fn past_is_not_known(s: &[u8], i: usize, mut p: impl FnMut(u8) -> bool) -> usize {
    let mut at = i;
    while at < s.len() && p(s[at]) { at += 1; }
    at
}
";

fn with_past(rest: &str) {
    sorted(&format!("use std::cell::Cell;{PAST}{rest}"));
}

#[test]
fn an_invariant_says_what_a_closure_told_of_each_element() {
    with_past(
        r#"
/// ensures: (0..ret).all(|k| s[k] < 128)
pub fn ascii(s: &[u8]) -> usize { run_is_not_known(s, |b| b.is_ascii()) }
/// ensures: (0..ret).all(|k| s[k] < 127)
pub fn ascii_cannot_prove_this(s: &[u8]) -> usize { run_is_not_known(s, |b| b.is_ascii()) }
/// ensures: (0..ret).all(|k| s[k] < most)
pub fn below(s: &[u8], most: u8) -> usize { run_is_not_known(s, |b| b < most) }
/// ensures: (0..ret).all(|k| s[k] < most)
pub fn below_cannot_prove_this(s: &[u8], most: u8) -> usize { run_is_not_known(s, |b| b <= most) }
/// ensures: (0..ret).all(|k| s[k] < 128)
pub fn by_name(s: &[u8]) -> usize { run_is_not_known(s, plain) }
fn plain(b: u8) -> bool { b < 128 }
/// ensures: (0..ret).all(|k| s[k] > 3)
pub fn lent(s: &[u8]) -> usize { let p = |b: u8| b > 3; run_is_not_known(s, &p) }
/// ensures: (0..ret).all(|k| s[k] < 10)
pub fn by_a_cell(s: &[u8]) -> usize {
    let most = Cell::new(10);
    run_is_not_known(s, |b| b < most.get())
}
/// invariant: at <= s.len() && (0..at).all(|k| p(s[k]))
fn run_is_not_known(s: &[u8], p: impl Fn(u8) -> bool) -> usize {
    let mut at = 0;
    while at < s.len() && p(s[at]) { at += 1; }
    at
}
/// requires: n > 0
/// ensures: ret == n - 1
/// invariant: i <= less(n)
pub fn own(n: u8) -> u8 {
    let less = |x: u8| x - 1;
    let mut i = 0u8;
    while i < less(n) { i += 1; }
    i
}
"#,
    );
}

/// What such a closure says now is not what it said before.
#[test]
fn a_closure_that_writes_is_in_no_contract() {
    with_past(
        r#"
/// ensures: (0..ret).all(|k| s[k] < 10)
pub fn every_other_is_not_known(s: &[u8]) -> usize {
    let mut n = 0u32;
    past_is_not_known(s, 0, |b| { n = n.wrapping_add(1); n % 2 == 1 || b < 10 })
}
/// ensures: (0..ret).all(|k| s[k] < 10)
pub fn by_a_cell_is_not_known(s: &[u8]) -> usize {
    let n = Cell::new(false);
    run_is_not_known(s, |b| { n.set(!n.get()); n.get() || b < 10 })
}
/// invariant: at <= s.len() && (0..at).all(|k| p(s[k]))
fn run_is_not_known(s: &[u8], p: impl Fn(u8) -> bool) -> usize {
    let mut at = 0;
    while at < s.len() && p(s[at]) { at += 1; }
    at
}
"#,
    );
}

/// The variable is meant where a function of the crate has the name too.
#[test]
fn a_variable_hides_a_function_of_its_name() {
    with_past(
        r#"
mod inner { pub fn q(_: u8) -> bool { false } }
use inner::q;
/// invariant: at <= s.len() && (0..at).all(|k| q(s[k]))
fn run_is_not_known(s: &[u8], q: impl Fn(u8) -> bool) -> usize {
    let mut at = 0;
    while at < s.len() && q(s[at]) { at += 1; }
    at
}
/// ensures: ret == 0
pub fn given_cannot_prove_this(s: &[u8]) -> usize { run_is_not_known(s, |b| b > 1) }
/// ensures: ret == 0
pub fn brought_in(s: &[u8]) -> usize { run_is_not_known(s, q) }
/// ensures: s.is_empty() || !q(s[0])
pub fn in_scope(s: &[u8]) -> usize { s.len() }
"#,
    );
}

/// A contract that calls what nobody knows is not read, and nobody who calls the function believes
/// what it says. That a text has no elements is so for one that is given as well.
#[test]
fn a_contract_that_calls_what_is_not_known_is_not_read() {
    let source = r#"
/// ensures: f(ret)
/// decreases: n
fn lies(n: u8, f: &dyn Fn(u8) -> bool) -> u8 { if n == 0 { 0 } else { lies(n - 1, f) } }
/// ensures: ret == 5
pub fn believes(n: u8) -> u8 { lies(n, &|x| x == 5) }
/// requires: f(0) > 0
fn divides(f: impl Fn(u8) -> u8) -> u8 { 100 / f(0) }
/// ensures: ret == 14
pub fn by_seven() -> u8 { divides(|x| x + 7) }
/// ensures: true
pub fn by_nothing() -> u8 { divides(|x| x) }
fn twice(x: u8) -> u8 { x.wrapping_mul(2) }
/// ensures: twice(3) == 6
pub fn number(twice: u8) -> u8 { twice }
/// ensures: twice(3) == 6
pub fn of_the_crate() -> u8 { twice(0) }
/// ensures: s.is_empty() || ret == s[0]
pub fn first(s: &str) -> u8 { if s.is_empty() { 0 } else { s.as_bytes()[0] } }
/// ensures: s.is_empty() || ret == s[0]
pub fn owned(s: String) -> u8 { if s.is_empty() { 0 } else { s.as_bytes()[0] } }
"#;
    let Some(outcomes) = verify_all_src(source) else { return };
    let unread = [
        ("lies", "what `f` does is not known"),
        ("divides", "what `f` does is not known"),
        ("number", "what `twice` does is not known"),
        ("first", "`s` is a text"),
        ("owned", "`s` is a text"),
    ];
    for (name, why) in unread {
        match pick(&outcomes, name) {
            FnOutcome::Skipped { reason } => assert!(reason.contains(why), "{name}: {reason}"),
            o => panic!("`{name}` cannot be read, got: {o}"),
        }
    }
    for name in ["by_seven", "of_the_crate"] {
        assert!(pick(&outcomes, name).is_verified(), "{name}: {}", pick(&outcomes, name));
    }
    for name in ["believes", "by_nothing"] {
        let o = pick(&outcomes, name);
        assert!(matches!(o, FnOutcome::Failed { .. }), "{name}: {o}");
    }
}

/// What `as_bytes()` gives has elements where it was declared to have them, and a text has none.
#[test]
fn bytes_of_a_text_are_a_sequence_where_they_are_declared_as_one() {
    sorted(
        r#"
pub struct Lines<'a> { text: &'a str, bytes: &'a [u8] }
/// ensures: ret.bytes.len() == s.len() && (0..s.len()).all(|i| ret.bytes[i] == s.as_bytes()[i])
pub fn new(s: &str) -> Lines<'_> { Lines { text: s, bytes: s.as_bytes() } }
/// ensures: (0..ret.bytes.len()).all(|i| ret.bytes[i] < 128)
pub fn new_cannot_prove_this(s: &str) -> Lines<'_> { Lines { text: s, bytes: s.as_bytes() } }
impl Lines<'_> { pub fn both(&self) -> usize { self.text.len() / 2 + self.bytes.len() / 2 } }
"#,
    );
}

/// The lexer of an assembler: it keeps the text and its bytes, and cuts the one where the other
/// says that a word ends.
#[test]
fn a_text_is_cut_where_its_bytes_say_that_a_word_ends() {
    sorted(
        r#"
/// invariant: self.source.len() == self.bytes.len()
/// invariant: (0..self.bytes.len()).all(|i| self.bytes[i] >= 128 || self.source.as_bytes()[i] == self.bytes[i])
pub struct Lexer<'a> { source: &'a str, bytes: &'a [u8], pos: usize }
impl<'a> Lexer<'a> {
    pub fn new(source: &'a str) -> Self { Lexer { source, bytes: source.as_bytes(), pos: 0 } }
    /// requires: self.pos < self.bytes.len() && self.bytes[self.pos] < 128
    /// ensures: self.source.is_char_boundary(self.pos + 1)
    pub fn after(&self) {}
    /// requires: self.pos <= end && end <= self.bytes.len() && self.source.is_char_boundary(self.pos)
    /// requires: (self.pos..end).all(|k| self.bytes[k] < 128)
    /// ensures: self.source.is_char_boundary(end)
    pub fn all(&self, end: usize) {}
    /// requires: self.pos <= end && end <= self.bytes.len() && self.source.is_char_boundary(self.pos)
    /// requires: (self.pos..end).all(|k| self.bytes[k] < 129)
    /// ensures: self.source.is_char_boundary(end)
    pub fn all_cannot_prove_this(&self, end: usize) {}
    /// requires: self.source.is_char_boundary(self.pos)
    pub fn digits(&mut self) -> &'a str {
        let from = self.pos;
        self.go_on_is_not_known(|b| b.is_ascii_digit());
        &self.source[from..self.pos]
    }
    /// requires: self.source.is_char_boundary(self.pos)
    pub fn until(&mut self) -> &'a str {
        let from = self.pos;
        self.go_on_is_not_known(|b| b != b')');
        &self.source[from..self.pos]
    }
    /// requires: self.source.is_char_boundary(self.pos)
    pub fn until_cannot_prove_this(&mut self) -> &'a str {
        let from = self.pos;
        self.go_on_is_not_known(|b| b != 200);
        &self.source[from..self.pos]
    }
    /// invariant: self.pos <= pos && (pos <= bytes.len() || pos == self.pos)
    /// invariant: (self.pos..pos).all(|k| more(bytes[k]))
    fn go_on_is_not_known(&mut self, more: impl Fn(u8) -> bool) {
        let bytes = self.bytes;
        let mut pos = self.pos;
        while pos < bytes.len() && more(bytes[pos]) { pos += 1; }
        self.pos = pos;
    }
}
"#,
    );
}
