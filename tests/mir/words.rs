//! What is done with a text, chosen by nobody, against the machine that does it.
//!
//! As the chains of iterators (`chains::`), with a `&str`: characters of one to four bytes, and
//! patterns that are characters, texts, sets and closures. An index that is inside a character
//! panics, and a function that panics on one of its inputs must never be verified.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{Dice, SPEC, agrees_within, compile_and_run, rustc, sweep};
use std::fmt::Write;

/// How a result is said in a contract.
const SAYS: &str = r#"
trait Says { fn says(&self, at: &str) -> String; }
impl Says for usize { fn says(&self, at: &str) -> String { format!("{at} == {self}") } }
impl Says for u8 { fn says(&self, at: &str) -> String { format!("{at} == {self}") } }
impl Says for i8 { fn says(&self, at: &str) -> String { format!("{at} == {self}") } }
impl Says for u32 { fn says(&self, at: &str) -> String { format!("{at} == {self}") } }
impl Says for i64 { fn says(&self, at: &str) -> String { format!("{at} == {self}") } }
impl Says for bool { fn says(&self, at: &str) -> String { format!("{at} == {self}") } }
impl Says for char { fn says(&self, at: &str) -> String { format!("{at} as u32 == {}", *self as u32) } }
impl Says for &str {
    fn says(&self, at: &str) -> String {
        let all = self.bytes().enumerate().map(|(i, x)| format!(" && {at}.as_bytes()[{i}] == {x}"));
        format!("{at}.len() == {}{}", self.len(), all.collect::<String>())
    }
}
impl Says for String { fn says(&self, at: &str) -> String { self.as_str().says(at) } }
impl<T: Says> Says for Option<T> {
    fn says(&self, at: &str) -> String {
        match self {
            None => format!("{at}.is_none()"),
            Some(x) => format!("{at}.is_some() && {}", x.says(&format!("{at}.unwrap()"))),
        }
    }
}
impl<A: Says, B: Says> Says for (A, B) {
    fn says(&self, at: &str) -> String {
        format!("({} && {})", self.0.says(&format!("{at}.0")), self.1.says(&format!("{at}.1")))
    }
}
"#;

/// A text, or a part of one.
const TEXTS: [&str; 22] = [
    "s",
    "s",
    "s",
    "t",
    "s.trim()",
    "s.trim_start()",
    "s.trim_end()",
    "s.trim_matches('a')",
    "s.trim_start_matches(@)",
    "s.trim_end_matches(@)",
    "&s[k..]",
    "&s[..k]",
    "s.get(k..).unwrap_or(t)",
    "s.strip_prefix(@).unwrap_or(s)",
    "s.strip_suffix(@).unwrap_or(s)",
    "s.split_once(@).map_or(t, |(a, _)| a)",
    "s.rsplit_once(@).map_or(t, |(_, b)| b)",
    "s.split(@).nth(k).unwrap_or(t)",
    "s.split_whitespace().last().unwrap_or(t)",
    "s.lines().nth(k).unwrap_or(t)",
    "s.find(@).map_or(t, |i| &s[i..])",
    "s.split_at(k).1",
];

/// What can stand for `@`.
const PATTERNS: [&str; 14] = [
    "' '",
    "'a'",
    "'é'",
    "'\\n'",
    "'😀'",
    "\"a\"",
    "\"aa\"",
    "\"é\"",
    "\"a b\"",
    "['a', 'é']",
    "&[' ', 'b'][..]",
    "|c: char| c.is_whitespace()",
    "|c: char| !c.is_ascii()",
    "char::is_whitespace",
];

/// What is asked of it, and the type of the answer.
const ENDS: [(&str, &str); 72] = [
    ("w.len()", "usize"),
    ("w.is_empty()", "bool"),
    ("w.chars().count()", "usize"),
    ("w.chars().next()", "Option<char>"),
    ("w.chars().last()", "Option<char>"),
    ("w.chars().next_back()", "Option<char>"),
    ("w.chars().nth(k)", "Option<char>"),
    ("w.chars().rev().nth(1)", "Option<char>"),
    ("w.chars().any(|c| c == 'a')", "bool"),
    ("w.chars().all(|c| c.is_ascii())", "bool"),
    ("w.chars().filter(|c| *c == 'a').count()", "usize"),
    ("w.chars().position(|c| c == 'é')", "Option<usize>"),
    ("w.chars().map(|c| c.len_utf8()).sum()", "usize"),
    ("w.chars().rev().collect()", "String"),
    ("w.chars().filter(|c| *c != 'a').collect()", "String"),
    ("w.chars().zip(t.chars()).filter(|(a, b)| a == b).count()", "usize"),
    ("w.char_indices().last()", "Option<(usize, char)>"),
    ("w.char_indices().nth(k)", "Option<(usize, char)>"),
    ("w.char_indices().rev().find(|(_, c)| *c == 'a').map(|(i, _)| i)", "Option<usize>"),
    ("{ let mut c = w.chars(); c.next(); c.as_str() }", "&'a str"),
    ("{ let mut c = w.chars(); c.next(); c.next_back(); c.as_str() }", "&'a str"),
    (
        "{ let mut n = 0; for c in w.chars() { if c == 'a' { break; } n += c.len_utf8(); } n }",
        "usize",
    ),
    ("w.bytes().filter(|b| *b == b'a').count()", "usize"),
    ("w.bytes().next()", "Option<u8>"),
    ("w.is_char_boundary(k)", "bool"),
    ("w.is_ascii()", "bool"),
    ("w.contains(@)", "bool"),
    ("w.find(@)", "Option<usize>"),
    ("w.find(@)", "Option<usize>"),
    ("w.rfind(@)", "Option<usize>"),
    ("w.starts_with(@)", "bool"),
    ("w.ends_with(@)", "bool"),
    ("w.starts_with(t)", "bool"),
    ("w.strip_prefix(@)", "Option<&'a str>"),
    ("w.strip_suffix(@)", "Option<&'a str>"),
    ("w.split_once(@)", "Option<(&'a str, &'a str)>"),
    ("w.rsplit_once(@)", "Option<(&'a str, &'a str)>"),
    ("w.split(@).count()", "usize"),
    ("w.split(@).next()", "Option<&'a str>"),
    ("w.split(@).last()", "Option<&'a str>"),
    ("w.split(@).rev().nth(1)", "Option<&'a str>"),
    ("w.rsplit(@).nth(1)", "Option<&'a str>"),
    ("w.splitn(k, @).last()", "Option<&'a str>"),
    ("w.rsplitn(2, @).last()", "Option<&'a str>"),
    ("w.split_terminator(@).last()", "Option<&'a str>"),
    ("w.split_terminator(@).count()", "usize"),
    ("w.split_inclusive(@).last()", "Option<&'a str>"),
    ("w.split_inclusive(@).count()", "usize"),
    ("w.split_whitespace().count()", "usize"),
    ("w.split_ascii_whitespace().nth(1)", "Option<&'a str>"),
    ("w.lines().count()", "usize"),
    ("w.lines().last()", "Option<&'a str>"),
    ("w.matches(@).count()", "usize"),
    ("w.match_indices(@).last()", "Option<(usize, &'a str)>"),
    ("w.parse::<u8>().ok()", "Option<u8>"),
    ("w.parse::<i8>().ok()", "Option<i8>"),
    ("w.trim().parse::<i64>().ok()", "Option<i64>"),
    ("u32::from_str_radix(w, 16).ok()", "Option<u32>"),
    ("w.parse::<char>().ok()", "Option<char>"),
    ("w.parse::<bool>().is_ok()", "bool"),
    ("w.to_ascii_uppercase()", "String"),
    ("w.eq_ignore_ascii_case(t)", "bool"),
    ("w < t", "bool"),
    ("w.to_string() + t", "String"),
    ("format!(\"{w}-{t}\")", "String"),
    ("format!(\"{}{k}: {w}\", 'é')", "String"),
    ("k.to_string() + w", "String"),
    ("format!(\"{:?}/{}\", k == 1, -(w.len() as i64))", "String"),
    ("w.to_owned() + &w.len().to_string()", "String"),
    ("format!(\"{k}\").parse::<u8>().ok()", "Option<u8>"),
    ("w.char_indices().map(|(i, _)| i).max()", "Option<usize>"),
    ("std::str::from_utf8(&s.as_bytes()[k..]).map_or(t, |x| x)", "&'a str"),
];

/// What is done with a `String` in place, which is what is given back.
const CHANGES: [&str; 12] = [
    "o.push('é');",
    "o.push('a');",
    "o.push_str(t);",
    "o.pop();",
    "o.truncate(k);",
    "o.insert(k, 'é');",
    "o.insert_str(k, t);",
    "o.remove(k);",
    "o.clear();",
    "o += t;",
    "o.make_ascii_uppercase();",
    "let _ = o.split_off(k);",
];

const LETTERS: [&str; 14] =
    ["a", "a", "a", " ", " ", "b", "é", "é", "\n", "\r\n", "1", "7", "-", "😀"];
const NUMBERS: [&str; 12] =
    ["0", "7", "42", "-1", "+5", "255", "256", "-128", "-129", "-", "+", "0012"];

fn word(dice: &mut Dice) -> String {
    match dice.roll(5) {
        0 => NUMBERS[dice.roll(NUMBERS.len())].into(),
        _ => (0..dice.roll(6)).map(|_| LETTERS[dice.roll(LETTERS.len())]).collect(),
    }
}

/// The arguments of one run.
struct Input {
    s: String,
    t: String,
    k: usize,
}

impl Input {
    fn is(&self) -> String {
        let all = |name: &str, of: &str| {
            let of = of.as_bytes();
            match of {
                [x, ..] if of.len() > 14 => {
                    let each = format!("{name}.as_bytes().iter().all(|x| *x == {x})");
                    format!("{name}.len() == {} && {each}", of.len())
                }
                _ => {
                    let each = of.iter().enumerate();
                    let each = each.map(|(i, x)| format!(" && {name}.as_bytes()[{i}] == {x}"));
                    format!("{name}.len() == {}{}", of.len(), each.collect::<String>())
                }
            }
        };
        format!("({} && {} && k == {})", all("s", &self.s), all("t", &self.t), self.k)
    }
}

/// How many inputs each program gets.
const INPUTS: usize = 6;

/// The body and what it returns.
fn program(dice: &mut Dice) -> (String, String) {
    let filled =
        |dice: &mut Dice, text: &str| text.replacen('@', PATTERNS[dice.roll(PATTERNS.len())], 1);
    let text = TEXTS[dice.roll(TEXTS.len())];
    let text = filled(dice, text);
    if dice.roll(6) == 0 {
        let changes: Vec<&str> =
            (0..1 + dice.roll(3)).map(|_| CHANGES[dice.roll(CHANGES.len())]).collect();
        let changes = changes.join(" ");
        return (
            format!("let mut o = String::from({text});\n    {changes}\n    o"),
            "String".into(),
        );
    }
    let (end, ret) = ENDS[dice.roll(ENDS.len())];
    (format!("let w: &'a str = {text};\n    {}", filled(dice, end)), ret.into())
}

#[test]
fn random_texts_give_what_the_verifier_says() {
    let Some(rustc) = rustc() else {
        eprintln!("skipped: no compiler");
        return;
    };
    let (seed, cases, mut dice) = sweep(12);
    // The first is too long to be gone through character by character.
    let mut inputs = vec![Input { s: "a".repeat(20), t: "a".repeat(19), k: 18 }];
    inputs.resize_with(INPUTS, || Input {
        s: word(&mut dice),
        t: word(&mut dice),
        k: dice.roll(4),
    });
    let programs: Vec<(String, String)> = (0..cases).map(|_| program(&mut dice)).collect();
    let function = |name: &str, i: usize| {
        let (body, ret) = &programs[i];
        format!(
            "#[allow(unused_mut)]\npub fn {name}<'a>(s: &'a str, t: &'a str, k: usize) -> {ret} \
             {{\n    {body}\n}}\n"
        )
    };

    let dir = std::env::temp_dir().join(format!("verif-texts-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let texts: Vec<String> = (0..programs.len()).map(|i| function(&format!("f{i}"), i)).collect();
    let rows = compile_and_run(&rustc, &dir, SAYS, &texts, |i| {
        let each = inputs.iter().map(|Input { s, t, k }| {
            format!(
                "match std::panic::catch_unwind(|| f{i}({s:?}, {t:?}, {k})) {{ \
                 Ok(v) => print!(\"{{}};\", v.says(\"ret\")), Err(_) => print!(\"panics;\") }}\n"
            )
        });
        each.collect()
    });

    let mut text = SPEC.to_string();
    // What each function is, and whether it may be verified.
    let mut wanted: Vec<(String, usize, bool)> = Vec::new();
    let mut add = |name: String, i: usize, may: bool, of: &[&Input], ensures: &[String]| {
        let any: Vec<String> = of.iter().map(|x| x.is()).collect();
        let _ = writeln!(text, "/// requires: {}", any.join(" || "));
        ensures.iter().for_each(|e| text += &format!("/// ensures: {e}\n"));
        text += &function(&name, i);
        wanted.push((name, i, may));
    };
    for (&i, row) in &rows {
        let says = row.trim_end_matches(';').split(';');
        let runs: Vec<(&Input, &str)> =
            inputs.iter().zip(says).filter(|(_, says)| *says != "panics").collect();
        if runs.len() < inputs.len() {
            add(
                format!("panics{i}"),
                i,
                false,
                &inputs.iter().collect::<Vec<_>>(),
                &["true".into()],
            );
        }
        let of: Vec<&Input> = runs.iter().map(|r| r.0).collect();
        if of.is_empty() {
            continue;
        }
        let good: Vec<_> =
            runs.iter().map(|(x, says)| format!("!{} || ({says})", x.is())).collect();
        add(format!("good{i}"), i, true, &of, &good);
        let (x, says) = runs[(i + seed as usize) % runs.len()];
        add(format!("bad{i}"), i, false, &of, &[format!("!{} || !({says})", x.is())]);
    }
    agrees_within(12, &dir, &text, &wanted, |i| format!("{}\nrust: {}", programs[i].0, rows[&i]));
}
