//! Loops that make a slice shorter, `rest = &rest[1..]`, with nothing written over them.
//!
//! The random ones are run on every short input and on some that are longer than a loop is
//! unrolled for. What they gave says whether a contract holds.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{Dice, agrees, compile_and_run, none_is_proved, rustc, sweep, told_apart};
use std::fmt::Write;

#[test]
fn a_slice_that_a_loop_shortens_is_a_part_of_what_it_was() {
    told_apart(
        r#"
spec! { ensures: ret <= s.len() }
pub fn zeros(s: &[u8]) -> usize {
    let (mut rest, mut n) = (s, 0);
    while let [first, tail @ ..] = rest {
        if *first == 0 { n += 1; }
        rest = tail;
    }
    n
}
spec! { ensures: true }
pub fn in_words(s: &[u8]) -> u32 {
    let (mut rest, mut n) = (s, 0u32);
    while rest.len() >= 4 {
        n ^= u32::from_le_bytes([rest[0], rest[1], rest[2], rest[3]]);
        rest = &rest[4..];
    }
    n
}
spec! { ensures: ret.len() <= s.len() && (ret.is_empty() || ret[0] != 32) }
pub fn trimmed(s: &[u8]) -> &[u8] {
    let mut s = s;
    while !s.is_empty() && s[0] == 32 { s = &s[1..]; }
    s
}
spec! { ensures: ret.is_empty() || ret[ret.len() - 1] != 32 }
pub fn trimmed_behind(s: &[u8]) -> &[u8] {
    let mut s = s;
    while let [head @ .., 32] = s { s = head; }
    s
}
spec! { ensures: ret == s.len() }
pub fn counted(s: &[u8]) -> usize {
    let (mut rest, mut n) = (s, 0);
    while !rest.is_empty() { rest = &rest[1..]; n += 1; }
    n
}
spec! { ensures: true }
pub fn cleared(s: &mut [u8]) {
    let mut rest = s;
    while !rest.is_empty() {
        let (a, b) = rest.split_at_mut(1);
        a[0] = 0;
        rest = b;
    }
}
spec! { ensures: ret == s.len() }
pub fn filled(s: &mut [u8]) -> usize {
    let n = s.len();
    let mut rest = &mut *s;
    while let [a, b @ ..] = rest { *a = 1; rest = b; }
    if s.len() != n { unreachable!() }
    n
}

spec! { ensures: ret < s.len() }
pub fn zeros_cannot_prove_this(s: &[u8]) -> usize {
    let (mut rest, mut n) = (s, 0);
    while let [first, tail @ ..] = rest {
        if *first == 0 { n += 1; }
        rest = tail;
    }
    n
}
spec! { ensures: true }
pub fn in_words_cannot_prove_this(s: &[u8]) -> u32 {
    let (mut rest, mut n) = (s, 0u32);
    while rest.len() >= 3 {
        n ^= u32::from_le_bytes([rest[0], rest[1], rest[2], rest[3]]);
        rest = &rest[3..];
    }
    n
}
spec! { ensures: ret.is_empty() || ret[0] == 32 }
pub fn trimmed_cannot_prove_this(s: &[u8]) -> &[u8] {
    let mut s = s;
    while !s.is_empty() && s[0] == 32 { s = &s[1..]; }
    s
}
spec! { ensures: s.len() == 0 || s[0] == old(s[0]) }
pub fn cleared_cannot_prove_this(s: &mut [u8]) {
    let mut rest = &mut s[..];
    while !rest.is_empty() { rest[0] = 0; rest = &mut rest[1..]; }
}
spec! { ensures: ret == 0 }
pub fn filled_cannot_prove_this(s: &mut [u8]) -> u8 {
    if s.is_empty() { return 0; }
    s[0] = 0;
    let mut rest = &mut *s;
    while let [a, b @ ..] = rest { *a = 1; rest = b; }
    s[0]
}
spec! { ensures: (0..s.len()).all(|k| s[k] == 0) }
pub fn cleared_in_part_cannot_prove_this(s: &mut [u8]) {
    let mut rest = &mut s[..];
    while rest.len() > 1 { rest[0] = 0; rest = &mut rest[1..]; }
}
"#,
    );
}

#[test]
fn a_text_that_a_loop_shortens_is_cut_between_characters() {
    told_apart(
        r#"
spec! { ensures: ret <= s.len() }
pub fn commas(s: &str) -> usize {
    let (mut rest, mut n) = (s, 0);
    while let Some(at) = rest.find(',') { n += 1; rest = &rest[at + 1..]; }
    n
}
spec! { ensures: ret.is_empty() || ret.starts_with('x') }
pub fn up_to(s: &str) -> &str {
    let mut rest = s;
    while let Some(c) = rest.chars().next() {
        if c == 'x' { break; }
        rest = &rest[c.len_utf8()..];
    }
    rest
}
spec! { ensures: true }
pub fn of_bytes(s: &str) -> u32 {
    let (mut rest, mut n) = (s.as_bytes(), 0u32);
    while let [a, b, tail @ ..] = rest { n = n.wrapping_add((*a ^ *b) as u32); rest = tail; }
    n
}

spec! { ensures: ret.is_ascii() }
pub fn up_to_cannot_prove_this(s: &str) -> &str {
    let mut rest = s;
    while let Some(c) = rest.chars().next() {
        if c == 'x' { break; }
        rest = &rest[c.len_utf8()..];
    }
    rest
}
spec! { ensures: true }
pub fn by_bytes_cannot_prove_this(s: &str) -> usize {
    let (mut rest, mut n) = (s, 0);
    while !rest.is_empty() { rest = &rest[1..]; n += 1; }
    n
}
spec! { ensures: true }
pub fn of_bytes_cannot_prove_this(s: &str) -> &str {
    let mut rest = s.as_bytes();
    while rest.len() > 3 { rest = &rest[1..]; }
    core::str::from_utf8(rest).unwrap()
}
"#,
    );
}

#[test]
fn a_struct_can_hold_what_is_left() {
    told_apart(
        r#"
pub struct Reader<'a> { pub rest: &'a [u8], pub at: usize }
spec! {
    requires: r.at < 1000 && r.rest.len() < 1000,
    ensures: r.at + r.rest.len() == old(r.at) + old(r.rest.len()),
}
pub fn skip(r: &mut Reader) {
    while let [0, tail @ ..] = r.rest { r.rest = tail; r.at += 1; }
}
spec! { ensures: ret == s.len() }
pub fn by_hand(s: &[u8]) -> usize {
    let (mut rest, mut n) = (s, 0);
    spec! { invariant: n + rest.len() == s.len(), variant: rest.len() }
    while !rest.is_empty() { rest = &rest[1..]; n += 1; }
    n
}

spec! {
    requires: r.at < 1000 && r.rest.len() < 1000,
    ensures: r.at + r.rest.len() == old(r.at) + old(r.rest.len()),
}
pub fn skip_cannot_prove_this(r: &mut Reader) {
    while let [0, _, tail @ ..] = r.rest { r.rest = tail; r.at += 1; }
}
spec! { ensures: ret == s.len() }
pub fn by_hand_cannot_prove_this(s: &[u8]) -> usize {
    let (mut rest, mut n) = (s, 0);
    spec! { invariant: n + rest.len() == s.len(), variant: rest.len() }
    while rest.len() > 1 { rest = &rest[2..]; n += 1; }
    n
}
"#,
    );
}

/// What the variable leads to is another sequence, or one that is no longer as long.
#[test]
fn a_slice_of_something_else_is_not_a_part_of_it() {
    none_is_proved(
        r#"
spec! { ensures: ret.len() <= a.len() }
pub fn two_cannot_prove_this<'a>(a: &'a [u8], b: &'a [u8]) -> &'a [u8] {
    let (mut rest, mut i) = (a, 0u32);
    while i < 100 { rest = if rest.len() > 3 { &rest[1..] } else { b }; i += 1; }
    rest
}
spec! { ensures: ret.len() <= 3 }
pub fn back_again_cannot_prove_this(s: &[u8]) -> &[u8] {
    let (mut rest, mut i) = (s, 0u32);
    while i < 100 { rest = if rest.len() > 3 { &rest[1..] } else { s }; i += 1; }
    rest
}
spec! { requires: !s.is_empty(), ensures: ret[0] == s[0] }
pub fn moved_cannot_prove_this(s: &[u8]) -> &[u8] {
    let (mut rest, mut i) = (s, 0u32);
    while i < 100 { if rest.len() > 1 { rest = &rest[1..]; } i += 1; }
    rest
}
spec! { requires: v.len() <= 3, ensures: ret <= 3 }
pub fn grown_cannot_prove_this(v: &mut Vec<u8>) -> usize {
    let mut rest: &[u8] = &v[..];
    let (mut last, mut i) = (rest.len(), 0u32);
    while i < 100 { v.push(1); rest = &v[..]; last = rest.len(); i += 1; }
    last
}
spec! { ensures: ret <= 3 }
pub fn replaced_cannot_prove_this(n: usize) -> usize {
    let mut b: Box<[u8]> = vec![1, 2, 3].into_boxed_slice();
    let (mut last, mut i) = (0, 0u32);
    while i < 100 {
        let mut rest = &b[..];
        while rest.len() > 4 { rest = &rest[1..]; }
        last = rest.len();
        b = vec![7; 5].into_boxed_slice();
        i += 1;
    }
    last
}
"#,
    );
}

const WHILE: [&str; 6] = [
    "!r.is_empty()",
    "r.len() > 1",
    "r.len() >= 2 && n < 30",
    "r.len() > 2 && r[0] != 1",
    "!r.is_empty() && r[r.len() - 1] == 0",
    "n < 12",
];

/// What makes it shorter, most of the time.
const CUT: [&str; 13] = [
    "r = r.get(1..).unwrap_or(&[]);",
    "r = &r[..r.len() - r.len().min(1)];",
    "r = &r[r.len() / 2 + r.len() % 2..];",
    "if let [0, t @ ..] | [t @ .., _] = r { r = t; }",
    "if let [_, t @ ..] = r { r = t; }",
    "if let Some((_, t)) = r.split_last() { r = t; }",
    "let (_, b) = r.split_at(r.len().min(1)); r = b;",
    "if r.len() > 1 { r = &r[1..r.len() - 1]; } else { r = &r[r.len()..]; }",
    "r = if r.len() > 1 { &r[2..] } else { &r[..0] };",
    "if n == 1 { r = s; } r = r.get(1..).unwrap_or(&[]);",
    "r = if n % 2 == 0 { r.get(1..).unwrap_or(r) } else { r };",
    "r = other(r, s, n);",
    "r = if r.is_empty() { r } else { &r[1..] };",
];

const DO: [&str; 5] = [
    "if !r.is_empty() && r[0] == 0 { m += 1; }",
    "m = m.max(r.len());",
    "if n < 7 { m = r.len(); }",
    "{ let mut q = r; while let [a, t @ ..] = q { if *a == 1 { m += 1; } q = t; } }",
    "for x in r { if *x == 2 { m = 1; } }",
];

const SAYS: [&str; 18] = [
    "ret.1 <= s.len()",
    "ret.2 <= s.len()",
    "ret.0.len() <= s.len()",
    "ret.1 + ret.0.len() == s.len()",
    "ret.0.is_empty()",
    "ret.0.is_empty() || ret.0[0] == s[0]",
    "ret.0.is_empty() || ret.0[ret.0.len() - 1] == s[s.len() - 1]",
    "ret.0.len() <= 1",
    "ret.2 <= ret.1",
    "ret.0.is_empty() || ret.0[0] == 1",
    "s.len() < 3 || ret.1 >= 1",
    "ret.0.len() + 1 >= s.len()",
    "ret.1 == 0 || ret.0.len() < s.len()",
    "ret.0.len() < 2 || ret.0[1] == s[1]",
    "(0..ret.0.len()).all(|k| ret.0[k] == 0)",
    "ret.2 == 0 || !s.is_empty()",
    "ret.1 <= 2 * s.len()",
    "ret.1 <= 12",
];

const OTHER: &str = "fn other<'a>(r: &'a [u8], s: &'a [u8], n: usize) -> &'a [u8] {
    if n == 2 && r.len() > 1 { &s[1..2] } else if r.is_empty() { r } else { &r[1..] }
}
";

/// The inputs: everything that is short, and some that take more rounds.
const INPUTS: &str = "fn holds(f: fn(&[u8]) -> (&[u8], usize, usize), says: fn(&[u8], (&[u8], usize, usize)) -> bool) -> bool {
    let mut all: Vec<Vec<u8>> = vec![vec![]];
    let mut i = 0;
    while all[i].len() < 5 {
        for x in 0..3 { let mut v = all[i].clone(); v.push(x); all.push(v); }
        i += 1;
    }
    let mut x = 1u32;
    for n in 0..1500 {
        let v = (0..6 + n % 13).map(|_| {
            x = x.wrapping_mul(1664525).wrapping_add(1013904223);
            match (n / 13 % 4, x >> 24) { (k, 0..200) => k as u8, (_, y) => (y % 3) as u8 }
        });
        all.push(v.collect());
    }
    all.iter().all(|s| std::panic::catch_unwind(|| says(s, f(s))).unwrap_or(false))
}
";

struct Program {
    body: String,
    says: &'static str,
}

impl Program {
    fn new(dice: &mut Dice) -> Program {
        let mut body = String::from("let mut r = s;\n    let (mut n, mut m) = (0usize, 0usize);\n");
        let cut = dice.pick(&CUT);
        let mut all = vec!["n += 1;", cut];
        all.extend((0..dice.roll(3)).map(|_| dice.pick(&DO)));
        let _ =
            write!(body, "    while {} {{\n        if n > 40 {{ break; }}\n", dice.pick(&WHILE));
        while !all.is_empty() {
            let _ = writeln!(body, "        {}", all.swap_remove(dice.roll(all.len())));
        }
        Program { body: body + "    }\n    (r, n, m)\n", says: dice.pick(&SAYS) }
    }

    fn text(&self, i: usize) -> String {
        format!("pub fn f{i}(s: &[u8]) -> (&[u8], usize, usize) {{\n    {}}}\n", self.body)
    }

    fn checked(&self, i: usize) -> String {
        format!("/// requires: s.len() < 19\n/// ensures: {}\n{}", self.says, self.text(i))
    }
}

#[test]
fn random_slices_are_shortened_as_they_are() {
    let Some(rustc) = rustc() else {
        eprintln!("skipped: no compiler");
        return;
    };
    let (seed, cases, mut dice) = sweep(60);
    let programs: Vec<Program> = (0..cases).map(|_| Program::new(&mut dice)).collect();
    let dir = std::env::temp_dir().join(format!("verif-spans-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let run: Vec<String> = programs.iter().enumerate().map(|(i, p)| p.text(i)).collect();
    let rows = compile_and_run(&rustc, &dir, &format!("{OTHER}{INPUTS}"), &run, |i| {
        format!("print!(\"{{}}\", holds(f{i}, |s, ret| {}));\n", programs[i].says)
    });
    assert_eq!(rows.len(), programs.len(), "all of them compile");

    let (mut text, mut wanted) = (OTHER.to_string(), Vec::new());
    for (&i, row) in &rows {
        text += &programs[i].checked(i);
        wanted.push((format!("f{i}"), i, row == "true"));
    }
    agrees(&dir, &text, &wanted, |i| programs[i].checked(i));
}
