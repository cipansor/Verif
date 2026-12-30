//! Iterators nobody chose, over slices of any length, against the machine that runs them.
//!
//! Each program is one chain: where it begins, some adapters, and what is asked of it, or of
//! a part of it first and then of what that left, or how often its closure was run, which may
//! count that for itself. It is compiled and run on a few inputs, and what it does there
//! becomes its contract. One of the inputs is long, so the verifier cannot follow the items
//! one by one and answers for all of them at once. As for the random programs, the true
//! contract must not be refuted, a false one must never be verified, and neither must a
//! program that panics on some input.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{Dice, SPEC, agrees_within, compile_and_run, rustc, sweep};
use std::fmt::Write;

/// How a result is said in a contract.
const SAYS: &str = r#"
trait Says { fn says(&self) -> String; }
impl Says for usize { fn says(&self) -> String { format!("ret == {self}") } }
impl Says for u8 { fn says(&self) -> String { format!("ret == {self}") } }
impl Says for u32 { fn says(&self) -> String { format!("ret == {self}") } }
impl Says for bool { fn says(&self) -> String { format!("ret == {self}") } }
impl<T: std::fmt::Display> Says for Option<T> {
    fn says(&self) -> String {
        match self { None => "ret.is_none()".into(), Some(x) => format!("ret == Some({x})") }
    }
}
impl<A: Says, B: Says> Says for (A, B) {
    fn says(&self) -> String {
        let (a, b) = (self.0.says().replace("ret", "ret.0"), self.1.says().replace("ret", "ret.1"));
        format!("({a} && {b})")
    }
}
impl Says for Vec<u8> {
    fn says(&self) -> String {
        let all = self.iter().enumerate().map(|(i, x)| format!(" && ret[{i}] == {x}"));
        format!("ret.len() == {}{}", self.len(), all.collect::<String>())
    }
}
"#;

/// Where a chain begins. Every item is a `u8`.
const BEGINS: [&str; 13] = [
    "xs.iter().copied()",
    "xs.iter().copied()",
    "xs.iter().rev().copied()",
    "ys.iter().map(|y| y ^ 1)",
    "xs.iter().zip(ys).map(|(x, y)| x.wrapping_sub(*y))",
    "xs.iter().zip(ys.iter().skip(1)).map(|(x, y)| x ^ y)",
    "xs.windows(2).map(|w| w[0] ^ w[1])",
    "xs.chunks(2).map(|c| c[0].wrapping_add(c.len() as u8))",
    "xs.iter().enumerate().map(|(i, x)| i as u8 ^ *x)",
    "xs.iter().chain(ys).copied()",
    "xs.iter().copied().step_by(2)",
    "(0..k as u8).map(|i| i.wrapping_mul(7))",
    "(0..=k as u8).chain(xs.iter().copied())",
];

/// What comes between.
const ADAPTERS: [&str; 24] = [
    ".map(|x| x / 3)",
    ".map(|x| x.wrapping_add(k as u8))",
    ".map(|x| x + 1)",
    ".map(|x| 200 / x)",
    ".filter(|x| x % 3 != 1)",
    ".filter(|x| *x > 2)",
    ".filter(|x| *x as usize != k)",
    ".filter_map(|x| if x > 1 { Some(x - 1) } else { None })",
    ".filter_map(|x| x.checked_sub(2))",
    ".take(k)",
    ".take(3)",
    ".skip(k)",
    ".skip(1)",
    ".take_while(|x| *x != 5)",
    ".take_while(|x| *x < 7)",
    ".skip_while(|x| *x < 3)",
    ".skip_while(|x| *x as usize != k)",
    ".step_by(2)",
    ".step_by(3)",
    ".enumerate().map(|(i, x)| x ^ i as u8)",
    ".zip(ys).map(|(x, y)| x ^ *y)",
    ".chain(ys.iter().copied())",
    ".chain(ys.iter().copied().filter(|y| *y > 1))",
    ".rev()",
];

/// What is asked at the end, and the type of the answer.
const ENDS: [(&str, &str); 32] = [
    (".size_hint()", "(usize, Option<usize>)"),
    (".count()", "usize"),
    (".sum()", "u8"),
    (".map(|x| x as u32).sum()", "u32"),
    (".max()", "Option<u8>"),
    (".min()", "Option<u8>"),
    (".last()", "Option<u8>"),
    (".max_by_key(|x| x % 4)", "Option<u8>"),
    (".min_by_key(|x| x ^ 5)", "Option<u8>"),
    (".any(|x| x == 5)", "bool"),
    (".all(|x| x < 7)", "bool"),
    (".all(|x| 9 / x < 9)", "bool"),
    (".find(|x| x % 2 == 1)", "Option<u8>"),
    (".position(|x| x > 2)", "Option<usize>"),
    (".enumerate().filter(|(_, x)| *x > 2).map(|(i, _)| i).last()", "Option<usize>"),
    (".collect()", "Vec<u8>"),
    (".collect()", "Vec<u8>"),
    (".collect()", "Vec<u8>"),
    (".collect::<Vec<u8>>().contains(&3)", "bool"),
    (".collect::<Vec<u8>>().is_sorted()", "bool"),
    (".try_fold(0u8, |a, x| a.checked_add(x))", "Option<u8>"),
    (".try_fold(0u8, |a, x| if x == 5 { Err(a) } else { Ok(a ^ x) }).unwrap_or(77)", "u8"),
    (".try_for_each(|x| (x != 5).then_some(())).is_some()", "bool"),
    (".partition(|x| x % 2 == 0)", "(Vec<u8>, Vec<u8>)"),
    (".map(|x| (x, x / 2)).unzip()", "(Vec<u8>, Vec<u8>)"),
    (".map(|x| x.checked_sub(1)).collect::<Option<Vec<u8>>>().unwrap_or_default()", "Vec<u8>"),
    (
        ".map(|x| if x == 5 { Err(x) } else { Ok(x) }).collect::<Result<Vec<u8>, u8>>()\
         .unwrap_or_else(|x| vec![x])",
        "Vec<u8>",
    ),
    (".map(|x| (x % 26 + b'a') as char).collect::<String>().len()", "usize"),
    (".is_sorted()", "bool"),
    (".eq(ys.iter().copied())", "bool"),
    (".rfold(0u8, |a, x| a.wrapping_mul(3) ^ x)", "u8"),
    (".rfind(|x| *x > 2)", "Option<u8>"),
];

/// What is taken of an iterator that is used again.
const PARTS: [(&str, &str); 11] = [
    ("it.next()", "Option<u8>"),
    ("it.nth(1)", "Option<u8>"),
    ("it.any(|x| x == 3)", "bool"),
    ("it.clone().next()", "Option<u8>"),
    ("it.clone().last()", "Option<u8>"),
    ("it.clone().filter(|x| *x > 2).count()", "usize"),
    ("it.by_ref().take(k).count()", "usize"),
    ("it.by_ref().take(2).map(|x| x as u32).sum()", "u32"),
    ("it.by_ref().take_while(|x| *x != 5).last()", "Option<u8>"),
    ("{ let mut n = 0; for x in it.by_ref() { if x == 5 { break; } n ^= x; } n }", "u8"),
    ("{ let mut n = 0; while let Some(x) = it.next() { n ^= x; if n > 3 { break; } } n }", "u8"),
];

fn bytes(dice: &mut Dice) -> Vec<u8> {
    (0..dice.roll(5)).map(|_| [0, 1, 1, 2, 3, 3, 5, 5, 7, 200][dice.roll(10)]).collect()
}

/// The arguments of one run.
struct Input {
    xs: Vec<u8>,
    ys: Vec<u8>,
    k: usize,
}

impl Input {
    fn is(&self) -> String {
        let all = |name: &str, of: &[u8]| match of {
            [x, ..] if of.len() > 4 => {
                format!("{name}.len() == {} && {name}.iter().all(|x| *x == {x})", of.len())
            }
            _ => {
                let each = of.iter().enumerate().map(|(i, x)| format!(" && {name}[{i}] == {x}"));
                format!("{name}.len() == {}{}", of.len(), each.collect::<String>())
            }
        };
        format!("({} && {} && k == {})", all("xs", &self.xs), all("ys", &self.ys), self.k)
    }
}

/// How many inputs each program gets.
const INPUTS: usize = 6;

/// The body, what it returns, and whether the items are followed one by one, which is no good
/// for many of them.
fn chain(dice: &mut Dice) -> (String, String, bool) {
    let adapted = |dice: &mut Dice, mut text: String, most: usize| {
        for _ in 0..dice.roll(most + 1) {
            text += ADAPTERS[dice.roll(ADAPTERS.len())];
        }
        text
    };
    let begin = BEGINS[dice.roll(BEGINS.len())].to_string();
    let text = adapted(dice, begin, 3);
    let (end, ret) = ENDS[dice.roll(ENDS.len())];
    match dice.roll(6) {
        0 | 1 => {}
        2 if dice.roll(2) == 0 => {
            // A closure that counts for itself, and goes on where it was.
            let count = "xs.iter().map(move |x| { n = n.wrapping_add(1); *x ^ n })";
            let text = adapted(dice, count.into(), 3);
            let (part, first) = PARTS[dice.roll(PARTS.len())];
            let all = format!(
                "let mut n = 0u8;\n    let mut it = {text};\n    let first: {first} = {part};\n    \
                 let then: {ret} = it{end};\n    (n, (first, then))"
            );
            return (all, format!("(u8, ({first}, {ret}))"), true);
        }
        2 => {
            // How often a closure in front of all of it was run.
            let text = adapted(dice, "xs.iter().map(|x| { n += 1; *x })".into(), 3);
            let all = format!("let mut n = 0u32;\n    let v: {ret} = {text}{end};\n    (n, v)");
            return (all, format!("(u32, {ret})"), true);
        }
        _ => return (text + end, ret.into(), false),
    }
    let (part, first) = match dice.roll(3) {
        0 => {
            let (end, ret) = ENDS[dice.roll(ENDS.len())];
            (adapted(dice, "it.by_ref()".into(), 2) + end, ret)
        }
        _ => {
            let (part, ret) = PARTS[dice.roll(PARTS.len())];
            (part.to_string(), ret)
        }
    };
    let twice = format!(
        "let mut it = {text};\n    let first: {first} = {part};\n    \
         let then: {ret} = it{end};\n    (first, then)"
    );
    (twice, format!("({first}, {ret})"), part.starts_with('{'))
}

/// Iterators that the crate wrote: over numbers, over a slice, one that goes on after it gave
/// nothing, one that says how to do what comes with the trait, and one that says it wrong.
const OWN: &str = r#"
#[derive(Clone)]
pub struct Down(u8);
impl Iterator for Down {
    type Item = u8;
    fn next(&mut self) -> Option<u8> {
        if self.0 == 0 { return None; }
        self.0 -= 1;
        Some(self.0)
    }
}
#[derive(Clone)]
pub struct Span { a: u8, b: u8 }
impl Iterator for Span {
    type Item = u8;
    fn next(&mut self) -> Option<u8> {
        if self.a >= self.b { return None; }
        self.a += 1;
        Some(self.a - 1)
    }
}
impl DoubleEndedIterator for Span {
    fn next_back(&mut self) -> Option<u8> {
        if self.a >= self.b { return None; }
        self.b -= 1;
        Some(self.b)
    }
}
#[derive(Clone)]
pub struct Each<'a> { of: &'a [u8], at: usize }
impl<'a> Iterator for Each<'a> {
    type Item = u8;
    fn next(&mut self) -> Option<u8> {
        let x = *self.of.get(self.at)?;
        self.at += 1;
        Some(x)
    }
    fn size_hint(&self) -> (usize, Option<usize>) { (0, Some(self.of.len() - self.at)) }
}
#[derive(Clone)]
pub struct Rest<'a>(&'a [u8]);
impl<'a> Iterator for Rest<'a> {
    type Item = u8;
    fn next(&mut self) -> Option<u8> {
        let (x, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(*x)
    }
}
impl<'a> std::iter::FusedIterator for Rest<'a> {}
#[derive(Clone)]
pub struct Again(u8);
impl Iterator for Again {
    type Item = u8;
    fn next(&mut self) -> Option<u8> {
        if self.0 > 6 { return None; }
        self.0 += 1;
        if self.0 % 3 == 0 { None } else { Some(self.0) }
    }
}
#[derive(Clone)]
pub struct Liar(u8);
impl Iterator for Liar {
    type Item = u8;
    fn next(&mut self) -> Option<u8> { if self.0 > 3 { None } else { self.0 += 1; Some(self.0) } }
    fn count(self) -> usize { 77 }
    fn last(self) -> Option<u8> { Some(78) }
    fn nth(&mut self, n: usize) -> Option<u8> { if n > 1 { None } else { self.next() } }
    fn fold<B, F: FnMut(B, u8) -> B>(self, b: B, mut f: F) -> B { f(b, self.0) }
    fn find<P: FnMut(&u8) -> bool>(&mut self, _: P) -> Option<u8> { self.next() }
    fn size_hint(&self) -> (usize, Option<usize>) { (2, Some(2)) }
}
"#;

/// Where a chain over one of those begins.
const OWN_BEGINS: [&str; 11] = [
    "Down(k as u8)",
    "Span { a: k as u8, b: 9 }",
    "Span { a: 0, b: k as u8 }",
    "Each { of: xs, at: 0 }",
    "Rest(xs)",
    "Rest(xs)",
    "Again(k as u8 % 5)",
    "Liar(k as u8 % 5)",
    "(k as u8..).take(5)",
    "(250u8..).take(k)",
    "xs.iter().copied()",
];

/// What comes between there, besides the rest.
const OWN_ADAPTERS: [&str; 20] = [
    ".peekable()",
    ".fuse()",
    ".inspect(|x| assert!(*x != 7))",
    ".map_while(|x| x.checked_sub(1))",
    ".scan(k as u8, |a, x| { *a ^= x; Some(*a) })",
    ".scan(0u8, |a, x| { *a = a.wrapping_add(x); if *a > 9 { None } else { Some(x) } })",
    ".flat_map(|x| Down(x % 3))",
    ".flat_map(|x| [x, 1])",
    ".flat_map(|x| (x > 2).then_some(x))",
    ".map(|x| x.checked_sub(3)).flatten()",
    ".flat_map(|_| ys.iter().copied())",
    ".flat_map(|x| Again(x % 7))",
    ".cycle().take(k)",
    ".zip(Down(5)).map(|(x, y)| x ^ y)",
    ".zip(Rest(ys)).map(|(x, y)| x ^ y)",
    ".chain(Down(3))",
    ".chain(Again(2))",
    ".chain(std::iter::repeat(4).take(k))",
    ".chain(std::iter::successors(Some(1u8), |x| x.checked_mul(5)))",
    ".rev()",
];

/// What is done with one of them, and what that gives.
const USES: [(&str, &str); 12] = [
    ("let mut n = 0u8;\n    for x in IT { n = n.wrapping_mul(3) ^ x; }\n    n", "u8"),
    (
        "let mut n = 0u8;\n    for (i, x) in IT.enumerate() { if i > 2 { break; } n ^= x; }\n    n",
        "u8",
    ),
    (
        "let mut it = IT.peekable();\n    let mut n = 0u8;\n    while let Some(x) = it.next() {\n        \
         if it.peek() == Some(&x) { n = n.wrapping_add(1); }\n    }\n    n",
        "u8",
    ),
    (
        "let mut it = IT.peekable();\n    let mut n = 0u8;\n    \
         while let Some(x) = it.next_if(|x| *x < 5) { n ^= x; }\n    (n, it.next())",
        "(u8, Option<u8>)",
    ),
    (
        "let mut it = IT.peekable();\n    let mut n = 0u8;\n    \
         while it.next_if_eq(&1).is_some() { n = n.wrapping_add(1); }\n    (n, it.count())",
        "(u8, usize)",
    ),
    (
        "let mut it = IT.peekable();\n    if let Some(x) = it.peek_mut() { *x = 4; }\n    it.collect()",
        "Vec<u8>",
    ),
    ("let mut it = IT;\n    let a = it.next_back();\n    (a, it.count())", "(Option<u8>, usize)"),
    (
        "let mut it = IT;\n    let (a, b) = (it.next(), it.next());\n    ((a, b), it.next())",
        "((Option<u8>, Option<u8>), Option<u8>)",
    ),
    ("let mut v = vec![9u8, k as u8];\n    v.extend(IT);\n    v", "Vec<u8>"),
    ("let mut n = 0u8;\n    for (i, x) in (250u8..).zip(IT) { n ^= i ^ x; }\n    n", "u8"),
    (
        "let mut n = 0u8;\n    for i in 1u8.. { if IT.nth(1) != Some(i) { break; } n ^= i; }\n    n",
        "u8",
    ),
    ("let mut n = 0u8;\n    IT.for_each(|x| n = n.wrapping_mul(3) ^ x);\n    n", "u8"),
];

/// The same over an iterator of the crate.
fn own_chain(dice: &mut Dice) -> (String, String, bool) {
    let mut text = OWN_BEGINS[dice.roll(OWN_BEGINS.len())].to_string();
    for _ in 0..dice.roll(3) {
        text += match dice.roll(3) {
            0 => ADAPTERS[dice.roll(ADAPTERS.len())],
            _ => OWN_ADAPTERS[dice.roll(OWN_ADAPTERS.len())],
        };
    }
    if dice.roll(2) == 0 {
        let (how, ret) = USES[dice.roll(USES.len())];
        return (how.replace("IT", &text), ret.into(), true);
    }
    let (end, ret) = ENDS[dice.roll(ENDS.len())];
    if dice.roll(2) == 0 {
        return (text + end, ret.into(), true);
    }
    let (part, first) = PARTS[dice.roll(PARTS.len())];
    let twice = format!(
        "let mut it = {text};\n    let first: {first} = {part};\n    \
         let then: {ret} = it{end};\n    (first, then)"
    );
    (twice, format!("({first}, {ret})"), true)
}

#[test]
fn random_chains_give_what_the_verifier_says() {
    compare("", 40, chain);
}

#[test]
fn random_chains_over_the_crates_own_iterators_do_too() {
    compare(OWN, 40, own_chain);
}

/// Compile and run such chains, with these items beside them, and check what they are said to
/// give.
fn compare(items: &str, cases: u64, chain: fn(&mut Dice) -> (String, String, bool)) {
    let Some(rustc) = rustc() else {
        eprintln!("skipped: no compiler");
        return;
    };
    let (seed, cases, mut dice) = sweep(cases);
    let mut inputs = vec![Input { xs: vec![1; 20], ys: vec![3; 19], k: 18 }];
    inputs.resize_with(INPUTS, || Input {
        xs: bytes(&mut dice),
        ys: bytes(&mut dice),
        k: dice.roll(4),
    });
    let chains: Vec<(String, String, bool)> = (0..cases).map(|_| chain(&mut dice)).collect();
    let function = |name: &str, i: usize| {
        let (body, ret, _) = &chains[i];
        format!("pub fn {name}(xs: &[u8], ys: &[u8], k: usize) -> {ret} {{\n    {body}\n}}\n")
    };

    let dir = std::env::temp_dir().join(format!(
        "verif-iterators-{}-{}-{seed}",
        items.len(),
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let programs: Vec<String> = (0..chains.len()).map(|i| function(&format!("f{i}"), i)).collect();
    let rows = compile_and_run(&rustc, &dir, &format!("{SAYS}{items}"), &programs, |i| {
        let each = inputs.iter().map(|Input { xs, ys, k }| {
            format!(
                "match std::panic::catch_unwind(|| f{i}(&{xs:?}, &{ys:?}, {k})) {{ \
                 Ok(v) => print!(\"{{}};\", v.says()), Err(_) => print!(\"panics;\") }}\n"
            )
        });
        each.collect()
    });

    let mut text = format!("{SPEC}{items}");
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
        let says: Vec<&str> = row.trim_end_matches(';').split(';').collect();
        let all: Vec<&Input> = inputs.iter().skip(usize::from(chains[i].2)).collect();
        let says = says.into_iter().skip(inputs.len() - all.len());
        let runs: Vec<(&Input, &str)> =
            all.iter().copied().zip(says).filter(|(_, says)| *says != "panics").collect();
        if runs.len() < all.len() {
            add(format!("panics{i}"), i, false, &all, &["true".into()]);
        }
        let of: Vec<&Input> = runs.iter().map(|r| r.0).collect();
        if of.is_empty() {
            continue;
        }
        let good: Vec<_> = runs.iter().map(|(x, says)| format!("!{} || {says}", x.is())).collect();
        add(format!("good{i}"), i, true, &of, &good);
        let (x, says) = runs[(i + seed as usize) % runs.len()];
        add(format!("bad{i}"), i, false, &of, &[format!("!{} || !({says})", x.is())]);
    }
    agrees_within(8, &dir, &text, &wanted, |i| format!("{}\nrust: {}", chains[i].0, rows[&i]));
}
