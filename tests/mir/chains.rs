//! Iterators nobody chose, over slices of any length, against the machine that runs them.
//!
//! Each program is one chain: where it begins, some adapters, and what is asked of it, or of
//! a part of it first and then of what that left, or how often its closure was run. It is
//! compiled and run on a few inputs, and what it does there becomes its contract. One of the
//! inputs is long, so the verifier cannot follow the items one by one and answers for all of
//! them at once. As for the random programs, the true contract must not be refuted, a false
//! one must never be verified, and neither must a program that panics on some input.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{SPEC, compile_and_run, rustc};
use std::collections::BTreeMap;
use std::fmt::Write;
use verif::mir::verify::{self, Edition, FnOutcome, MirOptions};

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
const ENDS: [(&str, &str); 19] = [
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
];

/// What is taken of an iterator that is used again.
const PARTS: [(&str, &str); 8] = [
    ("it.next()", "Option<u8>"),
    ("it.nth(1)", "Option<u8>"),
    ("it.any(|x| x == 3)", "bool"),
    ("it.by_ref().take(k).count()", "usize"),
    ("it.by_ref().take(2).map(|x| x as u32).sum()", "u32"),
    ("it.by_ref().take_while(|x| *x != 5).last()", "Option<u8>"),
    ("{ let mut n = 0; for x in it.by_ref() { if x == 5 { break; } n ^= x; } n }", "u8"),
    ("{ let mut n = 0; while let Some(x) = it.next() { n ^= x; if n > 3 { break; } } n }", "u8"),
];

struct Dice(u64);

impl Dice {
    fn roll(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) as usize % n
    }

    fn bytes(&mut self) -> Vec<u8> {
        (0..self.roll(5)).map(|_| [0, 1, 1, 2, 3, 3, 5, 5, 7, 200][self.roll(10)]).collect()
    }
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

#[test]
fn random_chains_give_what_the_verifier_says() {
    let Some(rustc) = rustc() else {
        eprintln!("skipped: no compiler");
        return;
    };
    let var = |n: &str, or: u64| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(or);
    let (seed, cases) = (var("VERIF_RANDOM_SEED", 1), var("VERIF_RANDOM_CASES", 40));
    let mut dice = Dice(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let mut inputs = vec![Input { xs: vec![1; 20], ys: vec![3; 19], k: 18 }];
    inputs.resize_with(INPUTS, || Input { xs: dice.bytes(), ys: dice.bytes(), k: dice.roll(4) });
    let chains: Vec<(String, String, bool)> = (0..cases).map(|_| chain(&mut dice)).collect();
    let function = |name: &str, i: usize| {
        let (body, ret, _) = &chains[i];
        format!("pub fn {name}(xs: &[u8], ys: &[u8], k: usize) -> {ret} {{\n    {body}\n}}\n")
    };

    let dir = std::env::temp_dir().join(format!("verif-iterators-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let programs: Vec<String> = (0..chains.len()).map(|i| function(&format!("f{i}"), i)).collect();
    let rows = compile_and_run(&rustc, &dir, SAYS, &programs, |i| {
        let each = inputs.iter().map(|Input { xs, ys, k }| {
            format!(
                "match std::panic::catch_unwind(|| f{i}(&{xs:?}, &{ys:?}, {k})) {{ \
                 Ok(v) => print!(\"{{}};\", v.says()), Err(_) => print!(\"panics;\") }}\n"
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
    let src = dir.join("check.rs");
    std::fs::write(&src, &text).unwrap();
    let opts = MirOptions {
        edition: Some(Edition::Rust2021),
        time_budget: Some(std::time::Duration::from_secs(4)),
        jobs: 4,
        ..MirOptions::default()
    };
    let only: Vec<String> = wanted.iter().map(|w| w.0.clone()).collect();
    let outcomes = verify::verify_file(&src, &only, &opts).expect("a report").outcomes;
    std::fs::remove_dir_all(&dir).unwrap();

    let by_name: BTreeMap<&str, &FnOutcome> =
        outcomes.iter().map(|(n, o)| (n.as_str(), o)).collect();
    let (mut wrong, mut proved, mut refuted) = (Vec::new(), 0, 0);
    for (name, i, may) in &wanted {
        let Some(o) = by_name.get(name.as_str()) else { panic!("`{name}` was not reported") };
        match (o, may) {
            (FnOutcome::Verified { .. }, true) => proved += 1,
            (FnOutcome::Failed { .. }, false) => refuted += 1,
            (FnOutcome::Verified { .. }, false) | (FnOutcome::Failed { .. }, true) => {
                wrong.push(format!("{name}: {o}\n{}\nrust: {}", chains[*i].0, rows[i]));
            }
            _ if std::env::var("VERIF_RANDOM_SHOW").is_ok_and(|s| o.to_string().contains(&s)) => {
                println!("{name}: {o}\n{}\nrust: {}", chains[*i].0, rows[i]);
            }
            _ => {}
        }
    }
    let good = wanted.iter().filter(|w| w.2).count();
    let bad = wanted.len() - good;
    println!("{proved} of {good} proved, {refuted} of {bad} refuted");
    assert!(wrong.is_empty(), "{} wrong:\n{}", wrong.len(), wrong.join("\n\n"));
    assert!(proved * 2 > good, "only {proved} of {good} true contracts were proved");
    assert!(refuted * 2 > bad, "only {refuted} of {bad} false contracts were refuted");
}
