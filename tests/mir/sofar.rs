//! Loops that nobody chose, and what a contract says of all elements when they are done.
//!
//! No loop here has an invariant. What its postcondition says of a whole sequence is guessed of
//! the part that the loop is done with, and evaluated in another way than Rust does it: a clause
//! about `xs[i..]` is asked about the elements of `xs` from `i` on. Each program is run on every
//! short input and on some that are longer than a loop is unrolled for. A clause that failed
//! there may not be verified, and one that did not may not be refuted.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{Dice, agrees, compile_and_run, rustc, sweep};

/// How a loop goes over `xs`. Its body is about `xs[i]`.
const LOOPS: [(&str, &str); 14] = [
    ("for i in 0..xs.len() {", "}"),
    ("for i in 0..xs.len() {", "}"),
    ("let mut i = 0; while i < xs.len() {", "i += 1; }"),
    ("let mut i = 0; while i < xs.len() {", "i += 1; }"),
    ("for i in (0..xs.len()).rev() {", "}"),
    ("let mut i = xs.len(); while i > 0 { i -= 1;", "}"),
    ("for i in 1..xs.len() {", "}"),
    ("let mut i = 0; while i + 1 < xs.len() {", "i += 1; }"),
    ("for i in 0..xs.len() / 2 {", "}"),
    ("for i in 0..xs.len().min(ys.len()) {", "}"),
    ("let mut i = 0; while i < xs.len() && m <= i {", "i += 1; }"),
    ("for (i, y) in ys.iter().enumerate() { if i >= xs.len() || *y > 9 { break; }", "}"),
    ("let mut i = 0; let mut j = xs.len(); while i < j { j -= 1;", "i += 1; }"),
    ("let mut i = 0; let mut j = xs.len(); while i < j { j -= 1; xs.swap(i, j);", "i += 1; }"),
];

/// What is done with each.
const BODIES: [&str; 26] = [
    "xs[i] = v;",
    "xs[i] = v;",
    "xs[i] ^= 1;",
    "xs[i] = 0;",
    "if xs[i] > v { xs[i] = v; }",
    "xs[i] = xs[i].min(v);",
    "if i < ys.len() { xs[i] = ys[i]; }",
    "if xs[i] == v { return i; }",
    "if xs[i] == v { return i; }",
    "if xs[i] != v { return i; }",
    "if xs[i] == v { m = i; }",
    "if xs[i] == v { m += 1; }",
    "if xs[i] != v { break; } m += 1;",
    "if xs[i] >= v { break; } m = i + 1;",
    "if xs[i] > xs[m] { m = i; }",
    "if xs[i] < xs[m] { m = i; }",
    "if xs[i] < v { xs.swap(i, m); m += 1; }",
    "if xs[i] < v { xs[m] = xs[i]; m += 1; }",
    "let j = xs.len() - 1 - i; if i < j { xs.swap(i, j); }",
    "let j = xs.len() - 1 - i; if xs[i] != xs[j] { return i; }",
    "if i > 0 && xs[i - 1] > xs[i] { return i; }",
    "if i > 0 { xs[i] = xs[i - 1]; }",
    "if i + 1 < xs.len() && xs[i] > xs[i + 1] { xs.swap(i, i + 1); }",
    "if i < ys.len() && xs[i] != ys[i] { return i; } m = i + 1;",
    "if i < ys.len() && ys[i] > xs[i] { xs[i] = ys[i]; }",
    "m += 1;",
];

/// What is returned at the end.
const RETURNED: [&str; 5] = ["m", "m", "m", "xs.len()", "ys.len()"];

/// What is said of what there is then.
const SAID: [&str; 52] = [
    "(0..xs.len()).all(|k| xs[k] == v)",
    "(0..xs.len()).all(|k| xs[k] <= v)",
    "(0..xs.len()).all(|k| xs[k] != v)",
    "(0..xs.len()).all(|k| xs[k] == old(xs[k]))",
    "(0..xs.len()).all(|k| xs[k] == old(xs[k]) ^ 1)",
    "(0..xs.len()).all(|k| xs[k] <= old(xs[k]))",
    "(0..xs.len()).all(|k| xs[k] >= old(xs[k]))",
    "(0..xs.len()).all(|k| k >= ys.len() || xs[k] == ys[k])",
    "(0..xs.len()).all(|k| k >= ys.len() || xs[k] >= ys[k])",
    "(0..xs.len()).all(|k| xs[k] == old(xs[xs.len() - 1 - k]))",
    "(0..xs.len()).all(|k| xs[k] == xs[xs.len() - 1 - k])",
    "(1..xs.len()).all(|k| xs[k - 1] <= xs[k])",
    "(0..xs.len()).all(|k| k == 0 || xs[k] == old(xs[k - 1]))",
    "xs.iter().all(|x| *x == v || *x > 1)",
    "xs.iter().any(|x| *x == v)",
    "xs.contains(&v)",
    "!xs.contains(&v)",
    "xs.is_sorted()",
    "xs[..] == old(xs)[..]",
    "xs.len() > ys.len() || xs[..] == ys[..xs.len()]",
    "!ys.starts_with(xs)",
    "ret <= xs.len()",
    "ret < xs.len() || xs.is_empty()",
    "ret == xs.len()",
    "ret >= xs.len() || xs[ret] == v",
    "ret >= xs.len() || xs[ret] != v",
    "ret > xs.len() || (0..ret).all(|k| xs[k] < v)",
    "ret > xs.len() || (0..ret).all(|k| xs[k] == v)",
    "ret > xs.len() || xs[..ret].iter().all(|x| *x != v)",
    "ret > xs.len() || !xs[..ret].contains(&v)",
    "ret > xs.len() || !xs[ret..].contains(&v)",
    "ret > xs.len() || (ret..xs.len()).all(|k| xs[k] >= v)",
    "ret >= xs.len() || (ret + 1..xs.len()).all(|k| xs[k] != v)",
    "ret > xs.len() || xs[..ret].is_sorted()",
    "ret > xs.len() || xs[ret..] == old(xs)[ret..]",
    "ret >= xs.len() || (0..xs.len()).all(|k| xs[k] <= xs[ret])",
    "ret >= xs.len() || xs.iter().all(|x| *x >= xs[ret])",
    "ret > xs.len() || ret > ys.len() || xs[..ret] == ys[..ret]",
    "ret == xs.iter().filter(|x| **x == v).count()",
    "ret >= xs.iter().filter(|x| **x == v).count()",
    "xs.len() < 2 || xs[xs.len() - 2..].iter().all(|x| *x == v)",
    "ret >= xs.len() || ret == 0 || xs[ret - 1..ret + 1].is_sorted()",
    "ret + 2 > xs.len() || !xs[ret..ret + 2].contains(&v)",
    "ret + 2 > xs.len() || xs[ret..ret + 2] == old(xs)[ret..ret + 2]",
    "ret + 2 > xs.len() || xs[ret..ret + 2] != xs[..2]",
    "ret > xs.len() || xs[ret..].iter().enumerate().all(|(k, x)| k > 1 || *x == v)",
    "ret > xs.len() || xs[ret..].iter().zip(ys).all(|(x, y)| *x >= *y)",
    "ret > xs.len() || ys.iter().zip(&xs[ret..]).all(|(y, x)| *x <= *y)",
    "ret > xs.len() || xs[ret..].iter().skip(1).all(|x| *x != v)",
    "ret > xs.len() || xs[ret..].iter().take(2).any(|x| *x == v)",
    "ret > xs.len() || xs[ret..].iter().position(|x| *x == v).is_none()",
    "ret > xs.len() || xs[ret..].iter().filter(|x| **x == v).count() <= 1",
];

/// The inputs: everything that is short, and some that take more rounds. What is left of the
/// bits are the clauses that were never wrong. A program that panics says nothing.
const INPUTS: &str = "type F = fn(&mut [u8], &[u8], u8) -> usize;
type G = fn(&[u8], &[u8], &[u8], u8, usize) -> u64;
fn hold(f: F, g: G) -> u64 {
    let mut all: Vec<Vec<u8>> = vec![vec![]];
    let mut i = 0;
    while all[i].len() < 4 {
        for x in 0..3 { let mut v = all[i].clone(); v.push(x); all.push(v); }
        i += 1;
    }
    let mut seed = 1u32;
    let mut next = || { seed = seed.wrapping_mul(1664525).wrapping_add(1013904223); (seed >> 24) as usize };
    let mut some = move || -> Vec<u8> {
        let (n, only) = (next() % 14, next() % 5);
        (0..n).map(|i| match next() { 0..60 => i as u8, 60..230 => only as u8, x => x as u8 }).collect()
    };
    let mut held = !0;
    let mut one = |xs: &[u8], ys: &[u8], v: u8| {
        let mut now = xs.to_vec();
        let ret = f(&mut now, ys, v);
        held &= g(&now, xs, ys, v, ret);
    };
    for xs in &all { for ys in all.iter().step_by(3) { for v in 0..3 { one(xs, ys, v); } } }
    for n in 0..6000 { one(&some(), &some(), (n % 5) as u8); }
    // What is about both ends, or about one place in many, takes more than four elements.
    for n in 0..9 {
        for bits in 0..1usize << n {
            let xs: Vec<u8> = (0..n).map(|i| (bits >> i & 1) as u8).collect();
            for v in 0..3 { one(&xs, &[], v); one(&xs, &some(), v); }
        }
    }
    // And what is in order by chance as long as there are few of them takes any numbers, with one
    // to compare them with that is in between.
    let mut seed = 7u32;
    let mut next = || { seed = seed.wrapping_mul(1664525).wrapping_add(1013904223); (seed >> 24) as usize };
    for _ in 0..8000 {
        let xs: Vec<u8> = (0..next() % 11).map(|_| (next() % 7) as u8).collect();
        one(&xs, &some(), (next() % 8) as u8);
    }
    held
}
";

struct Program {
    looped: (&'static str, &'static str),
    body: &'static str,
    /// What is done beside it, which may undo it.
    more: Option<&'static str>,
    returned: &'static str,
}

impl Program {
    fn new(dice: &mut Dice) -> Program {
        Program {
            looped: LOOPS[dice.roll(LOOPS.len())],
            body: dice.pick(&BODIES),
            more: (dice.roll(4) == 0).then(|| dice.pick(&BODIES)),
            returned: dice.pick(&RETURNED),
        }
    }

    fn checked(&self, name: &str, clauses: &str) -> String {
        let Program { looped: (head, end), body, more, returned } = self;
        let more = more.unwrap_or("");
        format!(
            "{clauses}pub fn {name}(xs: &mut [u8], ys: &[u8], v: u8) -> usize {{\n    \
             #[allow(unused_mut)]\n    let mut m = 0usize;\n    {head}\n        {body}\n        \
             {more}\n    {end}\n    {returned}\n}}\n"
        )
    }

    /// The program as it is run, and beside it what each clause says.
    fn run(&self, i: usize) -> String {
        let rust = |clause: &str| {
            clause
                .replace("old(xs[xs.len() - 1 - k])", "was[xs.len() - 1 - k]")
                .replace("old(xs[k - 1])", "was[k - 1]")
                .replace("old(xs[k])", "was[k]")
                .replace("old(xs)", "was")
        };
        let said = SAID.iter().enumerate().map(|(i, c)| format!("((({}) as u64) << {i})", rust(c)));
        format!(
            "{}fn g{i}(xs: &[u8], was: &[u8], ys: &[u8], v: u8, ret: usize) -> u64 {{\n    {}\n}}\n",
            self.checked(&format!("f{i}"), ""),
            said.collect::<Vec<_>>().join("\n    | ")
        )
    }
}

#[test]
fn random_loops_do_to_all_what_their_contract_says() {
    let Some(rustc) = rustc() else {
        eprintln!("skipped: no compiler");
        return;
    };
    let (seed, cases, mut dice) = sweep(60);
    let programs: Vec<Program> = (0..cases).map(|_| Program::new(&mut dice)).collect();
    let dir = std::env::temp_dir().join(format!("verif-sofar-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let run: Vec<String> = programs.iter().enumerate().map(|(i, p)| p.run(i)).collect();
    let rows = compile_and_run(&rustc, &dir, INPUTS, &run, |i| {
        format!(
            "if let Ok(held) = std::panic::catch_unwind(|| hold(f{i}, g{i})) {{ print!(\"{{held}}\"); }}\n"
        )
    });
    assert!(rows.len() * 3 > programs.len(), "{} of {cases} run", rows.len());

    let (mut functions, mut wanted) = (Vec::new(), Vec::new());
    for (&i, row) in &rows {
        let Ok(held) = row.parse::<u64>() else { continue };
        for holds in [true, false] {
            let is_so = |at: &usize| (held >> at & 1 == 1) == holds;
            let all: Vec<usize> = (0..SAID.len()).filter(is_so).collect();
            if all.is_empty() {
                continue;
            }
            // Two of those that hold, or one that does not beside one that does.
            let said = SAID[all[dice.roll(all.len())]];
            let known: Vec<usize> = (0..SAID.len()).filter(|at| held >> at & 1 == 1).collect();
            let beside = match known.is_empty() {
                true => "true",
                false => SAID[known[dice.roll(known.len())]],
            };
            let name = format!("{}{i}", if holds { "good" } else { "bad" });
            wanted.push((name.clone(), functions.len(), holds));
            let clauses = format!("/// ensures: {beside}\n/// ensures: {said}\n");
            functions.push(programs[i].checked(&name, &clauses));
        }
    }
    agrees(&dir, &functions.concat(), &wanted, |at| functions[at].clone());
}
