//! Loops over iterators that nobody chose, with claims about what they give inside of them.
//!
//! A loop is not unrolled where the iterator can be followed from any lap to the next: after some
//! number of them it is as far as that number says, with all that is in it. So both sides of a
//! `zip`, the count of an `enumerate` and what a `take` has left have to go on together in the
//! model as they do in the library, also at the end, and where a loop takes one more, or one
//! from behind. Each program is run on every short input and on some that are longer than a loop
//! is unrolled for. Whether an assertion failed there says whether it may be verified.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{Dice, agrees, compile_and_run, rustc, sweep};
use std::fmt::Write;

/// Where an iterator begins. Every item is a number and a `u8`.
const BEGINS: [&str; 16] = [
    "xs.iter().copied().enumerate()",
    "xs.iter().copied().enumerate()",
    "xs.iter().copied().enumerate().rev()",
    "ys.iter().enumerate().map(|(i, y)| (i, *y))",
    "xs.iter().rev().enumerate().map(|(i, x)| (i, *x))",
    "(0..k).map(|i| (i, i as u8))",
    "(0..k).rev().map(|i| (i, 1))",
    "(0..=k).map(|i| (i, 2))",
    "xs.chunks(2).map(|c| (c.len(), c[0]))",
    "xs.windows(2).map(|w| (w.len(), w[1]))",
    "xs.iter().zip(ys).map(|(x, y)| (*x as usize, *y))",
    "xs.iter().chain(ys).copied().enumerate()",
    "xs.iter().copied().skip(1).enumerate()",
    "xs.iter().map(|x| (k, *x))",
    "xs.iter().copied().enumerate().take(k)",
    "xs.iter().copied().enumerate().step_by(3)",
];

const ADAPTERS: [&str; 22] = [
    ".filter(|p| p.1 > 1)",
    ".filter(|p| p.0 % 2 == 1)",
    ".filter_map(|(i, x)| x.checked_sub(1).map(|x| (i, x)))",
    ".skip(1)",
    ".skip(k)",
    ".take(k)",
    ".take(3)",
    ".step_by(2)",
    ".step_by(3)",
    ".take_while(|p| p.1 != 2)",
    ".take_while(|p| p.0 < k)",
    ".skip_while(|p| p.1 == 0)",
    ".zip(ys).map(|(p, y)| (p.0, p.1 ^ y))",
    ".zip(0..k).map(|(p, i)| (i, p.1))",
    ".zip(xs.iter().rev()).map(|(p, y)| (p.0, *y))",
    ".zip(ys.iter().skip(1).step_by(2)).map(|(p, y)| (p.0, *y))",
    ".enumerate().map(|(i, p)| (i, p.1))",
    ".enumerate().map(|(i, p)| (i + p.0, p.1))",
    ".map(|(i, x)| (i, x / 2))",
    ".chain(ys.iter().copied().enumerate())",
    ".chain(Some((0, 0)))",
    ".rev()",
];

/// How the loop gets its items `(i, x)`.
const LOOPS: [&str; 8] = [
    "for (i, x) in it {",
    "for (i, x) in it {",
    "for (i, x) in it.by_ref() {",
    "while let Some((i, x)) = it.next() {",
    "loop { let Some((i, x)) = it.next() else { break };",
    "while let Some((i, x)) = it.next() { if x == 1 { it.next(); }",
    "while let Some((i, x)) = it.next_back() {",
    "while let (Some((i, x)), true) = (it.next(), n < 11) {",
];

/// What is claimed of each item.
const CLAIMS: [&str; 30] = [
    "i < xs.len()",
    "i < ys.len()",
    "i < k",
    "i <= k",
    "i < xs.len() + ys.len()",
    "i >= xs.len() || xs[i] == x",
    "xs[i] == x",
    "i >= ys.len() || ys[i] == x",
    "i + 1 >= xs.len() || xs[i + 1] == x",
    "i >= xs.len() || xs[i] >= x",
    "i == n",
    "i >= n",
    "i <= n",
    "i == 2 * n",
    "i >= 2 * n",
    "i % 2 == 0",
    "i == n + 1",
    "i > n",
    "n < xs.len()",
    "n < ys.len()",
    "n < k",
    "n <= k",
    "n < 3",
    "n < xs.len() + ys.len()",
    "n >= xs.len() || xs[xs.len() - 1 - n] == x",
    "x != 2",
    "x > 0",
    "x < 3",
    "i + n < xs.len()",
    "i + n + 1 == xs.len()",
];

/// What else happens in a lap.
const DO: [&str; 5] = [
    "if x == 2 { break; }",
    "if i == 1 { break; }",
    "if x == 0 { continue; }",
    "m |= x as usize;",
    "if n > k { break; }",
];

/// What is claimed behind the loop.
const AFTER: [&str; 12] = [
    "n <= xs.len()",
    "n <= ys.len()",
    "n <= k",
    "n <= k + 1",
    "n == xs.len()",
    "n == k",
    "n <= 3",
    "n <= xs.len() + ys.len()",
    "2 * n <= xs.len() + 1",
    "n > 0 || xs.is_empty()",
    "n > 0 || k == 0 || xs.is_empty()",
    "m == 0 || n > 0",
];

/// The inputs: everything that is short, and some that take more laps. What is left of the bits
/// are the claims that were never wrong.
const INPUTS: &str = "fn hold(f: fn(&[u8], &[u8], usize, &mut u64)) -> u64 {
    let mut all: Vec<Vec<u8>> = vec![vec![]];
    let mut i = 0;
    while all[i].len() < 3 {
        for x in 0..3 { let mut v = all[i].clone(); v.push(x); all.push(v); }
        i += 1;
    }
    let mut seed = 1u32;
    let mut next = || { seed = seed.wrapping_mul(1664525).wrapping_add(1013904223); (seed >> 24) as usize };
    let mut some = move || -> Vec<u8> {
        let (n, only) = (next() % 14, next() % 5);
        (0..n).map(|_| if next() < 220 { only as u8 } else { next() as u8 }).collect()
    };
    let mut held = !0;
    for xs in &all { for ys in &all { for k in 0..5 { f(xs, ys, k, &mut held); } } }
    for n in 0..4000 { f(&some(), &some(), n % 14, &mut held); }
    // A claim about how many laps there are can be wrong only of a few numbers one after the other.
    let mut seed = 7u32;
    let mut next = move || { seed = seed.wrapping_mul(1664525).wrapping_add(1013904223); (seed >> 24) as usize };
    let mut few = || -> Vec<u8> { (0..next() % 14).map(|_| (next() % 3) as u8).collect() };
    for n in 0..12000 { f(&few(), &few(), n % 4, &mut held); }
    held
}
fn keep(held: &mut u64, from: usize, claims: &[bool]) {
    claims.iter().enumerate().filter(|(_, c)| !**c).for_each(|(i, _)| *held &= !(1 << (from + i)));
}
";

/// What is behind the claims of an item in the bits.
const BEHIND: usize = 32;

/// A loop, with room for what is claimed of each item and behind it.
struct Program {
    head: String,
    /// What a lap does besides, and whether that is in front of the claim, behind it, or last.
    more: Option<(usize, &'static str)>,
}

impl Program {
    fn new(dice: &mut Dice) -> Program {
        let mut it = dice.pick(&BEGINS).to_string();
        for _ in 0..dice.roll(4) {
            it += dice.pick(&ADAPTERS);
        }
        let looped = dice.pick(&LOOPS);
        let moved = looped.starts_with("for") && !looped.contains("by_ref");
        let is_mut = if moved { "" } else { "mut " };
        let head = format!(
            "    #[allow(unused_mut)]\n    let (mut n, mut m) = (0usize, 0usize);\n    \
             let {is_mut}it = {it};\n    {looped}\n        let _ = (i, x);\n"
        );
        let more = (dice.roll(2) == 0).then(|| (dice.roll(3), dice.pick(&DO)));
        Program { head, more }
    }

    fn body(&self, claim: &str, after: &str) -> String {
        let mut all = vec![claim, "n += 1;"];
        if let Some((at, what)) = self.more {
            all.insert(at, what);
        }
        let mut body = self.head.clone();
        for what in all {
            let _ = writeln!(body, "        {what}");
        }
        body + &format!("    }}\n    let _ = m;\n    {after}\n")
    }

    /// The program as it is run, which says of all claims whether they hold.
    fn run(&self, i: usize) -> String {
        let all = |of: &[&str], from: usize| format!("keep(held, {from}, &[{}]);", of.join(", "));
        // What is out of bounds is not there, and so not the same.
        let here = |name: &str, at: &str| (format!("{name}[{at}]"), format!("{name}.get({at})"));
        let mut claims = all(&CLAIMS, 0);
        for (index, get) in [here("xs", "i"), here("ys", "i"), here("xs", "i + 1")] {
            for op in ["==", ">="] {
                claims =
                    claims.replace(&format!("{index} {op} x"), &format!("{get} {op} Some(&x)"));
            }
        }
        let body = self.body(&claims, &all(&AFTER, BEHIND));
        format!("fn f{i}(xs: &[u8], ys: &[u8], k: usize, held: &mut u64) {{\n{body}}}\n")
    }

    fn checked(&self, name: &str, claim: &str, after: &str) -> String {
        let body = self.body(&format!("assert!({claim});"), &format!("assert!({after});"));
        format!(
            "/// requires: xs.len() < 14 && ys.len() < 14 && k < 14\n\
             pub fn {name}(xs: &[u8], ys: &[u8], k: usize) {{\n{body}}}\n"
        )
    }
}

#[test]
fn random_laps_are_what_the_library_makes_of_them() {
    let Some(rustc) = rustc() else {
        eprintln!("skipped: no compiler");
        return;
    };
    let (seed, cases, mut dice) = sweep(40);
    let programs: Vec<Program> = (0..cases).map(|_| Program::new(&mut dice)).collect();
    let dir = std::env::temp_dir().join(format!("verif-laps-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let run: Vec<String> = programs.iter().enumerate().map(|(i, p)| p.run(i)).collect();
    let rows =
        compile_and_run(&rustc, &dir, INPUTS, &run, |i| format!("print!(\"{{}}\", hold(f{i}));\n"));
    assert!(rows.len() * 3 > programs.len(), "{} of {cases} compile", rows.len());

    let (mut functions, mut wanted) = (Vec::new(), Vec::new());
    for (&i, row) in &rows {
        let held: u64 = row.parse().expect("the bits");
        let mut one = |of: &[&'static str], from: usize, holds: bool| {
            let is_so = |at: &usize| (held >> (from + at) & 1 == 1) == holds;
            let all: Vec<usize> = (0..of.len()).filter(is_so).collect();
            (!all.is_empty()).then(|| of[all[dice.roll(all.len())]])
        };
        let right = (one(&CLAIMS, 0, true), one(&AFTER, BEHIND, true));
        let good = (right.0.unwrap_or("true"), right.1.unwrap_or("true"));
        // One of them is wrong, inside of the loop or behind it.
        let bad = match (one(&CLAIMS, 0, false), one(&AFTER, BEHIND, false)) {
            (Some(claim), _) if i % 3 != 0 => Some((claim, good.1)),
            (_, Some(after)) => Some((good.0, after)),
            (claim, None) => claim.map(|c| (c, good.1)),
        };
        for (claims, holds) in [(Some(good), true), (bad, false)] {
            let Some((claim, after)) = claims else { continue };
            let name = format!("{}{i}", if holds { "good" } else { "bad" });
            wanted.push((name.clone(), functions.len(), holds));
            functions.push(programs[i].checked(&name, claim, after));
        }
    }
    agrees(&dir, &functions.concat(), &wanted, |at| functions[at].clone());
}
