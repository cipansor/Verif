//! How often the closures of an iterator are called, against the machine that calls them.
//!
//! Each program makes an iterator over two slices, with closures in it and what the library has to
//! put around one, and asks it for items: from the front, from behind, a few of them or all. Some of
//! the closures take much longer than others, so that it shows which of them are called. It is
//! run with closures that count, and those are fewer than all the steps there are. A bound that is
//! less than what was counted in one of the runs must never be verified, for this input or for
//! all of them, and one that is many times as much as there can be must not be refuted.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{Dice, SPEC, agrees, compile_and_run, rustc, sweep};

/// What is called in a closure: one that takes a step, and one that takes 21 of them.
const CHECKED: &str = "fn id(x: u8) -> u8 { x }
fn four(x: u8) -> u8 { id(id(id(id(x)))) }
fn big(x: u8) -> u8 { four(four(four(four(x)))) }
";

const RUN: &str = "
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
static CALLS: AtomicUsize = AtomicUsize::new(0);
fn id(x: u8) -> u8 { CALLS.fetch_add(2, Relaxed); x }
fn big(x: u8) -> u8 { CALLS.fetch_add(22, Relaxed); x }
";

/// An iterator over numbers, and whether it knows how many it has, and whether it has a back.
struct Chain {
    text: String,
    exact: bool,
    double: bool,
}

fn chain(dice: &mut Dice, deep: usize) -> Chain {
    let from = dice.pick(&["x", "x", "x", "y"]);
    let text = match dice.roll(6) {
        0 => format!("{from}.iter().copied()"),
        1 => format!("{from}.iter().map(|v| big(*v))"),
        _ => format!("{from}.iter().map(|v| id(*v))"),
    };
    let mut c = Chain { text, exact: true, double: true };
    for _ in 0..1 + dice.roll(4) {
        let k = dice.roll(5);
        let what = dice.roll(15);
        c.text += &match what {
            0 | 1 => format!(".take({k})"),
            2 => format!(".skip({k})"),
            3 | 4 if c.double => ".rev()".into(),
            5 => ".map(|v| id(v ^ 1))".into(),
            6 => format!(".filter(|v| id(*v) > {k})"),
            7 => format!(".filter_map(|v| if id(v) == {k} {{ None }} else {{ Some(v) }})"),
            8 => format!(".take_while(|v| id(*v) != {k})"),
            9 => format!(".skip_while(|v| id(*v) < {k})"),
            10 => format!(".step_by({})", k + 1),
            11 | 12 if deep < 2 => {
                let other = chain(dice, deep + 1);
                let zip = dice.roll(3) > 0;
                // These have to know how many there are to be asked from behind.
                c.double &= other.double && (!zip || c.exact && other.exact);
                c.exact &= other.exact && zip;
                match zip {
                    true => format!(".zip({}).map(|(v, w)| v ^ w)", other.text),
                    false => format!(".chain({})", other.text),
                }
            }
            13 => ".enumerate().map(|(i, v)| v ^ i as u8)".into(),
            14 => ".map(|v| big(v ^ 1))".into(),
            _ => continue,
        };
        match what {
            0..=2 | 10 | 13 => c.double &= c.exact,
            6 | 7 => c.exact = false,
            8 | 9 => (c.exact, c.double) = (false, false),
            _ => {}
        }
    }
    c
}

/// What is asked of it, as a number.
fn program(dice: &mut Dice) -> String {
    let Chain { text, double, .. } = chain(dice, 0);
    let k = dice.roll(5);
    let ends = [
        "count()",
        "fold(0, |a, v| a ^ id(v)) as usize",
        "last().map_or(0, |v| v as usize)",
        "next().map_or(0, |v| v as usize)",
        "nth(K).map_or(0, |v| v as usize)",
        "map(|v| v as usize).sum::<usize>()",
        "position(|v| id(v) == K).unwrap_or(7)",
        "any(|v| id(v) == K) as usize",
        "collect::<Vec<_>>().len()",
        "min().map_or(0, |v| v as usize)",
    ];
    let end = match dice.roll(3) {
        0 if double => "next_back().map_or(0, |v| v as usize)",
        _ => dice.pick(&ends),
    };
    let end = end.replace('K', &k.to_string());
    match dice.roll(5) {
        0 => format!("{{ let mut n = 0; for v in {text} {{ n ^= v as usize; }} n }}"),
        1 => format!(
            "{{ let mut it = {text}; let a = it.next(); it.{end} ^ a.map_or(0, |v| v as usize) }}"
        ),
        2 if double => {
            format!(
                "{{ let mut it = {text}; let a = it.next_back(); it.{end} ^ a.map_or(0, |v| v as usize) }}"
            )
        }
        3 => format!(
            "{{ let mut it = {text}; let n = it.by_ref().{end}; it.next().is_some() as usize ^ n }}"
        ),
        _ => format!("{text}.{end}"),
    }
}

/// What is in the two slices, one run after the other.
fn inputs(dice: &mut Dice) -> Vec<(Vec<u8>, Vec<u8>)> {
    let lengths =
        [(0, 0), (1, 0), (0, 3), (6, 1), (2, 7), (9, 2), (3, 9), (60, 2), (2, 60), (50, 50)];
    let mut some = |n: usize| (0..n).map(|_| dice.roll(6) as u8).collect::<Vec<u8>>();
    lengths.into_iter().map(|(n, m)| (some(n), some(m))).collect()
}

/// How many of them are small enough to be gone through one by one.
const SMALL: usize = 7;

fn is(name: &str, v: &[u8]) -> String {
    let each = v.iter().enumerate().map(|(i, x)| format!(" && {name}[{i}] == {x}"));
    format!("{name}.len() == {}{}", v.len(), each.collect::<String>())
}

#[test]
fn the_closures_of_an_iterator_are_counted() {
    let Some(rustc) = rustc() else {
        eprintln!("skipped: no compiler");
        return;
    };
    let (seed, cases, mut dice) = sweep(60);
    let inputs = inputs(&mut dice);
    let bodies: Vec<String> = (0..cases).map(|_| program(&mut dice)).collect();
    let function = |name: &str, i: usize| {
        format!(
            "pub fn {name}(x: &[u8], y: &[u8]) -> usize {{\n    let _ = (x, y);\n    {}\n}}\n",
            bodies[i]
        )
    };

    let dir = std::env::temp_dir().join(format!("verif-askers-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let programs: Vec<String> = (0..bodies.len()).map(|i| function(&format!("f{i}"), i)).collect();
    let rows = compile_and_run(&rustc, &dir, RUN, &programs, |i| {
        let each = inputs.iter().map(|(x, y)| {
            format!("CALLS.store(0, Relaxed); f{i}(&{x:?}, &{y:?}); print!(\"{{}} \", CALLS.load(Relaxed));\n")
        });
        each.collect()
    });
    let bad: Vec<&String> =
        (0..bodies.len()).filter(|i| !rows.contains_key(i)).map(|i| &bodies[i]).collect();
    assert!(bad.is_empty(), "these do not compile: {bad:#?}");

    let mut text = format!("{SPEC}{CHECKED}");
    let mut wanted: Vec<(String, usize, bool)> = Vec::new();
    for (&i, row) in &rows {
        let calls: Vec<usize> = row.split_whitespace().map(|n| n.parse().unwrap()).collect();
        let mut add = |name: String, may: bool, clauses: &[String]| {
            clauses.iter().for_each(|c| text += &format!("/// {c}\n"));
            text += &function(&name, i);
            wanted.push((name, i, may));
        };
        let at = (i * 3 + seed as usize) % SMALL;
        let (x, y) = &inputs[at];
        let this = format!("requires: {} && {}", is("x", x), is("y", y));
        // No position is asked about more than ten times.
        let most = 250 * (x.len() + y.len()) + 600;
        add(format!("good{i}"), true, &[this.clone(), format!("steps: {most}")]);
        if calls[at] > 0 {
            add(format!("bad{i}"), false, &[this, format!("steps: {}", calls[at] - 1)]);
        }
        for (k, (a, b)) in [(0, 60), (60, 0), (2, 2)].into_iter().enumerate() {
            let of = |(x, y): &(Vec<u8>, Vec<u8>)| a * x.len() + b * y.len() + 9;
            if inputs.iter().zip(&calls).any(|(input, n)| *n > of(input)) {
                let bound = format!("steps: {a} * x.len() + {b} * y.len() + 9");
                add(format!("over{i}_{k}"), false, &[bound]);
            }
        }
    }
    agrees(&dir, &text, &wanted, |i| format!("{}\ncalls: {}", bodies[i], rows[&i]));
}
