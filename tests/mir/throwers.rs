//! Who drops the elements of a `Vec` that nobody asks for any more, and that its time is counted,
//! against the machine that drops them.
//!
//! Each program gets a `Vec` and gives it to a few functions of the library: to iterators that
//! leave some of it out, to closures that take it with them, to an `Option` that has no use for
//! it. It is run with elements that count when they are dropped. A bound that is less than what
//! was dropped in one of the runs must never be verified, and one that is more than each element
//! can take must not be refuted.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{Dice, SPEC, agrees, compile_and_run, rustc, sweep};

/// The functions that the programs call.
const HELPERS: &str = "
fn once<F: FnOnce(usize) -> usize>(f: F) -> usize { f(1) }
fn lent<F: Fn(usize) -> usize>(f: &F) -> usize { f(1) }
fn given(f: impl Fn(usize) -> usize, n: Option<u8>) -> usize { n.map_or(0, |n| f(n as usize)) }
struct Held { v: Vec<Item>, n: usize }
";

/// What is dropped, where only the sum of what is in it matters.
const RUN: &str = "
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
static DROPS: AtomicUsize = AtomicUsize::new(0);
pub struct Item(String);
impl Item { fn len(&self) -> usize { self.0.len() } }
impl Drop for Item { fn drop(&mut self) { DROPS.fetch_add(1, Relaxed); } }
fn fresh() -> Item { Item(String::new()) }
fn all(n: usize) -> Vec<Item> { (0..n).map(|i| Item(\"x\".repeat(i * 5 % 4))).collect() }
";

const CHECKED: &str = "
type Item = String;
fn fresh() -> Item { String::new() }
";

/// An iterator over what is in `v`, or some of it.
fn iterator(dice: &mut Dice) -> String {
    // The elements of `w` own some themselves.
    let mut it = dice.pick(&["v", "v", "v", "w"]).to_string() + ".into_iter()";
    for _ in 0..dice.roll(3) {
        let k = dice.roll(4);
        it += &match dice.roll(12) {
            0 | 1 => format!(".take({k})"),
            2 => format!(".skip({k})"),
            // Not each of them knows its other end.
            3 if !it.contains("while") && !it.contains("filter") => ".rev()".into(),
            4 => ".enumerate().map(|(_, s)| s)".into(),
            5 => format!(".filter(|s| s.len() != {k})"),
            6 => format!(".zip(0..{k}usize).map(|(s, _)| s)"),
            7 => format!(".take_while(|s| s.len() != {k})"),
            8 => format!(".skip_while(|s| s.len() == {k})"),
            9 => format!(".step_by({})", k + 1),
            10 => format!(".filter_map(|s| if s.len() == {k} {{ None }} else {{ Some(s) }})"),
            11 => ".map(|s| (s, 1u8)).map(|p| p.0)".into(),
            _ => ".map(|s| s)".into(),
        };
    }
    it
}

/// What is done with all of `v`, as a number.
fn piece(dice: &mut Dice) -> String {
    let k = dice.roll(4);
    let of = |all: &[&str], dice: &mut Dice| dice.pick(all).replace('K', &k.to_string());
    match dice.roll(4) {
        0 | 1 => {
            let it = iterator(dice);
            let end = of(
                &[
                    "count()",
                    "map(|s| s.len()).fold(0, |a, n| a ^ n)",
                    "fold(0, |a, s| a ^ s.len())",
                    "last().map_or(0, |s| s.len())",
                    "next().map_or(0, |s| s.len())",
                    "nth(K).map_or(0, |s| s.len())",
                    "collect::<Vec<_>>().len()",
                    "map(|s| s.len()).any(|n| n == K) as usize",
                    "position(|s| s.len() == K).unwrap_or(7)",
                    "for_each(drop) == ()) as usize",
                    "max_by_key(|s| s.len()).map_or(0, |s| s.len())",
                    "map(|s| s.len()).min().unwrap_or(K)",
                ],
                dice,
            );
            let open = if end.ends_with(") as usize") && end.starts_with("for") { "(" } else { "" };
            match dice.roll(3) {
                0 => format!("{{ let mut it = {it}; let n = {open}it.by_ref().{end}; n }}"),
                1 => format!("{{ let mut n = 0; for s in {it} {{ n ^= s.len(); }} n }}"),
                _ => format!("{open}{it}.{end}"),
            }
        }
        2 => {
            let f = of(&["x ^ v.len()", "x ^ v.first().map_or(K, |s| s.len())"], dice);
            let to = of(
                &[
                    "f(K)",
                    "once(f)",
                    "lent(&f)",
                    "given(f, o)",
                    "given(&f, o)",
                    "o.map(|x| x as usize).map_or(K, f)",
                    "(0..Kusize).map(f).fold(0, |a, x| a ^ x)",
                    "(0..Kusize).map(&f).fold(0, |a, x| a ^ x)",
                    "(0..Kusize).fold(0, move |a, x| a ^ f(x))",
                    "b.then(move || f(K)).unwrap_or(1)",
                    "{ let g: Box<dyn Fn(usize) -> usize> = Box::new(f); g(K) }",
                    "{ let g = (f, 1u8); (g.0)(g.1 as usize) }",
                    "[1usize, 2].map(f)[1]",
                    "{ let mut a = [3usize, 1]; a.sort_by_key(|x| f(*x)); a[0] }",
                ],
                dice,
            );
            format!("{{ let f = move |x: usize| {f}; {to} }}")
        }
        _ => of(
            &[
                "o.map_or(v, |_| Vec::new()).len()",
                "o.ok_or(v).map_or_else(|v| v.len(), |x| x as usize)",
                "b.then_some(v).map_or(0, |v| v.len())",
                "b.then(move || v).map_or(0, |v| v.len())",
                "o.and(Some(v)).map_or(0, |v| v.len())",
                "o.zip(Some(v)).map_or(0, |v| v.1.len())",
                "o.map(|_| Vec::new()).unwrap_or(v).len()",
                "o.map(|_| Vec::new()).unwrap_or_else(move || v).len()",
                "o.map(|_| vec![fresh()]).or(Some(v)).map_or(0, |v| v.len())",
                "Some(v).filter(|v| v.len() > K).is_some() as usize",
                "Some(v).map_or(0, |v| v.len())",
                "Some(v).is_some_and(|v| v.len() == K) as usize",
                "{ let w = v; w.len() }",
                "{ let mut v = v; std::mem::take(&mut v).len() }",
                "{ let mut v = v; std::mem::replace(&mut v, vec![fresh()]).len() }",
                "{ let mut v = v; v.truncate(K); v.len() }",
                "{ let mut v = v; v.clear(); v.len() }",
                "{ let mut v = v; v.retain(|s| s.len() != K); v.len() }",
                "{ let mut v = v; let k = v.len().min(K); v.drain(k..).count() }",
                "{ let mut v = v; let k = v.len().min(K); v.split_off(k).len() }",
                "{ let mut v = v; v.pop().map_or(0, |s| s.len()) }",
                "{ let mut v = v; v.insert(0, fresh()); v.len() }",
                "{ let mut x = vec![fresh()]; x.extend(v); x.len() }",
                "{ let mut x = vec![fresh()]; x.extend(v.into_iter().take(K)); x.len() }",
                "{ let h = Held { v, n: K }; h.n }",
                "{ let Held { n, .. } = (Held { v, n: K }); n }",
                "{ let h = std::cell::RefCell::new(v); let n = h.borrow().len(); n }",
                "{ let h: Box<[Item]> = v.into_boxed_slice(); h.len() }",
                "std::mem::ManuallyDrop::new(v).len()",
            ],
            dice,
        ),
    }
}

/// The arguments of one run.
const INPUTS: [(usize, &str, bool); 8] = [
    (0, "None", true),
    (1, "Some(3u8)", false),
    (5, "None", false),
    (5, "Some(3u8)", true),
    (12, "None", true),
    (12, "Some(3u8)", false),
    (30, "None", false),
    (30, "Some(3u8)", true),
];

#[test]
fn what_the_library_throws_away_is_counted() {
    let Some(rustc) = rustc() else {
        eprintln!("skipped: no compiler");
        return;
    };
    let (seed, cases, mut dice) = sweep(40);
    let bodies: Vec<String> = (0..cases).map(|_| piece(&mut dice)).collect();
    let of_w: Vec<bool> = bodies.iter().map(|b| b.contains("w.into_iter()")).collect();
    let function = |name: &str, i: usize| {
        let v = if of_w[i] { "w: Vec<Vec<Item>>" } else { "v: Vec<Item>" };
        let args = format!("{v}, o: Option<u8>, b: bool");
        format!("pub fn {name}({args}) -> usize {{\n    let _ = (o, b);\n    {}\n}}\n", bodies[i])
    };

    let dir = std::env::temp_dir().join(format!("verif-throwers-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let programs: Vec<String> = (0..bodies.len()).map(|i| function(&format!("f{i}"), i)).collect();
    let rows = compile_and_run(&rustc, &dir, &format!("{RUN}{HELPERS}"), &programs, |i| {
        let each = INPUTS.iter().map(|(n, o, b)| {
            let v = match of_w[i] {
                true => format!("(0..{n}).map(|i| all(i % 7)).collect()"),
                false => format!("all({n})"),
            };
            format!(
                "let v = {v}; DROPS.store(0, Relaxed); f{i}(v, {o}, {b}); \
                 print!(\"{{}} \", DROPS.load(Relaxed));\n"
            )
        });
        each.collect()
    });
    let bad = (0..bodies.len()).filter(|i| !rows.contains_key(i)).map(|i| &bodies[i]);
    let bad: Vec<&String> = bad.collect();
    assert!(bad.is_empty(), "these do not compile: {bad:#?}");

    let mut text = format!("{SPEC}{CHECKED}{HELPERS}");
    let mut wanted: Vec<(String, usize, bool)> = Vec::new();
    for (&i, row) in &rows {
        let dropped: Vec<usize> = row.split_whitespace().map(|n| n.parse().unwrap()).collect();
        // How many there are in all of `w` is more than a contract can say.
        if !of_w[i] {
            text += &format!("/// steps: 8 * v.len() + 40\n{}", function(&format!("good{i}"), i));
            wanted.push((format!("good{i}"), i, true));
        }
        let (at, most) = dropped.iter().enumerate().max_by_key(|(_, n)| **n).expect("a run");
        if *most > 0 {
            let (n, o, b) = INPUTS[at];
            let o = if o == "None" { "o.is_none()" } else { "o == Some(3)" };
            let v = if of_w[i] { "w" } else { "v" };
            text += &format!("/// requires: {v}.len() == {n} && {o} && b == {b}\n");
            text += &format!("/// steps: {}\n{}", most - 1, function(&format!("bad{i}"), i));
            wanted.push((format!("bad{i}"), i, false));
        }
    }
    agrees(&dir, &text, &wanted, |i| format!("{}\ndropped: {}", bodies[i], rows[&i]));
}
