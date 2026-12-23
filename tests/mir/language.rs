//! What a clause can say beyond numbers: `if` and `match`, values written out, methods,
//! closures, and what holds of every element of a sequence whose length is not known.

use crate::support::{Files, SPEC, probe_opts, rustc, told_apart};
use verif::mir::verify::FnOutcome;

#[test]
fn a_clause_can_branch_and_write_values_out() {
    told_apart(
        "pub struct Point { pub x: u8, pub y: u8 }
         pub enum Msg { Quit, Move { dx: i8, dy: i8 }, Write(u8) }

         spec! { ensures: ret == if a > b { a } else { b }, ensures: ret == a.max(b) }
         pub fn max(a: u8, b: u8) -> u8 { if a > b { a } else { b } }
         spec! { ensures: ret == if a > b { b } else { a } }
         pub fn max_cannot_prove_this(a: u8, b: u8) -> u8 { if a > b { a } else { b } }

         spec! { ensures: ret == match m {
             Msg::Quit => 0,
             Msg::Move { dx, .. } => if dx < 0 { 1 } else { 2 },
             Msg::Write(n) => n,
         } }
         pub fn code(m: &Msg) -> u8 {
             match m {
                 Msg::Quit => 0,
                 Msg::Move { dx, .. } if *dx < 0 => 1,
                 Msg::Move { .. } => 2,
                 Msg::Write(n) => *n,
             }
         }
         spec! { ensures: ret == match m {
             Msg::Quit => 0,
             Msg::Move { dx, .. } => if dx < 0 { 1 } else { 2 },
             Msg::Write(n) => n,
         } }
         pub fn code_cannot_prove_this(m: &Msg) -> u8 {
             match m {
                 Msg::Quit => 0,
                 Msg::Move { dy, .. } if *dy < 0 => 1,
                 Msg::Move { .. } => 2,
                 Msg::Write(n) => *n,
             }
         }

         spec! { ensures: ret == a.checked_add(b) }
         pub fn add(a: u8, b: u8) -> Option<u8> {
             let s = a as u16 + b as u16;
             if s < 256 { Some(s as u8) } else { None }
         }
         spec! { ensures: ret == a.checked_add(b) }
         pub fn add_cannot_prove_this(a: u8, b: u8) -> Option<u8> {
             let s = a as u16 + b as u16;
             if s < 255 { Some(s as u8) } else { None }
         }

         spec! { ensures: ret == Point { x: a, y: b }, ensures: matches!(ret, Point { x, .. } if x == a) }
         pub fn point(a: u8, b: u8) -> Point { Point { x: a, y: b } }
         spec! { ensures: ret == Point { x: a, y: b } }
         pub fn point_cannot_prove_this(a: u8, b: u8) -> Point { Point { x: b, y: a } }

         spec! { ensures: ret == (a, [b; 3]) }
         pub fn parts(a: u8, b: u8) -> (u8, [u8; 3]) { (a, [b, b, b]) }
         spec! { ensures: ret == (a, [b; 3]) }
         pub fn parts_cannot_prove_this(a: u8, b: u8) -> (u8, [u8; 3]) { (a, [b, a, b]) }

         spec! { ensures: ret.is_some_and(|v| v == 3) == (a > 9), ensures: ret.is_none_or(|v| v == 3) }
         pub fn maybe(a: u8) -> Option<u8> { if a > 9 { Some(3) } else { None } }
         spec! { ensures: ret.is_some_and(|v| v == 3) }
         pub fn maybe_cannot_prove_this(a: u8) -> Option<u8> { if a > 9 { Some(3) } else { None } }",
    );
}

/// The algorithms over a slice of any length, and what has to change to break each.
///
/// Every change is wrong for some input, so none of them may be accepted.
const SLICES: &[(&str, &[(&str, &str)])] = &[
    (
        "spec! { requires: xs.len() > 0, ensures: xs.iter().all(|x| *x <= ret), ensures: xs.contains(&ret) }
         pub fn largest(xs: &[u8]) -> u8 {
             let mut m = xs[0];
             let mut i = 1;
             spec! {
                 invariant: 1 <= i && i <= xs.len(),
                 invariant: (0..i).all(|k| xs[k] <= m),
                 invariant: xs[..i].contains(&m),
                 variant: xs.len() - i,
             }
             while i < xs.len() {
                 if xs[i] > m { m = xs[i]; }
                 i += 1;
             }
             m
         }",
        &[
            ("if xs[i] > m {", "if i != 7 && xs[i] > m {"),
            ("if xs[i] > m {", "if xs[i] < m {"),
            ("m = xs[i];", "m = xs[i - 1];"),
            ("m = xs[i];", "m = 255;"),
            ("while i < xs.len()", "while i + 1 < xs.len()"),
            ("i += 1;", "i += 2;"),
        ],
    ),
    (
        "spec! { requires: xs.len() > 0, ensures: Some(ret) == xs.iter().copied().max() }
         pub fn largest_of(xs: &[i8]) -> i8 {
             let mut m = xs[0];
             spec! { invariant: (0..i).all(|k| xs[k] <= m), invariant: xs.contains(&m) }
             for i in 0..xs.len() {
                 if xs[i] > m { m = xs[i]; }
             }
             m
         }",
        &[
            ("if xs[i] > m {", "if xs[i] as u8 > m as u8 {"),
            ("0..xs.len() {", "0..xs.len() - 1 {"),
            ("let mut m = xs[0];", "let mut m = 0;"),
        ],
    ),
    (
        "spec! { ensures: ret == xs.iter().position(|x| *x == k) }
         pub fn find(xs: &[u8], k: u8) -> Option<usize> {
             let mut i = 0;
             spec! {
                 invariant: i <= xs.len() && (0..i).all(|j| xs[j] != k),
                 variant: xs.len() - i,
             }
             while i < xs.len() {
                 if xs[i] == k { return Some(i); }
                 i += 1;
             }
             None
         }",
        &[
            ("let mut i = 0;", "let mut i = 1;"),
            ("== k {", "== k || i == 5 {"),
            ("return Some(i);", "return Some(i + 1);"),
            ("return Some(i);", "return None;"),
            ("None\n", "Some(0)\n"),
        ],
    ),
    (
        "spec! { ensures: xs.iter().all(|x| *x == v), ensures: xs.len() == old(xs.len()) }
         pub fn fill(xs: &mut [u8], v: u8) {
             let mut i = 0;
             spec! {
                 invariant: i <= xs.len() && xs[..i].iter().all(|x| *x == v),
                 variant: xs.len() - i,
             }
             while i < xs.len() {
                 xs[i] = v;
                 i += 1;
             }
         }",
        &[
            ("xs[i] = v;", "xs[i] = if i == 6 { 0 } else { v };"),
            ("xs[i] = v;", "xs[0] = v;"),
            ("while i < xs.len()", "while i + 1 < xs.len()"),
        ],
    ),
    (
        "spec! { requires: xs.is_sorted(), ensures: ret == xs.contains(&k) }
         pub fn binary_search(xs: &[u8], k: u8) -> bool {
             let (mut lo, mut hi) = (0, xs.len());
             spec! {
                 invariant: lo <= hi && hi <= xs.len(),
                 invariant: (0..lo).all(|j| xs[j] < k),
                 invariant: (hi..xs.len()).all(|j| xs[j] > k),
                 variant: hi - lo,
             }
             while lo < hi {
                 let mid = lo + (hi - lo) / 2;
                 if xs[mid] == k { return true; }
                 if xs[mid] < k { lo = mid + 1; } else { hi = mid; }
             }
             false
         }",
        &[
            ("requires: xs.is_sorted(), ", ""),
            ("lo = mid + 1;", "lo = mid;"),
            ("lo = mid + 1;", "lo = mid + 2;"),
            ("hi = mid;", "hi = mid - 1;"),
            ("if xs[mid] < k {", "if xs[mid] > k {"),
            ("(0, xs.len())", "(1, xs.len())"),
        ],
    ),
    (
        "spec! { ensures: ret == xs.is_sorted() }
         pub fn sorted(xs: &[u8]) -> bool {
             let mut i = 1;
             spec! {
                 invariant: i >= 1 && (1..i).all(|j| j >= xs.len() || xs[j - 1] <= xs[j]),
                 variant: xs.len() - i.min(xs.len()),
             }
             while i < xs.len() {
                 if xs[i - 1] > xs[i] { return false; }
                 i += 1;
             }
             true
         }",
        &[
            ("xs[i - 1] > xs[i] {", "xs[i - 1] >= xs[i] {"),
            ("xs[i - 1] > xs[i] {", "xs[0] > xs[i] {"),
            ("let mut i = 1;", "let mut i = 2;"),
        ],
    ),
    (
        "spec! { ensures: (0..xs.len()).all(|i| xs[i] == old(xs[xs.len() - 1 - i])) }
         pub fn reverse(xs: &mut [u8]) {
             let n = xs.len();
             let mut i = 0;
             spec! {
                 invariant: i <= n / 2 && n == xs.len(),
                 invariant: (0..i).all(|j| xs[j] == old(xs[xs.len() - 1 - j])
                     && xs[n - 1 - j] == old(xs[j])),
                 invariant: (i..n - i).all(|j| xs[j] == old(xs[j])),
                 variant: n / 2 - i,
             }
             while i < n / 2 {
                 let t = xs[i];
                 xs[i] = xs[n - 1 - i];
                 xs[n - 1 - i] = t;
                 i += 1;
             }
         }",
        &[
            ("= t;", "= xs[i];"),
            ("xs[n - 1 - i] = t;", "if i != 2 { xs[n - 1 - i] = t; }"),
            ("while i < n / 2 {", "while i < n / 2 && i < 3 {"),
        ],
    ),
    (
        "spec! {
             requires: a < xs.len() && b < xs.len(),
             ensures: xs[a] == old(xs[b]) && xs[b] == old(xs[a]),
             ensures: (0..xs.len()).all(|i| i == a || i == b || xs[i] == old(xs[i])),
         }
         pub fn swap(xs: &mut [u32], a: usize, b: usize) {
             let t = xs[a];
             xs[a] = xs[b];
             xs[b] = t;
         }",
        &[("= t;", "= xs[a];"), ("xs[b] = t;", "xs[b] = t; if a > 4 { xs[4] = 0; }")],
    ),
];

/// Every algorithm is proved for a slice of any length, and none of the changed ones is.
/// Nearly all of those come with an input that breaks them.
#[test]
fn algorithms_over_slices_of_any_length_are_told_from_broken_ones() {
    if rustc().is_none() {
        return;
    }
    let check = |(source, changes): &(&str, &[(&str, &str)])| {
        let name = source.split("pub fn ").nth(1).unwrap().split('(').next().unwrap();
        let mut all = format!("{SPEC}{source}\n");
        for (i, (from, to)) in changes.iter().enumerate() {
            assert_eq!(source.matches(from).count(), 1, "`{from}` in {name}");
            let broken = format!("pub fn {name}_{i}_cannot_prove_this(");
            all += &source.replace(from, to).replace(&format!("pub fn {name}("), &broken);
            all += "\n";
        }
        let files = Files::new(&[("f.rs", &all)]);
        let report = files.verify("f.rs", &probe_opts());
        assert_eq!(report.outcomes.len(), changes.len() + 1, "{report}");
        let mut unclear = Vec::new();
        for (f, o) in &report.outcomes {
            match o {
                FnOutcome::Verified { .. } if f == name => {}
                FnOutcome::Failed { .. } if f != name => {}
                FnOutcome::Incomplete { .. } if f != name => unclear.push(f.clone()),
                o => panic!("{f}: {o}"),
            }
        }
        unclear
    };
    let unclear: Vec<String> = std::thread::scope(|s| {
        let runs: Vec<_> = SLICES
            .chunks(3)
            .map(|c| s.spawn(move || c.iter().flat_map(check).collect::<Vec<_>>()))
            .collect();
        runs.into_iter().flat_map(|r| r.join().unwrap()).collect()
    });
    assert!(unclear.len() <= 3, "no input was found for {unclear:?}");
}
