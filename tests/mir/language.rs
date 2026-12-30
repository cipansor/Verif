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

/// A clause can call what the crate has: functions, methods, and those of a trait. They are
/// run, so nothing has to be said about them twice.
#[test]
fn a_clause_can_call_the_functions_of_the_crate() {
    told_apart(
        "#[derive(Clone, Copy, PartialEq, Debug)]
         pub struct Rect { pub x0: u16, pub y0: u16, pub x1: u16, pub y1: u16 }
         impl Rect {
             pub fn is_valid(&self) -> bool { self.x0 < self.x1 && self.y0 < self.y1 }
             pub fn contains(&self, x: u16, y: u16) -> bool { self.x0 <= x && x < self.x1 && self.y0 <= y && y < self.y1 }

             spec! {
                 requires: self.is_valid() && other.is_valid(),
                 ensures: ret.is_none_or(|r| r.is_valid()),
                 ensures: ret.is_some_and(|r| r.contains(x, y)) == (self.contains(x, y) && other.contains(x, y)),
             }
             pub fn intersect(&self, other: &Rect, x: u16, y: u16) -> Option<Rect> {
                 let r = Rect { x0: self.x0.max(other.x0), y0: self.y0.max(other.y0), x1: self.x1.min(other.x1), y1: self.y1.min(other.y1) };
                 if r.is_valid() { Some(r) } else { None }
             }
             spec! {
                 requires: self.is_valid() && other.is_valid(),
                 ensures: ret.is_some_and(|r| r.contains(x, y)) == (self.contains(x, y) && other.contains(x, y)),
             }
             pub fn intersect_cannot_prove_this(&self, other: &Rect, x: u16, y: u16) -> Option<Rect> {
                 let r = Rect { x0: self.x0.max(other.x0), y0: self.y0.max(other.y0), x1: self.x1.min(other.x1), y1: self.y1.max(other.y1) };
                 if r.is_valid() { Some(r) } else { None }
             }
         }

         pub struct Ring { buf: [u8; 8], head: usize, len: usize }
         impl Ring {
             pub fn ok(&self) -> bool { self.head < 8 && self.len <= 8 }
             pub fn at(&self, i: usize) -> u8 { self.buf[(self.head + i) % 8] }
             spec! {
                 requires: self.ok(),
                 ensures: self.ok() && ret == (old(self.len) < 8),
                 ensures: !ret || self.len == old(self.len) + 1 && self.at(old(self.len)) == v,
                 ensures: (0..8).all(|i| i >= old(self.len) || self.at(i) == old(self.at(i))),
             }
             pub fn push(&mut self, v: u8) -> bool {
                 if self.len == 8 { return false; }
                 self.buf[(self.head + self.len) % 8] = v;
                 self.len += 1;
                 true
             }
             spec! {
                 requires: self.ok(),
                 ensures: self.ok() && ret == if old(self.len) > 0 { Some(old(self.at(0))) } else { None },
                 ensures: (0..8).all(|i| i >= self.len || self.at(i) == old(self.at(i + 1))),
             }
             pub fn pop(&mut self) -> Option<u8> {
                 if self.len == 0 { return None; }
                 let v = self.buf[self.head];
                 self.head = (self.head + 1) % 8;
                 self.len -= 1;
                 Some(v)
             }
             spec! { requires: self.ok(), ensures: self.ok() }
             pub fn pop_cannot_prove_this(&mut self) -> Option<u8> {
                 if self.len == 0 { return None; }
                 let v = self.buf[self.head];
                 self.head = self.head + 1;
                 self.len -= 1;
                 Some(v)
             }
         }
         fn leap(y: u16) -> bool { y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) }
         spec! { requires: 1 <= m && m <= 12, ensures: 28 <= ret && ret <= 31, ensures: (ret == 29) == (m == 2 && leap(y)) }
         pub fn days(y: u16, m: u8) -> u8 {
             match m { 2 => if leap(y) { 29 } else { 28 }, 4 | 6 | 9 | 11 => 30, _ => 31 }
         }
         fn half(x: u8) -> u8 { 100 / x }
         spec! { ensures: x == 0 || half(x) == ret }
         pub fn panics(x: u8) -> u8 { if x == 0 { 0 } else { 100 / x } }
         trait Shape { fn area(&self) -> u32; fn big(&self) -> bool { self.area() > 100 } }
         struct Sq(u8);
         impl Shape for Sq { fn area(&self) -> u32 { self.0 as u32 * self.0 as u32 } }
         spec! { ensures: ret == (s.0 > 10), ensures: ret == s.big() && s.area() == s.0 as u32 * s.0 as u32 }
         pub fn is_big(s: &Sq) -> bool { s.big() }
         spec! { ensures: ret == s.big() }
         pub fn is_big_cannot_prove_this(s: &Sq) -> bool { s.0 > 9 }",
    );
}

/// A function that panics has no value, so a clause that calls it owes that it does not. One
/// that writes, or whose value depends on how long it runs, is no use to a clause. Nor is a
/// shift by more than there is.
#[test]
fn what_has_no_value_is_refused_in_a_clause() {
    if rustc().is_none() {
        return;
    }
    let source = "
        fn half(x: u8) -> u8 { 100 / x }
        spec! { ensures: half(x) == ret || x == 0 }
        pub fn panics(x: u8) -> u8 { if x == 0 { 0 } else { 100 / x } }

        fn clear(x: &mut u8) -> u8 { *x = 0; 0 }
        spec! { ensures: clear(x) == 0 }
        pub fn writes(x: &mut u8) -> u8 { *x }

        fn sum(xs: &[u8]) -> u32 { let mut s = 0; for x in xs { s += *x as u32; } s }
        spec! { ensures: ret == sum(xs) }
        pub fn long(xs: &[u8]) -> u32 { sum(xs) }

        spec! { ensures: ret == 1 << k }
        pub fn shifted(k: u8) -> u8 { 1u8.wrapping_shl(k as u32) }

        fn never() -> u8 { panic!() }
        spec! { ensures: ret == never() }
        pub fn nothing() -> u8 { 3 }

        spec! { ensures: ret == missing(x) }
        pub fn unknown(x: u8) -> u8 { x }";
    let files = Files::new(&[("f.rs", &format!("{SPEC}{source}"))]);
    let report = files.verify("f.rs", &probe_opts());
    for (name, why) in [
        ("panics", "not to panic"),
        ("writes", "takes a `&mut`"),
        ("long", "cannot be used in a contract"),
        ("shifted", "`k` to be less than 8"),
        ("nothing", "never returns"),
        ("unknown", "cannot call `missing`"),
    ] {
        let o = &report.outcomes.iter().find(|(n, _)| n == name).expect(name).1;
        assert!(matches!(o, FnOutcome::Skipped { .. }), "{name}: {o}");
        assert!(o.to_string().contains(why), "{name}: {o}");
    }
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

/// Invariants with products, over every number that the result fits for.
#[test]
fn loops_that_multiply_are_told_from_broken_ones() {
    told_apart(
        "
        spec! { requires: n < 65535, ensures: ret * 2 == n * (n + 1) }
        pub fn sum_to(n: u32) -> u32 {
            let mut s = 0;
            let mut i = 1;
            spec! { invariant: 1 <= i && i <= n + 1 && s * 2 == i * (i - 1), variant: n + 1 - i }
            while i <= n { s += i; i += 1; }
            s
        }
        spec! { requires: n < 65535, ensures: ret * 2 == n * (n + 1) }
        pub fn sum_to_cannot_prove_this(n: u32) -> u32 {
            let mut s = 0;
            let mut i = 1;
            spec! { invariant: 1 <= i && i <= n + 1 && s * 2 == i * (i - 1), variant: n + 1 - i }
            while i < n { s += i; i += 1; }
            s
        }
        spec! { requires: n < 65535, ensures: ret == n * n }
        pub fn odd_numbers(n: u32) -> u32 {
            let mut s = 0;
            let mut i = 0;
            spec! { invariant: i <= n && s == i * i, variant: n - i }
            while i < n { s += 2 * i + 1; i += 1; }
            s
        }
        spec! { requires: n < 65535, ensures: ret == n * n }
        pub fn odd_numbers_cannot_prove_this(n: u32) -> u32 {
            let mut s = 0;
            let mut i = 0;
            spec! { invariant: i <= n && s == i * i, variant: n - i }
            while i < n { s += 2 * i + 2; i += 1; }
            s
        }
        spec! { requires: b > 0, ensures: ret.1 < b, ensures: a as u32 == ret.0 as u32 * b as u32 + ret.1 as u32 }
        pub fn divide(a: u16, b: u16) -> (u16, u16) {
            let mut q: u16 = 0;
            let mut r: u16 = a;
            spec! { invariant: r <= a && q <= a - r && a as u32 == q as u32 * b as u32 + r as u32, variant: r }
            while r >= b { r -= b; q += 1; }
            (q, r)
        }
        spec! { requires: b > 0, ensures: ret.1 < b, ensures: a as u32 == ret.0 as u32 * b as u32 + ret.1 as u32 }
        pub fn divide_cannot_prove_this(a: u16, b: u16) -> (u16, u16) {
            let mut q: u16 = 0;
            let mut r: u16 = a;
            spec! { invariant: r <= a && q <= a - r && a as u32 == q as u32 * b as u32 + r as u32, variant: r }
            while r > b { r -= b; q += 1; }
            (q, r)
        }
        spec! { requires: b > 0, ensures: ret == a - a / b * b, ensures: ret < b }
        pub fn rest(a: u64, b: u64) -> u64 { a % b }
        spec! { requires: b > 0, ensures: ret == a / b * b }
        pub fn rest_cannot_prove_this(a: u64, b: u64) -> u64 { a - a % b + 1 }
        spec! { ensures: ret == (0..32).any(|k| x == 1 << k) }
        pub fn is_power(x: u32) -> bool { x != 0 && x & (x - 1) == 0 }
        spec! { ensures: ret == (0..32).any(|k| x == 1 << k) }
        pub fn is_power_cannot_prove_this(x: u32) -> bool { x == 0 || x & (x - 1) == 0 }",
    );
}

/// `ret * 2 == n * (n + 1)` is also true of a sum that is too large by half of all the
/// numbers there are, if what does not fit is cut off. In Rust it panics there.
#[test]
fn a_clause_that_overflows_is_not_true() {
    if rustc().is_none() {
        return;
    }
    let source = "
        spec! { requires: n < 1000, ensures: ret * 2 == n * 2 }
        pub fn off_by_half(n: u32) -> u32 { n + (1 << 31) }
        spec! { requires: n < 1000, ensures: ret.wrapping_mul(2) == n * 2 }
        pub fn said_so(n: u32) -> u32 { n + (1 << 31) }
        spec! { requires: x + 1 > 0, ensures: ret > x }
        pub fn assumes_it_fits(x: u32) -> u32 { x + 1 }";
    let files = Files::new(&[("f.rs", &format!("{SPEC}{source}"))]);
    let report = files.verify("f.rs", &probe_opts());
    let of = |name: &str| &report.outcomes.iter().find(|(n, _)| n == name).expect(name).1;
    let text = of("off_by_half").to_string();
    assert!(text.contains("the clause has no value there"), "{text}");
    assert!(of("said_so").is_verified(), "{}", of("said_so"));
    assert!(of("assumes_it_fits").is_verified(), "{}", of("assumes_it_fits"));
}
