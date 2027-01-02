//! Contracts over the loops inside a body, and the place that a report gives a failure.

use crate::support::{
    Files, SPEC, pick, probe_opts, rustc, told_apart, verify_all_src, verify_src,
};
use verif::mir::verify::{FnOutcome, Site};

/// Each loop is proved by what is written over it: two in a row, one in another, with the
/// failure in the first, the second, the outer or the inner.
#[test]
fn every_loop_of_a_function_has_a_contract_of_its_own() {
    let two = |name: &str, first: &str, second: &str, step: &str| {
        format!(
            "spec! {{ ensures: ret == n as u32 + m as u32 }}
             pub fn {name}(n: u16, m: u16) -> u32 {{
                 let mut s = 0u32;
                 let mut i = 0;
                 spec! {{ invariant: i <= n && {first}, variant: n - i }}
                 while i < n {{ i += 1; s += 1; }}
                 let mut j = 0;
                 spec! {{ invariant: j <= m, invariant: {second}, variant: m - j }}
                 while j < m {{ j += 1; s = s.wrapping_add({step}); }}
                 s
             }}\n"
        )
    };
    let (first, second) = ("s == i as u32", "s == n as u32 + j as u32");
    told_apart(&format!(
        "{}{}{}{}",
        two("both", first, second, "1"),
        two("weak_first_cannot_prove_this", "s <= i as u32", second, "1"),
        two("weak_second_cannot_prove_this", first, "s >= n as u32", "1"),
        two("wrong_step_cannot_prove_this", first, second, "2"),
    ));
    let nested = |name: &str, inner: &str, last: &str| {
        format!(
            "spec! {{ requires: n <= 100, requires: m <= 100, ensures: ret == n as u32 * m as u32 }}
             pub fn {name}(n: u8, m: u8) -> u32 {{
                 let mut s = 0u32;
                 let mut i = 0;
                 spec! {{ invariant: i <= n && s == i as u32 * m as u32, variant: n - i }}
                 while i < n {{
                     let mut j = 0;
                     spec! {{ invariant: i < n && j <= m && {inner}, variant: m - j }}
                     while j < m {{ j += 1; s += {last}; }}
                     i += 1;
                 }}
                 s
             }}\n"
        )
    };
    let inner = "s == i as u32 * m as u32 + j as u32";
    told_apart(&format!(
        "{}{}{}",
        nested("inside", inner, "1"),
        nested("wrong_inside_cannot_prove_this", inner, "if j == 50 { 2 } else { 1 }"),
        nested("weak_inside_cannot_prove_this", "s >= i as u32 * m as u32", "1"),
    ));
}

/// A `continue` of the outer loop and a `break` with a loop of its own leave the inner one
/// in different ways.
#[test]
fn a_loop_is_left_from_inside_another() {
    told_apart(
        "spec! { ensures: ret == 100 }
         pub fn labelled(m: u8) -> u32 {
             let mut c = 0u32;
             spec! { invariant: c == i as u32 * 10 }
             'outer: for i in 0..10u8 {
                 let before = c;
                 spec! { invariant: c == before + j as u32 }
                 for j in 0..10u8 {
                     if m == 200 { c = before + 10; continue 'outer; }
                     c += 1;
                 }
             }
             c
         }
         spec! { ensures: ret == 100 }
         pub fn labelled_cannot_prove_this(m: u8) -> u32 {
             let mut c = 0u32;
             spec! { invariant: c == i as u32 * 10 }
             'outer: for i in 0..10u8 {
                 let before = c;
                 spec! { invariant: c == before + j as u32 }
                 for j in 0..10u8 {
                     if m == 200 { continue 'outer; }
                     c += 1;
                 }
             }
             c
         }
         spec! { ensures: ret <= n }
         pub fn in_a_break(n: u32) -> u32 {
             let mut i = 0;
             spec! { invariant: i <= n }
             while i < n {
                 if i == 7 {
                     let mut k = 0;
                     spec! { invariant: k <= 3 && i < n }
                     while k < 3 { k += 1; }
                     i += k - 2;
                     break;
                 }
                 i += 1;
             }
             i
         }
         spec! { ensures: ret <= n }
         pub fn in_a_break_cannot_prove_this(n: u32) -> u32 {
             let mut i = 0;
             spec! { invariant: i <= n }
             while i < n {
                 if i == 7 {
                     let mut k = 0;
                     spec! { invariant: k <= 3 }
                     while k < 3 { k += 1; }
                     i += k;
                     break;
                 }
                 i += 1;
             }
             i
         }",
    );
}

/// The loop of a function that is run where it is called is proved there too, with the
/// caller's arguments.
#[test]
fn a_called_function_keeps_the_contracts_of_its_loops() {
    told_apart(
        "fn count(n: u32) -> u32 {
             let mut i = 0;
             spec! { invariant: i <= n, variant: n - i }
             while i < n { i += 1; }
             i
         }
         spec! { ensures: ret == n / 2 }
         pub fn calls(n: u32) -> u32 { count(n / 2) }
         spec! { ensures: ret == n / 2 }
         pub fn calls_cannot_prove_this(n: u32) -> u32 { count(n / 2 + 1) }

         fn add(x: &mut u32, n: u32) {
             let mut i = 0;
             spec! { invariant: *x == old(*x).wrapping_add(i) && i <= n }
             while i < n { *x = x.wrapping_add(1); i += 1; }
         }
         spec! { requires: a <= 1000 && n <= 1000, ensures: ret == a + 1 + n }
         pub fn writes(a: u32, n: u32) -> u32 { let mut v = a + 1; add(&mut v, n); v }
         spec! { requires: a <= 1000 && n <= 1000, ensures: ret == a + n }
         pub fn writes_cannot_prove_this(a: u32, n: u32) -> u32 {
             let mut v = a + 1;
             add(&mut v, n);
             v
         }

         const fn table() -> [u8; 4] {
             let mut t = [0; 4];
             let mut i = 0;
             spec! { invariant: i <= 4 }
             while i < 4 { t[i] = i as u8 * 3; i += 1; }
             t
         }
         const T: [u8; 4] = table();
         spec! { ensures: ret == 9 }
         pub fn a_constant_is_worked_out() -> u8 { T[3] }
         spec! { ensures: ret == 6 }
         pub fn a_constant_cannot_prove_this() -> u8 { T[3] }",
    );
}

/// In a contract over `for i in a..b`, `i` is the number that the next iteration gets.
#[test]
fn a_for_loop_counts_in_its_contract() {
    told_apart(
        "spec! { requires: n <= 100, ensures: ret == n * 2 }
         pub fn range(n: u8) -> u8 {
             let mut s = 0;
             spec! { invariant: s == i * 2 }
             for i in 0..n { s += 2; }
             s
         }
         spec! { requires: n <= 100, ensures: ret == n * 2 }
         pub fn range_cannot_prove_this(n: u8) -> u8 {
             let mut s = 0;
             spec! { invariant: s == i * 2 }
             for i in 0..n { if i != 50 { s += 2; } }
             s
         }
         spec! { ensures: ret == 5 }
         pub fn an_empty_range_stays_where_it_starts() -> u8 {
             let mut s = 5;
             spec! { invariant: s == i }
             for i in 5..3u8 { s += 1; }
             s
         }
         spec! { requires: n < 255, ensures: ret == n }
         pub fn inclusive(n: u8) -> u8 {
             let mut s = 0;
             spec! { invariant: s == i - 1 }
             for i in 1..=n { s += 1; }
             s
         }
         spec! { requires: n < 255, ensures: ret == n }
         pub fn inclusive_cannot_prove_this(n: u8) -> u8 {
             let mut s = 0;
             spec! { invariant: s == i - 1 }
             for i in 1..=n { if i != n { s += 1; } }
             s
         }
         spec! { ensures: ret as usize == xs.len() }
         pub fn enumerated(xs: &[u8]) -> u64 {
             let mut s = 0u64;
             spec! { invariant: s == i as u64 }
             for (i, _x) in xs.iter().enumerate() { s += 1; }
             s
         }
         spec! { ensures: ret as usize == xs.len() }
         pub fn enumerated_cannot_prove_this(xs: &[u8]) -> u64 {
             let mut s = 0u64;
             spec! { invariant: s <= i as u64 }
             for (i, x) in xs.iter().enumerate() { if *x != 3 || i > 9 { s += 1; } }
             s
         }
         spec! { requires: k < xs.len(), ensures: ret == 0 }
         pub fn cleared(xs: &mut [u8], k: usize) -> u8 {
             spec! { invariant: k < i && xs[k] == 0 || k >= i }
             for i in 0..xs.len() { xs[i] = 0; }
             xs[k]
         }
         spec! { requires: k < xs.len(), ensures: ret == 0 }
         pub fn cleared_cannot_prove_this(xs: &mut [u8], k: usize) -> u8 {
             spec! { invariant: k < i && xs[k] == 0 || k >= i }
             for i in 0..xs.len() { if i != 7 { xs[i] = 0; } }
             xs[k]
         }",
    );
}

/// A name in a contract is the variable that the code above the loop calls that.
#[test]
fn a_hidden_variable_is_not_the_one_that_is_meant() {
    told_apart(
        "spec! { ensures: ret == old(x) }
         pub fn shadowed(x: u32) -> u32 {
             let mut n = x;
             let mut x = 0;
             spec! { invariant: x + n == old(x) && x <= old(x) }
             while n > 0 { n -= 1; x += 1; }
             x
         }
         spec! { ensures: ret == 0 }
         pub fn shadowed_cannot_prove_this(x: u32) -> u32 {
             let mut n = x;
             let mut x = 0;
             spec! { invariant: x <= old(x) }
             while n > 0 { n -= 1; if x < 1 { x += 1; } }
             x
         }",
    );
    for (source, why) in [
        // The variable of a loop with an outer one of its name in sight.
        (
            "pub fn f(n: u8) -> u8 {
                 let i = 3;
                 spec! { invariant: i <= n }
                 for i in 0..n { drop(i); }
                 i
             }",
            "`i` stands for more than one variable here",
        ),
        (
            "pub fn f(n: u8) -> u8 {
                 let mut s = 0u16;
                 spec! { invariant: s + 1 == i as u16 }
                 for i in 1..=n { s += 1; }
                 s as u8
             }",
            "`i` is one past the end after the last iteration",
        ),
        (
            "pub fn f(xs: &[u8]) -> u8 {
                 spec! { invariant: x == 0 }
                 for x in xs { drop(x); }
                 0
             }",
            "`x` is the variable of the loop, and this iterator does not count",
        ),
        (
            "pub fn f(n: u8) -> u8 {
                 let mut m = 0;
                 spec! { invariant: old(m) == 0 }
                 while m < n { m += 1; }
                 m
             }",
            "`m` is no parameter",
        ),
    ] {
        let Some(o) = verify_src("f", &format!("{SPEC}{source}")) else { return };
        assert!(matches!(o, FnOutcome::Incomplete { .. }) && o.to_string().contains(why), "{o}");
    }
}

/// A contract that is on no loop, or on one that is not certainly the one it is written
/// over, is not passed over.
#[test]
fn a_loop_contract_that_finds_no_loop_is_refused() {
    for (body, why) in [
        // The loop outside never repeats, and the one in it is not what was meant.
        (
            "spec! { invariant: n >= 0 }
             loop { let mut i = 0; while i < n { i += 1; } break i }",
            "no loop that is certainly this one",
        ),
        (
            "let count = |n: u32| {
                 let mut i = 0;
                 spec! { invariant: i <= n }
                 while i < n { i += 1; }
                 i
             };
             count(n)",
            "no loop that is certainly this one",
        ),
        (
            "let mut i = 0;
             spec! { requires: n > 0, invariant: i <= n }
             while i < n { i += 1; }
             i",
            "`requires:` is about a function",
        ),
        (
            "let mut i = 0;
             spec! { variant: n - i }
             while i < n { i += 1; }
             i",
            "with no `invariant:`",
        ),
        (
            "let mut i = 0;
             spec! { invariant: i <= n, unwind: 3 }
             while i < n { i += 1; }
             i",
            "is not unwound",
        ),
        (
            "let mut i = 0;
             spec! { invariant: i <= n, invariants: i >= 0 }
             while i < n { i += 1; }
             i",
            "invariants",
        ),
    ] {
        let source = format!("{SPEC}pub fn f(n: u32) -> u32 {{\n{body}\n}}\n");
        let Some(o) = verify_src("f", &source) else { return };
        let FnOutcome::Skipped { reason } = &o else { panic!("{body}: {o}") };
        assert!(reason.contains(why), "{reason}");
    }
}

/// A loop can be run instead of proved, and then no more often than its own bound.
#[test]
fn a_loop_can_have_a_bound_of_its_own() {
    let run = |name: &str, bound: u32| {
        format!(
            "spec! {{ ensures: ret == 12 }}
             pub fn {name}() -> u32 {{
                 let mut c = 0;
                 spec! {{ unwind: {bound} }}
                 for _ in 0..12 {{ c += 1; }}
                 for _ in 0..2 {{ c += 0; }}
                 c
             }}\n"
        )
    };
    told_apart(&format!("{}{}", run("enough", 12), run("too_few_cannot_prove_this", 11)));
}

/// A failure is reported on the line it happens on, with the calls that lead there.
#[test]
fn a_failure_is_where_it_happens() {
    if rustc().is_none() {
        return;
    }
    let source = "\
fn third(x: u8) -> u8 {
    x + 1
}
fn second(x: u8) -> u8 {
    if x > 9 { third(x) } else { 0 }
}
/// ensures: true
pub fn deep(x: u8) -> u8 {
    let y = x / 2;
    second(y * 2 + x % 2)
}
/// ensures: true
pub fn asserts(x: u8) {
    if x > 3 {
        assert!(x != 7, \"seven\");
    }
}
/// ensures: ret >= 1
/// ensures: ret <= 100
pub fn promise(x: u8) -> u8 {
    x | 1
}
/// ensures: true
pub fn unknown(x: u8) -> u8 {
    let y = x & 1;
    std::env::args().count() as u8 & y
}
";
    let files = Files::new(&[("f.rs", source)]);
    let report = files.verify("f.rs", &probe_opts());
    let outcome = |name: &str| &report.outcomes.iter().find(|(n, _)| n == name).unwrap().1;
    let lines = |at: &[Site]| -> Vec<(usize, usize)> {
        assert!(at.iter().all(|s| s.file.as_deref() == Some(files.path("f.rs").as_path())));
        at.iter().map(|s| (s.line, s.col)).collect()
    };
    let FnOutcome::Failed { at, clause: None, .. } = outcome("deep") else { panic!("{report}") };
    assert_eq!(lines(at), [(2, 5), (5, 16), (10, 5)]);
    // The code of `assert!` is in the standard library, and the condition is here.
    let FnOutcome::Failed { at, .. } = outcome("asserts") else { panic!("{report}") };
    assert_eq!(lines(at)[0].0, 15);
    let FnOutcome::Failed { at, clause, .. } = outcome("promise") else { panic!("{report}") };
    assert_eq!((clause.as_deref(), at.len()), (Some("ret <= 100"), 0));
    let FnOutcome::Incomplete { reasons } = outcome("unknown") else { panic!("{report}") };
    assert_eq!(lines(&reasons[0].at)[0].0, 26);
    let text = report.to_string();
    for want in ["f.rs:2:5\n      called from", "`ret <= 100` — x = ", "f.rs:20:5"] {
        assert!(text.contains(want), "no `{want}` in\n{text}");
    }
}

/// The loops of a proof that need not end, as the report calls them.
fn may_not_end(outcomes: &[(String, FnOutcome)], name: &str) -> Vec<usize> {
    match pick(outcomes, name) {
        FnOutcome::Verified { may_not_end, .. } => may_not_end.iter().map(|at| at.line).collect(),
        o => panic!("`{name}` has to be verified, got: {o}"),
    }
}

/// What has an invariant is proved of what a loop leaves, and a report says so where nothing shows
/// that it leaves anything.
#[test]
fn a_loop_that_need_not_end_is_named() {
    let Some(out) = verify_all_src(
        r#"
/// ensures: ret == 7
/// invariant: true
pub fn for_ever(x: u8) -> u8 {
    let mut y = x;
    while y != 7 { y ^= 0; }
    y
}
/// ensures: ret == 1
pub fn calls(x: u8) -> u8 { for_ever(x) - 6 }
/// ensures: ret == n
/// invariant: i <= n
pub fn up(n: u32) -> u32 {
    let mut i = 0;
    while i < n { i += 1; }
    i
}
/// ensures: ret <= 1
/// invariant: m >= 1
/// variant: m
pub fn down(n: u32) -> u32 {
    let mut m = n.max(1);
    while m > 1 { m = m / 2; }
    m
}
/// ensures: ret <= 200
/// invariant: all <= 200
pub fn each(v: &[u8]) -> u8 {
    let mut all = 0;
    for x in v { all = (all ^ x) % 200; }
    all
}
/// ensures: ret == n
pub fn nothing_said(n: u32) -> u32 {
    let mut i = 0;
    while i < n { i += 1; }
    i
}
"#,
    ) else {
        return;
    };
    assert_eq!(may_not_end(&out, "for_ever"), [6]);
    assert_eq!(may_not_end(&out, "calls"), [6]);
    for name in ["up", "down", "each", "nothing_said"] {
        assert!(may_not_end(&out, name).is_empty(), "{name}: {}", pick(&out, name));
    }
    let said = pick(&out, "for_ever").to_string();
    let (_, at) = said.split_once(", if the loop at ").unwrap_or_else(|| panic!("{said}"));
    assert!(at.ends_with(":6:5 ends"), "{said}");
}
