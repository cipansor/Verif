//! Functions that are long. The time a proof takes must not run away from the size of what is
//! proved, so each of these is there with about ten times as many parts as a person writes, and
//! has the time that any function has.

use crate::support::{Files, probe_opts, rustc};
use std::fmt::Write;
use verif::mir::verify::{FnOutcome, MirOptions};

/// `text` once for each number, with `#` for the number.
fn each(n: u32, text: &str) -> String {
    (0..n).fold(String::new(), |all, i| all + &text.replace('#', &i.to_string()))
}

/// Check a function twice, with a contract that is true of it and with one that just is not.
fn told_apart(before: &str, [right, wrong]: [&str; 2], function: &str) {
    if rustc().is_none() {
        return;
    }
    let mut source = before.to_string();
    for (name, contract) in [("right", right), ("wrong", wrong)] {
        write!(source, "{contract}\n{}\n", function.replace("NAME", name)).unwrap();
    }
    let files = Files::new(&[("f.rs", &source)]);
    let time_budget = Some(std::time::Duration::from_secs(10));
    let options = MirOptions { jobs: 2, time_budget, ..probe_opts() };
    let report = files.verify("f.rs", &options);
    let of = |name: &str| &report.outcomes.iter().find(|(n, _)| n == name).expect(name).1;
    assert!(of("right").is_verified(), "{}", of("right"));
    assert!(matches!(of("wrong"), FnOutcome::Failed { .. }), "{}", of("wrong"));
}

#[test]
fn a_branch_after_another() {
    let steps = each(150, " if a[#] { x += 1; }\n");
    told_apart(
        "",
        [
            "/// requires: b < 1000\n/// ensures: ret <= b + 150",
            "/// requires: b < 1000\n/// ensures: ret <= b + 149",
        ],
        &format!("pub fn NAME(a: &[bool; 150], b: u32) -> u32 {{\n let mut x = b;\n{steps} x\n}}"),
    );
}

#[test]
fn a_loop_after_another() {
    let steps = each(40, " for x in s { t ^= x.wrapping_add(#); }\n");
    told_apart(
        "",
        [
            "/// requires: s.len() < 1000\n/// steps: 40 * s.len() + 100",
            "/// requires: s.len() < 1000\n/// steps: 39 * s.len() + 4",
        ],
        &format!("pub fn NAME(s: &[u32]) -> u32 {{\n let mut t = 0u32;\n{steps} t\n}}"),
    );
}

#[test]
fn a_call_after_another() {
    let functions = each(100, "fn g#(x: u32) -> u32 { if x > # { x - # } else { 0 } }\n");
    let steps = each(100, " x = g#(x);\n");
    told_apart(
        &functions,
        [
            "/// ensures: ret <= a && (a < 4951 || ret == a - 4950)",
            "/// ensures: ret <= a && (a < 4951 || ret == a - 4949)",
        ],
        &format!("pub fn NAME(a: u32) -> u32 {{\n let mut x = a;\n{steps} x\n}}"),
    );
}

#[test]
fn an_element_after_another() {
    let steps = each(150, " t += s[#] as u32;\n");
    told_apart(
        "",
        [
            "/// requires: s.len() == 150\n/// ensures: ret <= 150",
            "/// requires: s.len() == 149\n/// ensures: ret <= 150",
        ],
        &format!("pub fn NAME(s: &[bool]) -> u32 {{\n let mut t = 0;\n{steps} t\n}}"),
    );
}

/// More blocks than a short function may run.
#[test]
fn a_match_with_many_arms() {
    let arms = each(1200, "  # => (a * 37 % 256) as u8 ^ 1,\n");
    told_apart(
        "",
        ["/// ensures: a < 1200 || ret == 7", "/// ensures: a < 1199 || ret == 7"],
        &format!("pub fn NAME(a: u32) -> u8 {{\n match a {{\n{arms}  _ => 7,\n }}\n}}"),
    );
}
