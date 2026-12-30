//! What is always true of a struct that nobody wrote an `invariant:` for.
//!
//! No function here has a contract. One whose name ends in `_cannot_prove_this` can go wrong and
//! has to be refuted, and the rest can not and have to be verified. Each needs that something is
//! known of the fields, and what that is has to be found.

use crate::support::{Files, probe_opts, rustc};
use verif::mir::verify::{FileReport, FnOutcome, MirOptions};

fn run(source: &str) -> Option<FileReport> {
    rustc()?;
    let opts = MirOptions { all_functions: true, jobs: 4, ..probe_opts() };
    Some(Files::new(&[("f.rs", source)]).verify("f.rs", &opts))
}

fn found(report: &FileReport) -> Vec<String> {
    report.found.iter().map(|f| format!("{}: {}", f.of, f.says.join(", "))).collect()
}

/// Check every function, and that this and no more was found.
fn kept(source: &str, what: &[&str]) -> Option<FileReport> {
    let report = run(source)?;
    assert_eq!(found(&report), what, "{report}");
    for (name, o) in &report.outcomes {
        match name.ends_with("_cannot_prove_this") {
            true => assert!(matches!(o, FnOutcome::Failed { .. }), "`{name}`\n{report}"),
            false => assert!(o.is_verified(), "`{name}`\n{report}"),
        }
    }
    Some(report)
}

const STACK: &str = "
pub struct Stack { xs: [u32; 8], len: usize }
impl Stack {
    pub fn new() -> Self { Stack { xs: [0; 8], len: 0 } }
    pub fn push(&mut self, x: u32) -> bool {
        if self.len == 8 { return false; }
        self.xs[self.len] = x;
        self.len += 1;
        true
    }
    pub fn pop(&mut self) -> Option<u32> {
        if self.len == 0 { return None; }
        self.len -= 1;
        Some(self.xs[self.len])
    }
    pub fn as_slice(&self) -> &[u32] { &self.xs[..self.len] }
    pub fn top_cannot_prove_this(&self) -> u32 { self.xs[self.len] }
}
";

#[test]
fn a_length_is_at_most_what_there_is_room_for() {
    let report = kept(STACK, &["Stack: self.len <= self.xs.len()"]);
    let Some(report) = report else { return };
    let given = |of: &str| {
        let o = &report.outcomes.iter().find(|(n, _)| n == of).unwrap().1;
        matches!(o, FnOutcome::Verified { given, .. } if given == &["Stack"])
    };
    // What needs it says so, and what does not need it does not.
    assert!(given("push") && given("pop") && given("as_slice") && !given("new"), "{report}");
    let text = report.to_string();
    let said = "every `Stack` has `self.len <= self.xs.len()`: all that can change one keeps it";
    assert!(text.contains(said), "{text}");
}

/// Each breaks it in its own way, so nothing is known of the length and `as_slice` is wrong.
#[test]
fn one_function_that_does_not_keep_it_is_enough() {
    let ways = [
        "impl Stack { pub fn set(&mut self, n: usize) { self.len = n; } }",
        "impl Stack { pub fn of(n: usize) -> Stack { Stack { xs: [0; 8], len: n } } }",
        "impl Stack { pub fn raw(&mut self) -> &mut usize { &mut self.len } }",
        "impl Stack { pub fn both(&mut self) -> (&mut [u32], &mut usize) { (&mut self.xs, &mut self.len) } }",
        "impl Stack { pub fn swap(&mut self, n: &mut usize) { std::mem::swap(&mut self.len, n) } }",
        "impl Stack { pub fn with(&mut self, f: impl FnOnce(&mut usize)) { f(&mut self.len) } }",
        "pub const FULL: Stack = Stack { xs: [0; 8], len: 9 };",
        "impl Default for Stack { fn default() -> Stack { Stack { xs: [0; 8], len: 10 } } }",
        "impl Stack { pub fn part(&mut self, f: impl Fn()) { let n = self.len; self.len = 9; f(); self.len = n; } }",
        "impl Stack { pub fn late(&mut self, n: usize) { self.len = 9; assert!(n < 9); self.len = n; } }",
        "impl Stack { pub fn left(&mut self) -> Late<'_> { Late(self) } }
         pub struct Late<'a>(&'a mut Stack);
         impl Drop for Late<'_> { fn drop(&mut self) { self.0.len += 1; } }",
    ];
    for way in ways {
        let source = format!("{STACK}{way}");
        let Some(report) = run(&source) else { return };
        assert_eq!(found(&report), [""; 0], "{way}\n{report}");
        let (_, o) = report.outcomes.iter().find(|(n, _)| n == "as_slice").unwrap();
        assert!(matches!(o, FnOutcome::Failed { .. }), "{way}\n{report}");
    }
}

/// Every function in it keeps what it leaves, and one of them has a value in between that is not
/// like the others. What is given that one is not told that all of them are, and it is wrong for
/// it, also where nobody asks about the function that made it.
#[test]
fn a_function_is_told_nothing_that_is_not_true_of_all_it_is_given() {
    let within = |body: &str, more: &str| {
        format!(
            "pub struct Part {{ at: usize }}
             impl Part {{
                 pub fn new() -> Part {{ Part {{ at: 1 }} }}
                 /// ensures: ret <= 100
                 pub fn of(&self) -> usize {{ 100 / self.at }}
             }}
             {more}
             pub fn wrong() {{ {body} }}"
        )
    };
    let ways = [
        ("Part { at: 0 }.of();", ""),
        (
            "Whole { part: Part { at: 0 } }.of();",
            "pub struct Whole { pub part: Part }
          impl Whole { pub fn of(&self) -> usize { self.part.of() } }",
        ),
        ("ZERO.of();", "const ZERO: Part = Part { at: 0 };"),
        ("let f = |at| Part { at }.of(); f(0);", ""),
        ("let f = Part::of; f(&Part { at: 0 });", ""),
        ("Some(Part { at: 0 }).as_ref().map(Part::of);", ""),
        (
            "all(&[Part { at: 1 }, Part { at: 0 }]);",
            "pub fn all(s: &[Part]) -> usize { let mut t = 0; for p in s { t ^= p.of(); } t }",
        ),
        (
            "let p = Part { at: 0 }; let _ = p == p;",
            "impl PartialEq for Part { fn eq(&self, p: &Part) -> bool { self.of() == p.at } }",
        ),
        ("let _p = Part { at: 0 };", "impl Drop for Part { fn drop(&mut self) { self.of(); } }"),
        ("let mut p = Part::new(); p.at = 0; p.of(); p.at = 1;", ""),
    ];
    for (body, more) in ways {
        let source = within(body, more);
        let Some(report) = run(&source) else { return };
        assert_eq!(found(&report), [""; 0], "{body}\n{report}");
        // The one that has it in between has no contract, and is not looked at here.
        let report = Files::new(&[("f.rs", &source)]).verify("f.rs", &probe_opts());
        assert!(
            matches!(&report.outcomes[..], [(_, FnOutcome::Failed { .. })]),
            "{body}\n{report}"
        );
    }
    // One that is only called here can do without being told, and the others are.
    let private = "pub struct Part { at: usize }
        impl Part {
            pub fn new() -> Part { Part { at: 1 } }
            pub fn of(&self) -> usize { 100 / self.at }
            fn half(&self) -> usize { self.at / 2 }
            pub fn begin(&mut self) { self.at = 0; let n = self.half(); self.at = n + 1; }
        }";
    kept(private, &["Part: self.at != 0"]);
}

/// Nobody knows here what is done to `self`, or to one field of it. The others stay as they are.
#[test]
fn what_is_not_understood_could_break_it() {
    let nothing = [""; 0];
    let foreign = |what: &str, says: &[&str]| {
        let source = format!(
            "unsafe extern \"C\" {{ fn one(s: *mut Stack); fn row(s: *mut u32); fn number(s: *mut usize);
                 safe fn within(s: &mut u32); }}
             impl Stack {{ pub fn there(&mut self) {{ unsafe {{ {what} }} }} }} {STACK}"
        );
        let Some(report) = run(&source) else { return };
        assert_eq!(found(&report), says, "{what}: {report}");
        let all = report.outcomes.iter().find(|(n, _)| n == "as_slice").unwrap();
        assert_eq!(all.1.is_verified(), !says.is_empty(), "{what}: {report}");
    };
    foreign("one(self)", &nothing);
    foreign("number(&mut self.len)", &nothing);
    foreign("std::arch::asm!(\"mov qword ptr [{0}], 9\", in(reg) &mut self.len)", &nothing);
    foreign("row(&mut self.xs[0])", &nothing);
    foreign("within(&mut self.xs[0])", &["Stack: self.len <= self.xs.len()"]);
}

/// Like the ones above, but each puts it right before anybody can look.
#[test]
fn what_is_broken_for_a_while_is_kept() {
    let ways = [
        "impl Stack { pub fn cut(&mut self, n: usize) { self.len = n; if n > 8 { self.len = 8; } } }",
        "impl Stack { pub fn of(n: usize) -> Stack { Stack { xs: [0; 8], len: n.min(8) } } }",
        "impl Stack { fn raw(&mut self) -> &mut usize { &mut self.len }
                      pub fn clear(&mut self) { *self.raw() = 0; } }",
        "impl Stack { fn set(&mut self, n: usize) { self.len = n; }
                      pub fn fill(&mut self) { self.set(8); } }",
        "impl Stack { pub fn part(&mut self, f: impl Fn()) { let n = self.len; self.len = 0; f(); self.len = n; } }",
        "impl Stack { pub fn late(&mut self, n: usize) { assert!(n < 9); self.len = 9; self.len = n; } }",
        "pub const FULL: Stack = Stack { xs: [0; 8], len: 8 };",
        "impl Default for Stack { fn default() -> Stack { Stack { xs: [0; 8], len: 5 } } }",
    ];
    for way in ways {
        let source = format!("{STACK}{way}");
        let Some(report) = run(&source) else { return };
        assert_eq!(found(&report), ["Stack: self.len <= self.xs.len()"], "{way}\n{report}");
        let (_, o) = report.outcomes.iter().find(|(n, _)| n == "as_slice").unwrap();
        assert!(o.is_verified(), "{way}\n{report}");
    }
}

#[test]
fn whoever_calls_what_is_unsafe_sees_to_it() {
    let more = "impl Stack {
        /// # Safety
        /// There is room for so many.
        pub unsafe fn set_len(&mut self, n: usize) { self.len = n; }
        pub fn clear(&mut self) { unsafe { self.set_len(0) } }
    }";
    let what = ["Stack: self.len <= self.xs.len()"];
    let Some(report) = kept(&format!("{STACK}{more}"), &what) else { return };
    assert_eq!(report.found[0].as_long_as, ["Stack::set_len"]);
    let text = report.to_string();
    assert!(
        text.contains("as long as whoever calls `Stack::set_len`, `unsafe` as it is"),
        "{text}"
    );

    // The crate itself does not see to it.
    let more = "impl Stack {
        pub unsafe fn set_len(&mut self, n: usize) { self.len = n; }
        pub fn clear(&mut self) { unsafe { self.set_len(9) } }
    }";
    let report = run(&format!("{STACK}{more}")).unwrap();
    assert_eq!(found(&report), [""; 0], "{report}");
}

#[test]
fn a_field_that_others_write_has_none() {
    let source = STACK.replace("len: usize }", "pub len: usize }");
    let Some(report) = run(&source) else { return };
    assert_eq!(found(&report), [""; 0], "{report}");
    let failed = |of: &str| {
        let o = &report.outcomes.iter().find(|(n, _)| n == of).unwrap().1;
        matches!(o, FnOutcome::Failed { .. })
    };
    assert!(failed("push") && failed("pop") && failed("as_slice"), "{report}");
}

#[test]
fn two_fields_go_together() {
    kept(
        "pub struct Ring<const N: usize> { xs: [u8; N], head: usize, len: usize }
         impl<const N: usize> Ring<N> {
             pub const fn new() -> Self { Ring { xs: [0; N], head: 0, len: 0 } }
             pub fn push(&mut self, x: u8) -> bool {
                 if self.len == N { return false; }
                 let at = (self.head + self.len) % N;
                 self.xs[at] = x;
                 self.len += 1;
                 true
             }
             pub fn pop(&mut self) -> Option<u8> {
                 if self.len == 0 { return None; }
                 let x = self.xs[self.head];
                 self.bump();
                 self.len -= 1;
                 Some(x)
             }
             fn bump(&mut self) { self.head = if self.head + 1 >= N { 0 } else { self.head + 1 }; }
             pub fn free(&self) -> usize { N - self.len }
             pub fn first_cannot_prove_this(&self) -> u8 { self.xs[self.head] }
         }",
        &["Ring: self.len <= self.xs.len(), self.head < self.xs.len() || self.head == 0"],
    );
    kept(
        "pub struct Span { lo: u32, hi: u32 }
         impl Span {
             pub fn new(a: u32, b: u32) -> Self { Span { lo: a.min(b), hi: a.max(b) } }
             pub fn len(&self) -> u32 { self.hi - self.lo }
             pub fn shrink(&mut self) { if self.lo < self.hi { self.lo += 1; } }
             pub fn half(&self) -> u32 { self.lo + (self.hi - self.lo) / 2 }
             pub fn twice_cannot_prove_this(&self) -> u32 { self.len() * 2 }
         }",
        &["Span: self.lo <= self.hi"],
    );
}

/// `hi += n` can panic when `lo` was written already, and who catches that has a `Span` that
/// ends before it begins.
#[test]
fn it_is_true_after_a_panic_too() {
    let source = |shift: &str| {
        format!(
            "pub struct Span {{ lo: u32, hi: u32 }}
             impl Span {{
                 pub fn new(a: u32, b: u32) -> Self {{ Span {{ lo: a.min(b), hi: a.max(b) }} }}
                 pub fn len(&self) -> u32 {{ self.hi - self.lo }}
                 pub fn shift_cannot_prove_this(&mut self, n: u32) {{ {shift} }}
             }}"
        )
    };
    let Some(report) = run(&source("self.lo += n; self.hi += n;")) else { return };
    assert_eq!(found(&report), [""; 0], "{report}");
    kept(&source("self.hi += n; self.lo += n;"), &["Span: self.lo <= self.hi"]);
}

/// What is dropped on the way out is looked at by its destructor.
#[test]
fn a_destructor_sees_what_a_panic_leaves() {
    let source = |body: &str| {
        format!(
            "pub struct Guard {{ xs: [u8; 4], n: usize }}
             impl Guard {{ pub fn new() -> Guard {{ Guard {{ xs: [0; 4], n: 0 }} }} }}
             impl Drop for Guard {{ fn drop(&mut self) {{ self.xs[self.n] = 1; }} }}
             pub fn f_cannot_prove_this(k: u8) {{ let mut g = Guard::new(); {body} }}"
        )
    };
    let Some(report) = run(&source("g.n = 4; assert!(k > 1); g.n = 0;")) else { return };
    assert_eq!(found(&report), [""; 0], "{report}");
    kept(&source("g.n = 3; assert!(k > 1); g.n = 0;"), &["Guard: self.n < self.xs.len()"]);
}

#[test]
fn what_is_in_another_struct_is_known_as_well() {
    kept(
        &format!(
            "{STACK}
             pub struct Two {{ pub a: Stack, pub b: Vec<Stack> }}
             impl Two {{
                 pub fn all(&self) -> usize {{ 16 - self.a.len }}
                 pub fn some(&self, i: usize) -> usize {{
                     match self.b.get(i) {{ Some(s) => 8 - s.len, None => 0 }}
                 }}
                 pub fn less_cannot_prove_this(&self) -> usize {{ 7 - self.a.len }}
             }}"
        ),
        &["Stack: self.len <= self.xs.len()"],
    );
}

/// Nothing makes a value of it, so there is nothing that all of them could have in common.
#[test]
fn a_struct_that_nobody_makes_has_none() {
    let source = "pub struct S { xs: [u8; 4], n: usize }
        impl S { pub fn get(&self) -> u8 { self.xs[self.n] } pub fn reset(&mut self) { self.n = 0; } }";
    let Some(report) = run(source) else { return };
    assert_eq!(found(&report), [""; 0], "{report}");
}

/// A trait may say of a type that whatever bytes there are make one.
#[test]
fn code_elsewhere_may_make_one_of_anything() {
    let source = |of: &str| {
        format!(
            "pub struct S {{ n: usize }}
             impl S {{
                 pub fn new() -> S {{ S {{ n: 0 }} }}
                 pub fn get(&self, xs: &[u8; 4]) -> u8 {{ if self.n > 3 {{ panic!() }} xs[self.n] }}
             }} {of}"
        )
    };
    // Not what this is about: there is nothing in it that the field could be compared with.
    let Some(report) = run(&source("")) else { return };
    assert_eq!(found(&report), [""; 0], "{report}");
    let mine = "#[derive(Clone)] pub struct T { n: usize, xs: [u8; 4] }
        impl T { pub fn new() -> T { T { n: 0, xs: [0; 4] } } pub fn get(&self) -> u8 { self.xs[self.n] } }";
    let what = found(&run(mine).unwrap());
    assert_eq!(what, ["T: self.n < self.xs.len()"]);
    let files = Files::new(&[
        (
            "pod.rs",
            "pub unsafe trait Pod {} pub fn any<T: Pod>() -> T { unsafe { std::mem::zeroed() } }",
        ),
        ("f.rs", &format!("{mine} unsafe impl pod::Pod for T {{}}")),
    ]);
    let opts = MirOptions { all_functions: true, ..files.with_library("pod", "rlib") };
    let report = files.verify("f.rs", &opts);
    assert_eq!(found(&report), [""; 0], "{report}");
}

/// What is found is kept for the next run like a verdict, and only looked for where it is asked.
#[test]
fn it_is_the_same_from_the_cache() {
    if rustc().is_none() {
        return;
    }
    let files = Files::new(&[("f.rs", STACK)]);
    let opts = MirOptions { all_functions: true, cache: Some(files.path("cache")), ..probe_opts() };
    let first = files.verify("f.rs", &opts).to_string();
    let second = files.verify("f.rs", &opts).to_string();
    assert!(first == second && first.contains("every `Stack` has"), "{first}\n{second}");
    let without = files.verify("f.rs", &MirOptions { search: false, ..opts });
    assert_eq!(found(&without), [""; 0], "{without}");
    let failed = without.outcomes.iter().filter(|(_, o)| matches!(o, FnOutcome::Failed { .. }));
    assert_eq!(failed.count(), 4, "{without}");
}

/// One with an `invariant:` of its own is taken at its word, and what a function without a
/// contract is given has it.
#[test]
fn an_invariant_that_is_written_is_the_one() {
    let source = STACK.replace("pub struct", "/// invariant: self.len < 8\npub struct");
    let Some(report) = run(&source) else { return };
    assert_eq!(found(&report), [""; 0], "{report}");
    let failed = report.outcomes.iter().filter(|(_, o)| matches!(o, FnOutcome::Failed { .. }));
    let failed: Vec<&str> = failed.map(|(n, _)| n.as_str()).collect();
    assert_eq!(failed, ["push"], "{report}");
}
