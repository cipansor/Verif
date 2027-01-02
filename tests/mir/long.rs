//! Functions that are long. The time a proof takes must not run away from the size of what is
//! proved, so each of these is there with about ten times as many parts as a person writes, and
//! has the time that any function has.

use crate::support::{Files, probe_opts, rustc};
use std::fmt::Write;
use std::time::{Duration, Instant};
use verif::mir::verify::{Dump, FnOutcome, MirOptions};

/// `text` once for each number, with `#` for the number.
fn each(n: u32, text: &str) -> String {
    (0..n).fold(String::new(), |all, i| all + &text.replace('#', &i.to_string()))
}

/// Check a function twice, with a contract that is true of it and with one that just is not.
fn told_apart(before: &str, contracts: [&str; 2], function: &str) {
    told_apart_in(Duration::from_secs(10), before, contracts, function);
}

/// The same in a time that is more than it takes on a machine that has much else to do, and less
/// than it took before.
fn told_apart_in(time: Duration, before: &str, [right, wrong]: [&str; 2], function: &str) {
    if rustc().is_none() {
        return;
    }
    let mut source = before.to_string();
    for (name, contract) in [("right", right), ("wrong", wrong)] {
        write!(source, "{contract}\n{}\n", function.replace("NAME", name)).unwrap();
    }
    let files = Files::new(&[("f.rs", &source)]);
    let options = MirOptions { jobs: 2, time_budget: Some(time), ..probe_opts() };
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

/// As where a search picks the two rarest bytes of a text. Every item is looked up in a table, and
/// so is what was found so far.
#[test]
fn a_table_of_every_byte() {
    let ranks: Vec<String> = (0..256u32).map(|i| (i * 167 % 251).to_string()).collect();
    told_apart_in(
        Duration::from_secs(30),
        &format!(
            "const RANK: [u8; 256] = [{}];\nfn rank(b: u8) -> u8 {{ RANK[b as usize] }}\n",
            ranks.join(", ")
        ),
        [
            "/// requires: s.len() > 1\n/// ensures: ret.0 != ret.1",
            "/// requires: s.len() > 1\n/// ensures: ret.0 > ret.1",
        ],
        r"pub fn NAME(s: &[u8]) -> (u8, u8) {
            let (mut a, mut i) = (s[0], 0);
            let (mut b, mut j) = (s[1], 1);
            if rank(b) < rank(a) {
                std::mem::swap(&mut a, &mut b);
                std::mem::swap(&mut i, &mut j);
            }
            for (k, &x) in s.iter().enumerate().take(255).skip(2) {
                if rank(x) < rank(a) {
                    (b, j, a, i) = (a, i, x, u8::try_from(k).unwrap());
                } else if x != a && rank(x) < rank(b) {
                    (b, j) = (x, u8::try_from(k).unwrap());
                }
            }
            assert_ne!(i, j);
            (i, j)
        }",
    );
}

/// What was there is in front of what is inserted and behind it: written out in full, it would be
/// there twice as often with every step.
#[test]
fn an_insertion_after_another() {
    let steps = each(80, " v.insert(i + # % 7, #);\n");
    told_apart(
        "",
        [
            "/// requires: v.len() < 1000 && i + 7 <= v.len()\n\
             /// ensures: v[i + 86] == old(v[i + 6]) && v[i] == 77 && v[i + 80] == old(v[i])",
            "/// requires: v.len() < 1000 && i + 7 <= v.len()\n\
             /// ensures: v[i + 86] == old(v[i + 5]) && v[i] == 77 && v[i + 80] == old(v[i])",
        ],
        &format!("pub fn NAME(v: &mut Vec<u32>, i: usize) {{\n{steps}}}"),
    );
}

/// The same of what is moved, and written then.
#[test]
fn a_move_after_another() {
    let steps = each(40, " v.copy_within(i..i + 9, # % 7);\n v[i + 9] = #;\n v.swap(i, 50 + #);\n");
    told_apart(
        "",
        [
            "/// requires: v.len() == 100 && 20 <= i && i < 40\n\
             /// ensures: v[i + 9] == 39 && v[i + 8] == old(v[i + 8]) && v[89] == old(v[88])",
            "/// requires: v.len() == 100 && 20 <= i && i < 40\n\
             /// ensures: v[i + 9] == 39 && v[i + 8] == old(v[i + 8]) && v[89] == old(v[89])",
        ],
        &format!("pub fn NAME(v: &mut [u32], i: usize) {{\n{steps}}}"),
    );
}

/// Nor is a sequence copied for the two ways that lead past an `if`.
#[test]
fn a_write_on_one_way_after_another() {
    let steps = each(80, " if a[#] { v[i + # % 7] = #; w.push(#); }\n");
    told_apart(
        "",
        [
            "/// requires: v.len() < 1000 && i + 7 < v.len() && w.len() == 0\n\
             /// ensures: v[i + 7] == old(v[i + 7]) && w.len() <= 80 && (!a[79] || v[i + 2] == 79)",
            "/// requires: v.len() < 1000 && i + 7 < v.len() && w.len() == 0\n\
             /// ensures: v[i + 6] == old(v[i + 6]) && w.len() <= 80 && (!a[79] || v[i + 2] == 79)",
        ],
        &format!(
            "pub fn NAME(a: &[bool; 80], v: &mut [u32], w: &mut Vec<u32>, i: usize) {{\n{steps}}}"
        ),
    );
}

/// A slice that is cut on some of the ways is one slice still.
#[test]
fn a_cut_on_one_way_after_another() {
    let steps = each(
        40,
        " if a[#] { v = &mut v[1..]; v[0] = #; }\n \
          v = if b[#] { let n = v.len(); &mut v[..n - 1] } else { &mut v[1..] };\n",
    );
    told_apart(
        "",
        [
            "/// requires: v.len() >= 90\n/// ensures: ret >= v.len() - 80 && ret <= v.len() - 40",
            "/// requires: v.len() >= 90\n/// ensures: ret >= v.len() - 79 && ret <= v.len() - 40",
        ],
        &format!(
            "pub fn NAME(a: &[bool; 40], b: &[bool; 40], mut v: &mut [u32]) -> usize {{\n\
             {steps} v.len()\n}}"
        ),
    );
}

/// Each `match` begins with what any arm of the last one ended with.
#[test]
fn a_match_after_another() {
    let steps = each(
        40,
        " e = match e {\n  E::A(x) if x > # => E::B { x: x as u8, y: # },\n  \
          E::A(x) => E::A(x + 1),\n  E::B { x, y } => E::A(x as u32 + y as u32),\n  \
          E::C => E::C,\n };\n",
    );
    told_apart(
        "#[derive(Clone, Copy)] pub enum E { A(u32), B { x: u8, y: u8 }, C }\n",
        ["/// ensures: ret <= 294", "/// ensures: ret <= 250"],
        &format!(
            "pub fn NAME(mut e: E) -> u32 {{\n{steps} \
             match e {{ E::A(x) => x, E::B {{ x, .. }} => x as u32, E::C => 7 }}\n}}"
        ),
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

/// How long it takes to check every function of a source that has `text` once for each number,
/// with `$` for the number, without what `rustc` takes. All of them have to hold.
fn time_of(before: &str, text: &str, n: u32) -> Duration {
    let all: String = (0..n).map(|i| text.replace('$', &i.to_string())).collect();
    let files = Files::new(&[("f.rs", &(before.to_string() + &all))]);
    let options = MirOptions { jobs: 1, ..probe_opts() };
    let dump = Dump::of_file(&files.path("f.rs"), &options).unwrap();
    let start = Instant::now();
    let report = dump.verify(&dump.specs().unwrap(), &[], &options).unwrap();
    let took = start.elapsed();
    assert!(report.outcomes.len() >= n as usize && report.missing.is_empty());
    for (name, o) in &report.outcomes {
        assert!(o.is_verified(), "{name}: {o}");
    }
    took
}

/// A crate that is eight times as big takes about eight times as long, and not sixty-four: to
/// find what a call or a name means must not go over everything that there is.
#[test]
fn a_crate_of_many_items() {
    if rustc().is_none() {
        return;
    }
    let generic = "fn same<T: Copy>(t: T) -> T { let k = |x: T| x; k(t) }\n";
    let shapes = [
        (
            "",
            "mod m$ {
             trait Tr: Copy { const C: u8; fn a(self) -> u8; }
             #[derive(Clone, Copy)] pub struct S(u8);
             impl Tr for S { const C: u8 = 2; fn a(self) -> u8 { self.0 } }
             impl Tr for u8 { const C: u8 = 1; fn a(self) -> u8 { self } }
             /// ensures: ret == (t.a() ^ T::C)
             fn f<T: Tr>(t: T) -> u8 { t.a() ^ T::C }
             }\n",
        ),
        (
            generic,
            "#[derive(Clone, Copy)] pub struct S$(u8);
             const B$: u8 = 1; impl S$ { pub const A: u8 = B$ + 1; }
             /// ensures: ret.0 == S$::A
             pub fn f$() -> S$ { same(S$(S$::A)) }\n",
        ),
        (
            "",
            "/// invariant: self.a <= 9
             pub struct S$ { a: u32 }
             impl S$ { pub fn up(&mut self) { if self.a < 9 { self.a += 1; } } }\n",
        ),
    ];
    for (before, text) in shapes {
        // Whatever else the machine does can only make it longer.
        let mut best = (Duration::MAX, Duration::MAX);
        for _ in 0..4 {
            let (few, many) = (time_of(before, text, 100), time_of(before, text, 800));
            best = (best.0.min(few), best.1.min(many));
            if best.1 < best.0 * 16 {
                break;
            }
        }
        println!("{best:?}");
        assert!(best.1 < best.0 * 24, "{best:?} for 100 and for 800 of\n{text}");
    }
}

/// A tree has more trees in it, as deep as it goes. What becomes one of two of them is not looked
/// through for that, a box is not copied with all that is in it, and a closure that calls the
/// function that it is in is not followed into itself. The first two ran out of stack.
#[test]
fn a_tree_is_followed_no_further_than_it_is_looked_at() {
    if rustc().is_none() {
        return;
    }
    let source = r#"
pub enum Expr { Num(u32), Add(Box<Expr>, Box<Expr>), Neg(Box<Expr>) }
/// ensures: true
pub fn chosen(e: &mut Expr, f: Expr, g: Expr, c: bool) { *e = if c { f } else { g }; }
/// ensures: ret == 0
pub fn chosen_cannot_prove_this(mut e: Expr, f: Expr, c: bool) -> u32 {
    if c { e = f; }
    let mut n = 0;
    for _ in 0..3 { n += 1 }
    match e { Expr::Num(k) => k, _ => n - 3 }
}

pub enum Json { Num(f64), Map(Vec<(String, Json)>) }
impl Json {
    /// ensures: true
    pub fn has_a_number(&self) -> bool {
        match self { Json::Map(v) => v.iter().any(|x| x.1.has_a_number()), Json::Num(_) => true }
    }
    /// ensures: true
    pub fn depth(&self) -> usize {
        match self { Json::Map(v) => v.iter().map(|x| x.1.depth()).max().unwrap_or(0), _ => 1 }
    }
}

pub struct Tree { v: u32, l: Option<Box<Tree>>, r: Option<Box<Tree>> }
impl Tree {
    /// ensures: true
    pub fn insert(&mut self, x: u32) {
        let side = if x < self.v { &mut self.l } else { &mut self.r };
        match side {
            Some(t) => t.insert(x),
            None => *side = Some(Box::new(Tree { v: x, l: None, r: None })),
        }
    }
    /// ensures: true
    pub fn put(&mut self, x: u32) {
        let mut at = self;
        loop {
            let side = if x < at.v { &mut at.l } else { &mut at.r };
            match side {
                Some(t) => at = t,
                None => {
                    *side = Some(Box::new(Tree { v: x, l: None, r: None }));
                    return;
                }
            }
        }
    }
}
"#;
    let files = Files::new(&[("f.rs", source)]);
    let time_budget = Some(Duration::from_secs(4));
    let start = Instant::now();
    let options = MirOptions { jobs: 2, time_budget, ..probe_opts() };
    let report = files.verify("f.rs", &options);
    let took = start.elapsed();
    let of = |name: &str| &report.outcomes.iter().find(|(n, _)| n == name).expect(name).1;
    assert!(of("chosen").is_verified(), "{}", of("chosen"));
    let wrong = of("chosen_cannot_prove_this");
    assert!(matches!(wrong, FnOutcome::Failed { .. }), "{wrong}");
    // One question that is under way is not broken off.
    assert!(took < Duration::from_secs(60), "{took:?}\n{report}");
}

/// Each step down a list can be the last one, and the ends that these ways have are many times the
/// same. There are as many ways down as steps, and not twice as many for each.
#[test]
fn the_end_of_a_list_is_as_many_ways_away_as_it_has_steps() {
    told_apart_in(
        Duration::from_secs(20),
        "pub unsafe fn raw(p: *const u32) -> u32 { *p }
        pub struct N { v: u32, next: Option<Box<N>> }
        type L = Option<Box<N>>;
        fn end(n: u32, at: &mut L) -> &mut L {
            if n == 0 { return at }
            match at { Some(_) => end(n - 1, &mut at.as_mut().unwrap().next), None => at }
        }",
        [
            "/// requires: k < 24\n/// ensures: result == k",
            "/// requires: k < 24\n/// ensures: result != 23",
        ],
        "pub fn NAME(mut n: N, k: u32) -> u32 { let at = end(k, &mut n.next); *at = None; k }",
    );
}

/// A macro that is given a table, and makes two of it. Each row was copied for every other one.
#[test]
fn a_macro_over_a_long_table() {
    let text = |rows: u32| {
        let rows = each(rows, "\"name#\" # 7 0x5ee,\n");
        format!(
            "macro_rules! table {{ ($($name:literal $a:literal $b:literal $c:literal,)*) => {{
                 pub static NAMES: &[&str] = &[$($name),*];
                 pub static INFO: &[(u16, u16, u16)] = &[$(($a, $b, $c)),*];
             }}; }}\ntable! {{ {rows} }}"
        )
    };
    let time = |rows: u32| {
        let text = text(rows);
        let one = || {
            let start = Instant::now();
            std::hint::black_box(verif::mir::spec::extract(&text));
            start.elapsed()
        };
        (0..5).map(|_| one()).min().unwrap()
    };
    // It is 32 times as much, and 1024 times as long where each row is gone through for every other.
    // What else the machine does is far from either.
    let (few, many) = (time(2000), time(64_000));
    assert!(many < few * 180, "{few:?} for 2000 rows, and {many:?} for 64000");
}
