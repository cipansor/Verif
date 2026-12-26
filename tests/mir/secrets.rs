//! Random structs with fields that nobody else can write, against every state that they get into.
//!
//! No `invariant:` is written, so what is known of a field is what is found by looking at every
//! function that can change it. Each program is run as somebody could who uses it: from what the
//! constructors give, one method after the other, a panic caught and the value used on. A method
//! that panics in any of the states that this comes to must not be verified.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{Dice, compile_and_run, probe_opts, rustc, sweep};
use std::fmt::Write;
use verif::mir::verify::{FnOutcome, MirOptions, verify_file};

/// What a method can do that only looks. Each panics for some values of the fields.
const LOOKS: [&str; 9] = [
    "self.xs[self.n as usize]",
    "self.xs[self.m as usize]",
    "self.m - self.n",
    "4 - self.n",
    "self.n - 1",
    "10 / self.m",
    "self.xs[self.n as usize..self.m as usize].len() as u8",
    "self.xs[..self.n as usize].len() as u8",
    "if self.k { self.xs[self.n as usize - 1] } else { 0 }",
];

struct Program {
    /// Whether `n` can be written by anybody.
    open: bool,
    constant: Option<String>,
    new: String,
    helper: String,
    /// What each method is given besides `self` and `x`, what it gives, and its body.
    methods: Vec<(usize, String)>,
    looks: Vec<&'static str>,
}

/// What a method takes and gives, how it is called, and what is done with what it gives.
const KINDS: [[&str; 4]; 4] = [
    ["", "()", "", "let _ = r;"],
    ["", "&mut u8", "", "*r = w;"],
    [", o: &mut S", "()", ", &mut t", "let _ = r;"],
    ["", "Option<S>", "", "if let Some(r) = r { out.push(r); }"],
];

impl Program {
    fn new(dice: &mut Dice) -> Program {
        let some = |dice: &mut Dice, n: usize, two: bool| {
            let mut out = String::new();
            for _ in 0..1 + dice.roll(n) {
                statement(dice, &mut out, 2, two);
            }
            out
        };
        let methods = (0..2 + dice.roll(2)).map(|_| {
            let kind = [0, 0, 0, 0, 1, 2, 2, 3][dice.roll(8)];
            let mut body = some(dice, 3, kind == 2);
            body += &match kind {
                1 => format!("        &mut self.{}\n", dice.pick(&["n", "m"])),
                3 => format!(
                    "        if {} {{ return None; }}\n        Some({})\n",
                    test(dice),
                    made(dice)
                ),
                _ => String::new(),
            };
            (kind, body)
        });
        let methods = methods.collect();
        let literal = |dice: &mut Dice| dice.pick(&["0", "1", "2", "4", "5"]).to_string();
        let constant = (dice.roll(6) == 0).then(|| {
            format!(
                "S {{ n: {}, m: {}, k: {}, xs: [0; 4] }}",
                literal(dice),
                literal(dice),
                dice.pick(&["true", "false"])
            )
        });
        let start = match dice.roll(3) {
            0 => made(dice).replace("self.", "Z."),
            1 => "S { n: 0, m: 4, k: false, xs: [0; 4] }".to_string(),
            _ => "S { n: 0, m: 0, k: false, xs: [0; 4] }".to_string(),
        };
        Program {
            open: dice.roll(12) == 0,
            constant,
            new: start,
            helper: some(dice, 2, false).replace("self.h(x);", "self.k = !self.k;"),
            methods,
            looks: (0..3).map(|_| LOOKS[dice.roll(LOOKS.len())]).collect(),
        }
    }

    fn text(&self, i: usize) -> String {
        let of = if self.open { "pub " } else { "" };
        let mut out = format!(
            "pub mod m{i} {{
#[derive(Clone)]
pub struct S {{ {of}n: u8, m: u8, k: bool, xs: [u8; 4] }}
const Z: S = S {{ n: 0, m: 0, k: false, xs: [0; 4] }};
impl S {{
    pub fn new(x: u8) -> S {{ {} }}
    fn h(&mut self, x: u8) {{\n{}    }}\n",
            self.new, self.helper
        );
        for (j, (kind, body)) in self.methods.iter().enumerate() {
            let [args, gives, ..] = KINDS[*kind];
            let _ = write!(
                out,
                "    pub fn f{j}(&mut self, x: u8{args}) -> {gives} {{\n{body}    }}\n"
            );
        }
        for (j, look) in self.looks.iter().enumerate() {
            let _ = writeln!(out, "    pub fn g{j}(&self) -> u8 {{ {look} }}");
        }
        out += "}\n";
        if let Some(c) = &self.constant {
            let _ = writeln!(out, "pub const C: S = {c};");
        }
        out
    }

    /// The names of what is run, in the order in which `runs` tells whether it panics.
    fn names(&self) -> Vec<String> {
        let methods = (0..self.methods.len()).map(|j| format!("f{j}"));
        let looks = (0..self.looks.len()).map(|j| format!("g{j}"));
        ["new".to_string()].into_iter().chain(methods).chain(looks).collect()
    }

    /// Whether each function panics in any state that the struct gets into.
    fn runs(&self) -> String {
        let all = self.names().len();
        let mut out = format!(
            "fn key(s: &S) -> usize {{ s.n as usize | (s.m as usize) << 8 | (s.k as usize) << 16 }}
fn caught<R>(f: impl FnOnce() -> R) -> Option<R> {{
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).ok()
}}
pub fn all() -> String {{
    let mut bad = [false; {all}];
    let mut seen = vec![false; 1 << 17];
    let mut known: Vec<S> = Vec::new();
    let mut out: Vec<S> = Vec::new();
    const X: [u8; 8] = [0, 1, 2, 3, 4, 5, 9, 255];
    for x in X {{ match caught(|| S::new(x)) {{ Some(s) => out.push(s), None => bad[0] = true }} }}
"
        );
        if self.constant.is_some() {
            out += "    out.push(C);\n";
        }
        out += "    let mut next = 0;
    while next < 400 {
        for s in std::mem::take(&mut out) {
            if !std::mem::replace(&mut seen[key(&s)], true) { known.push(s); }
        }
        let Some(s) = known.get(next).cloned() else { break };
        next += 1;
";
        if self.open {
            out += "        for x in X { out.push(S { n: x, ..s.clone() }); }\n";
        }
        for (j, (kind, _)) in self.methods.iter().enumerate() {
            let [_, _, call, then] = KINDS[*kind];
            let others = if call.is_empty() { "[&s]" } else { "known.iter().take(24)" };
            let later = if then.contains('w') { "[0, 3, 4, 200]" } else { "[0]" };
            let at = j + 1;
            let _ = write!(
                out,
                "        for t in {others} {{ for x in X {{ for w in {later} {{
            let (mut s, mut t) = (s.clone(), t.clone());
            let _ = (&mut t, w);
            let done = caught(|| {{ let r = s.f{j}(x{call}); {then} }});
            bad[{at}] |= done.is_none();
            out.push(s);
            out.push(t);
        }} }} }}\n"
            );
        }
        for j in 0..self.looks.len() {
            let at = 1 + self.methods.len() + j;
            let _ = writeln!(out, "        bad[{at}] |= caught(|| s.g{j}()).is_none();");
        }
        out + "    }
    bad.iter().map(|b| if *b { '1' } else { '0' }).collect()
}\n"
    }
}

fn number(dice: &mut Dice) -> String {
    let of = [
        "self.n",
        "self.m",
        "(x & 3)",
        "0u8",
        "1u8",
        "4u8",
        if dice.roll(3) == 0 { "x" } else { "2u8" },
    ];
    let (p, q) = (dice.pick(&of), dice.pick(&of));
    match dice.roll(9) {
        0 => format!("{p}.min({q})"),
        1 => format!("{p}.max({q})"),
        2 => format!("{p}.saturating_sub({q})"),
        3 => format!("({p} & 3)"),
        4 if dice.roll(3) == 0 => format!("{p}.wrapping_add({q})"),
        _ => p.to_string(),
    }
}

fn test(dice: &mut Dice) -> String {
    let less = dice.pick(&["<", "<", "<=", "==", "!=", ">"]);
    match dice.roll(5) {
        0 => dice.pick(&["self.k", "!self.k", "self.n == 0", "self.n == 4"]).to_string(),
        1 => format!("self.n {less} 4"),
        2 => format!("self.n {less} self.m"),
        _ => format!("{} {less} {}", number(dice), number(dice)),
    }
}

fn made(dice: &mut Dice) -> String {
    format!("S {{ n: {}, m: {}, k: {}, xs: [x; 4] }}", number(dice), number(dice), test(dice))
}

fn statement(dice: &mut Dice, out: &mut String, deep: usize, two: bool) {
    let pad = "    ".repeat(deep);
    let of = dice.pick(&["n", "n", "m"]);
    let text = match dice.roll(if two { 17 } else { 14 }) {
        0 => match dice.pick(&["", "4", "4", "4", "self.m"]) {
            "" => format!("self.{of} += 1;"),
            most => format!("if self.{of} < {most} {{ self.{of} += 1; }}"),
        },
        1 => match dice.pick(&["", "0", "0", "self.n"]) {
            "" => format!("self.{of} -= 1;"),
            least => format!("if self.{of} > {least} {{ self.{of} -= 1; }}"),
        },
        2 => format!("self.xs[self.{of} as usize] = x;"),
        3 => "std::mem::swap(&mut self.n, &mut self.m);".to_string(),
        4 => format!("self.k = {};", test(dice)),
        5 => "self.h(x);".to_string(),
        6 => format!("while self.{of} > x {{ self.{of} -= 1; }}"),
        7..=11 if deep < 4 => {
            let _ = writeln!(out, "{pad}if {} {{", test(dice));
            for _ in 0..1 + dice.roll(2) {
                statement(dice, out, deep + 1, two);
            }
            if dice.roll(3) == 0 {
                let _ = writeln!(out, "{pad}}} else {{");
                statement(dice, out, deep + 1, two);
            }
            "}".to_string()
        }
        14 => format!("std::mem::swap(&mut self.{of}, &mut o.{of});"),
        15 => format!("o.{of} = {};", number(dice)),
        16 => "std::mem::swap(self, o);".to_string(),
        _ => format!("self.{of} = {};", number(dice)),
    };
    let _ = writeln!(out, "{pad}{text}");
}

#[test]
fn what_is_found_of_random_structs_is_so() {
    let Some(rustc) = rustc() else {
        eprintln!("skipped: no compiler");
        return;
    };
    let (seed, cases, mut dice) = sweep(60);
    let programs: Vec<Program> = (0..cases).map(|_| Program::new(&mut dice)).collect();
    let dir = std::env::temp_dir().join(format!("verif-secrets-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let run = programs.iter().enumerate().map(|(i, p)| p.text(i) + &p.runs() + "}\n");
    let run: Vec<String> = run.collect();
    let rows =
        compile_and_run(&rustc, &dir, "", &run, |i| format!("print!(\"{{}}\", m{i}::all());\n"));
    assert!(rows.len() * 4 > programs.len() * 3, "{} of {} compile", rows.len(), programs.len());

    let text: String = rows.keys().map(|&i| programs[i].text(i) + "}\n").collect();
    if let Ok(to) = std::env::var("VERIF_RANDOM_KEEP") {
        std::fs::write(to, &text).unwrap();
    }
    let src = dir.join("check.rs");
    std::fs::write(&src, text).unwrap();
    let opts = MirOptions {
        all_functions: true,
        // The search may take as long as this, or as all else does.
        time_budget: Some(std::time::Duration::from_secs(100)),
        jobs: 4,
        ..probe_opts()
    };
    let report = verify_file(&src, &[], &opts).unwrap();
    let (mut wrong, mut by_what_was_found, mut decided, mut all) = (Vec::new(), 0, 0, 0);
    for (&i, row) in &rows {
        for (name, bad) in programs[i].names().iter().zip(row.chars()) {
            let name = format!("<m{i}::S>::{name}");
            let found = report.outcomes.iter().find(|(n, _)| *n == name);
            let (_, o) = found.unwrap_or_else(|| panic!("no `{name}`:\n{report}"));
            all += 1;
            decided +=
                usize::from(matches!(o, FnOutcome::Verified { .. } | FnOutcome::Failed { .. }));
            let FnOutcome::Verified { given, .. } = o else { continue };
            by_what_was_found += usize::from(!given.is_empty());
            if bad == '1' {
                let found = report.found.iter().find(|f| f.of == format!("m{i}::S"));
                wrong.push(format!("{name}: {o}\n{found:?}\n{}", programs[i].text(i)));
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    assert!(wrong.is_empty(), "seed {seed}: {} are wrong\n{}", wrong.len(), wrong.join("\n"));
    println!("{all} functions, {decided} decided, {by_what_was_found} by what was found");
    assert!(decided * 10 > all * 8, "{decided} of {all}");
    assert!(cases < 50 || by_what_was_found * 50 > all, "{by_what_was_found} of {all}");
}
