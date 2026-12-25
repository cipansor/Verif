//! Random functions over a struct with an `invariant:`, against running each on every value
//! that has it.
//!
//! The fields are small enough for that, so it is known of each function whether it keeps the
//! invariant: of the structs that it was given, of what it returns, and after anything at all
//! was written through a `&mut` that it gives out. It has to be verified if so, and refuted if
//! not. Another function of each program says something of a struct that follows from the
//! invariant or does not.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{Dice, agrees, compile_and_run, rustc, sweep};
use std::fmt::Write;

/// What an invariant says besides `self.a < 8 && self.b < 8`.
const SAYS: [&str; 7] = [
    "self.a <= self.b",
    "self.a != self.b",
    "!self.k || self.a == 0",
    "self.a & self.b == 0",
    "self.a + self.b <= 9",
    "self.k == (self.a > self.b)",
    "self.ok()",
];

/// What every program starts with. `S` has the invariant, and `Two` only has some in it.
const TYPES: &str = "pub struct S { a: u8, b: u8, k: bool }
impl S { fn ok(&self) -> bool { self.a % 3 != self.b % 3 || self.k } }
pub struct Two { pub x: S, y: Option<S> }
fn set(p: &mut u8, x: u8) { *p = x; }
fn up(p: &mut u8) -> &mut u8 { *p = (*p + 1) & 7; p }
fn drain(s: &mut S) { while s.a > 0 { s.a -= 1; } }
";

/// This has every one of the invariants.
const MENDED: &str = "*self = S { a: 0, b: 1, k: false };";

/// How a function is given the two of `S` that it works on, and how to look at them afterwards.
struct Takes {
    args: &'static str,
    needs: &'static str,
    first: &'static str,
    made: &'static str,
    call: &'static str,
    left: [&'static str; 2],
}

const TAKES: [Takes; 5] = [
    Takes {
        args: "s: &'r mut S, t: &'r mut S",
        needs: "",
        first: "",
        made: "let (mut s, mut t) = (s, t);",
        call: "&mut s, &mut t",
        left: ["&s", "&t"],
    },
    Takes {
        args: "w: &'r mut Two",
        needs: "w.y.is_some()",
        first: "let s = &mut w.x; let Some(t) = &mut w.y else { panic!() };",
        made: "let mut two = Two { x: s, y: Some(t) };",
        call: "&mut two",
        left: ["&two.x", "two.y.as_ref().unwrap()"],
    },
    Takes {
        args: "w: &'r mut [S; 2]",
        needs: "",
        first: "let [s, t] = w;",
        made: "let mut two = [s, t];",
        call: "&mut two",
        left: ["&two[0]", "&two[1]"],
    },
    Takes {
        args: "w: &'r mut Vec<S>",
        needs: "w.len() >= 2",
        first: "let (s, t) = w.split_at_mut(1); let (s, t) = (&mut s[0], &mut t[0]);",
        made: "let mut two = vec![s, t];",
        call: "&mut two",
        left: ["&two[0]", "&two[1]"],
    },
    Takes {
        args: "w: (&'r mut S, Box<&'r mut S>)",
        needs: "",
        first: "let (s, t) = w; let t = &mut **t;",
        made: "let (mut s, mut t) = (s, t);",
        call: "(&mut s, Box::new(&mut t))",
        left: ["&s", "&t"],
    },
];

/// What a function gives out, and what the one who runs it does with that.
const GIVES: [(&str, &str); 7] = [
    ("()", ""),
    ("Option<S>", "if let Some(r) = &r { ok &= holds(r); }"),
    ("Option<&mut u8>", "if let Some(r) = r { *r = w; }"),
    ("(&mut u8, &mut bool)", "*r.0 = w; *r.1 = w % 2 == 0;"),
    ("&mut u8", "*r = w;"),
    ("&u8", "let _ = r;"),
    ("&mut S", "ok &= holds(r);"),
];

struct Program {
    says: &'static str,
    /// What it takes two of `S` in, by the place in [`TAKES`].
    takes: usize,
    gives: usize,
    body: String,
    /// What is said of a value that has the invariant.
    use_: String,
}

impl Program {
    fn new(dice: &mut Dice) -> Program {
        let (takes, gives) = (dice.roll(TAKES.len()), dice.roll(GIVES.len()));
        let mut body = String::new();
        for _ in 0..1 + dice.roll(3) {
            statement(dice, &mut body, 2);
        }
        if dice.roll(2) == 0 {
            body += "        s.mend();\n        t.mend();\n";
        }
        let of = |dice: &mut Dice| {
            format!("{}.{}", dice.pick(&["s", "s", "t"]), dice.pick(&["a", "a", "b"]))
        };
        let last = match gives {
            0 => String::new(),
            1 => format!("if {} {{ None }} else {{ Some({}) }}", test(dice), value(dice)),
            2 => format!("if {} {{ None }} else {{ Some(&mut {}) }}", test(dice), of(dice)),
            3 => format!("(&mut {}, &mut {}.k)", of(dice), dice.pick(&["s", "t"])),
            4 => match dice.roll(3) {
                0 => format!("up(&mut {})", of(dice)),
                1 => format!(
                    "if {} {{ &mut {} }} else {{ &mut {} }}",
                    test(dice),
                    of(dice),
                    of(dice)
                ),
                _ => format!("&mut {}", of(dice)),
            },
            5 => format!("&{}", of(dice)),
            _ => dice.pick(&["s", "t"]).to_string(),
        };
        body += &format!("        {last}\n");
        let says = SAYS[dice.roll(SAYS.len())];
        // Twice, so that one of them is often true.
        let use_ = format!("{} || {}", test(dice), test(dice)).replace("t.", "s.");
        Program { says, takes, gives, body, use_ }
    }

    /// The module, with contracts or, to run it, without.
    fn text(&self, i: usize, checked: bool) -> String {
        let doc = |c: &str| if checked { format!("/// {c}\n") } else { String::new() };
        let says = doc(&format!("invariant: self.a < 8 && self.b < 8 && ({})", self.says));
        let gives = GIVES[self.gives].0.replace('&', "&'r ");
        let mut out = format!("pub mod m{i} {{\n{says}{TYPES}");
        let _ = writeln!(
            out,
            "impl S {{ fn mend(&mut self) {{ if !(self.a < 8 && self.b < 8 && ({})) {{ {MENDED} }} }} }}",
            self.says
        );
        let Takes { args, needs, first, .. } = &TAKES[self.takes];
        let some =
            if needs.is_empty() { String::new() } else { doc(&format!("requires: {needs}")) };
        let _ = write!(
            out,
            "{some}pub fn f<'r>({args}, x: u8, k: bool) -> {gives} {{\n        let x = x & 7;\n        {first}{}}}\n",
            self.body
        );
        let _ = write!(
            out,
            "{}pub fn g(s: Option<&S>, x: u8, k: bool) -> bool {{\n        let x = x & 7;\n        let Some(s) = s else {{ return true }};\n        {}\n}}\n",
            doc("ensures: ret"),
            self.use_
        );
        if !checked {
            out += &self.runs();
        }
        out + "}\n"
    }

    /// Whether `f` keeps the invariant and whether `g` is always true, by trying everything.
    fn runs(&self) -> String {
        let says = self.says.replace("self", "s");
        let then = GIVES[self.gives].1;
        let Takes { made, call, left, .. } = &TAKES[self.takes];
        format!(
            "fn holds(s: &S) -> bool {{ s.a < 8 && s.b < 8 && ({says}) }}
fn all() -> impl Iterator<Item = S> {{
    (0..128u8).map(|n| S {{ a: n & 7, b: n >> 3 & 7, k: n >> 6 == 1 }}).filter(holds)
}}
fn one(s: S, t: S, x: u8, k: bool, w: u8) -> bool {{
    let mut ok = true;
    {made}
    {{ let r = f({call}, x, k); if w < 10 {{ {then} }} else {{ let _ = &r; }} }}
    ok && holds({}) && holds({})
}}
pub fn keeps() -> bool {{
    // 8 stands for whatever is too large, and 10 for writing nothing.
    let later: &[u8] = if {later} {{ &[10, 0, 1, 2, 3, 4, 5, 6, 7, 8] }} else {{ &[0] }};
    all().all(|s| all().all(|t| (0..8).all(|x| [false, true].iter().all(|k| later.iter().all(|w| {{
        let (s, t) = (S {{ ..s }}, S {{ ..t }});
        one(s, t, x, *k, *w)
    }})))))
}}
pub fn follows() -> bool {{
    all().all(|s| (0..8).all(|x| g(Some(&s), x, false) && g(Some(&s), x, true)))
}}
",
            left[0],
            left[1],
            later = (2..=4).contains(&self.gives),
        )
    }
}

/// A number below 8, most of the time.
fn number(dice: &mut Dice) -> String {
    let of = ["s.a", "s.b", "t.a", "t.b", "x", "0u8", "1u8", "3u8", "7u8"];
    let (p, q) = (dice.pick(&of), dice.pick(&of));
    match dice.roll(7) {
        0 => format!("{p}.min({q})"),
        1 => format!("{p}.max({q})"),
        2 => format!("({p} ^ {q})"),
        3 => format!("(({p} + {q}) & 7)"),
        4 => format!("{p}.saturating_sub({q})"),
        _ => p.to_string(),
    }
}

fn test(dice: &mut Dice) -> String {
    match dice.roll(6) {
        0 => dice.pick(&["k", "!k", "s.k", "!t.k", "s.k == k"]).to_string(),
        1 => format!("{} == {}", number(dice), number(dice)),
        2 => format!("{} != {}", number(dice), number(dice)),
        3 => format!("{} <= {}", number(dice), number(dice)),
        _ => format!("{} < {}", number(dice), number(dice)),
    }
}

fn value(dice: &mut Dice) -> String {
    format!("S {{ a: {}, b: {}, k: {} }}", number(dice), number(dice), test(dice))
}

fn statement(dice: &mut Dice, out: &mut String, deep: usize) {
    let pad = "    ".repeat(deep);
    let whose = dice.pick(&["s", "s", "t"]);
    let of = dice.pick(&["a", "b"]);
    let text = match dice.roll(14) {
        0 => format!("std::mem::swap(&mut s.{of}, &mut t.{of});"),
        1 => format!("std::mem::swap(&mut {whose}.a, &mut {whose}.b);"),
        2 => "std::mem::swap(s, t);".to_string(),
        3 => format!("*{whose} = {};", value(dice)),
        4 => format!("let n = {}; set(&mut {whose}.{of}, n);", number(dice)),
        5 => format!("*up(&mut {whose}.{of}) ^= 1;"),
        6 => format!("{whose}.k = {};", test(dice)),
        7 => format!("let new = {}; *t = std::mem::replace(s, new);", value(dice)),
        8 => format!("drain({whose});"),
        9 => format!("while {whose}.a < {whose}.b {{ {whose}.a += 1; }}"),
        10..=11 if deep < 4 => {
            let _ = writeln!(out, "{pad}if {} {{", test(dice));
            for _ in 0..1 + dice.roll(2) {
                statement(dice, out, deep + 1);
            }
            if dice.roll(2) == 0 {
                let _ = writeln!(out, "{pad}}} else {{");
                statement(dice, out, deep + 1);
            }
            "}".to_string()
        }
        _ => format!("{whose}.{of} = {};", number(dice)),
    };
    let _ = writeln!(out, "{pad}{text}");
}

#[test]
fn random_functions_keep_an_invariant_or_are_refuted() {
    let Some(rustc) = rustc() else {
        eprintln!("skipped: no compiler");
        return;
    };
    let (seed, cases, mut dice) = sweep(60);
    let programs: Vec<Program> = (0..cases).map(|_| Program::new(&mut dice)).collect();
    let dir = std::env::temp_dir().join(format!("verif-keepers-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let run: Vec<String> = programs.iter().enumerate().map(|(i, p)| p.text(i, false)).collect();
    let rows = compile_and_run(&rustc, &dir, "", &run, |i| {
        format!("print!(\"{{}} {{}}\", m{i}::keeps(), m{i}::follows());\n")
    });
    assert!(rows.len() * 4 > programs.len() * 3, "{} of {} compile", rows.len(), programs.len());

    let (mut text, mut wanted) = (String::new(), Vec::new());
    for (&i, row) in &rows {
        text += &programs[i].text(i, true);
        let (keeps, follows) = row.split_once(' ').expect("two answers");
        wanted.push((format!("m{i}::f"), i, keeps == "true"));
        wanted.push((format!("m{i}::g"), i, follows == "true"));
    }
    agrees(&dir, &text, &wanted, |i| programs[i].text(i, true));
}
