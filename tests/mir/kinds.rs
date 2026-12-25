//! Random generic functions over a trait that nobody outside can name, against running each
//! with every type that has the trait.
//!
//! The types have few values, so it is known of each function whether its contract holds for
//! all of them: it has to be verified if so, and refuted if one of the types is enough to break
//! it. Some types have a method of their own that is called as one of the trait is, some have an
//! `impl` that is made by a macro, some have a number of their own as a parameter, and some
//! programs have a trait that anybody can add a type to, of which nothing may be claimed.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{Dice, agrees, compile_and_run, rustc, sweep};
use std::fmt::Write;

/// A type that can have the trait: how it is declared, what it is called in an `impl`, how to
/// make a number of one, and an iterator over all that are different.
struct Kind {
    /// What it is called in a report.
    name: &'static str,
    decl: &'static str,
    block: &'static str,
    number: &'static str,
    each: &'static [(&'static str, &'static str)],
}

const KINDS: [Kind; 6] = [
    Kind {
        name: "u8",
        decl: "",
        block: "Tr for u8",
        number: "(*self & 7)",
        each: &[("u8", "0..8u8")],
    },
    Kind {
        name: "bool",
        decl: "",
        block: "Tr for bool",
        number: "(*self as u8)",
        each: &[("bool", "[false, true]")],
    },
    // What it has itself is called like what the trait has.
    Kind {
        name: "S",
        decl: "#[derive(Clone, Copy)] pub struct S(u8);
impl S { pub fn a(&self) -> u8 { 9 } pub fn p(&self, _: u8) -> u8 { 9 } pub const C: u8 = 9; }
",
        block: "Tr for S",
        number: "(self.0 & 7)",
        each: &[("S", "(0..8).map(S)")],
    },
    Kind {
        name: "Of<N>",
        decl: "#[derive(Clone, Copy)] pub struct Of<const N: usize>;\n",
        block: "<const N: usize> Tr for Of<N>",
        number: "((N % 4) as u8)",
        each: &[("Of<0>", "[Of]"), ("Of<1>", "[Of]"), ("Of<2>", "[Of]"), ("Of<3>", "[Of]")],
    },
    Kind {
        name: "E",
        decl: "#[derive(Clone, Copy)] pub enum E { X, Y(bool) }\n",
        block: "Tr for E",
        number: "(match self { E::X => 5, E::Y(k) => *k as u8 })",
        each: &[("E", "[E::X, E::Y(false), E::Y(true)]")],
    },
    Kind {
        name: "In<T>",
        decl: "#[derive(Clone, Copy)] pub struct In<T>(T, u8);\n",
        block: "<T: Up> Tr for In<T>",
        number: "((self.0.up() ^ self.1) & 7)",
        each: &[("In<bool>", "(0..16).map(|n| In(n > 7, n & 7))")],
    },
];

/// How a function takes what it works on.
struct Takes {
    /// Before the name of the function, and behind the block that it is in.
    around: [&'static str; 2],
    head: &'static str,
    first: &'static str,
    call: &'static str,
    /// What is `t`, `u` and `T` in a contract of it.
    called: [&'static str; 2],
    /// Whether it takes the trait's own word for `Copy`.
    copies: bool,
}

const TAKES: [Takes; 5] = [
    Takes {
        around: ["", ""],
        head: "f<T: Tr, U: Tr>(t: &T, u: &U, x: u8)",
        first: "",
        call: "f(t, u, x)",
        called: ["t", "u"],
        copies: false,
    },
    Takes {
        around: ["", ""],
        head: "f<T, U>(t: T, u: U, x: u8)",
        first: "",
        call: "f(*t, *u, x)",
        called: ["t", "u"],
        copies: true,
    },
    Takes {
        around: ["impl<T: Tr, U: Tr> Both<T, U> { ", " }"],
        head: "f(&self, x: u8)",
        first: "let (t, u) = (&self.0, &self.1);",
        call: "Both(*t, *u).f(x)",
        called: ["self.0", "self.1"],
        copies: false,
    },
    Takes {
        around: ["", ""],
        head: "f<T: Tr, U: Tr>(t: &[T; 2], u: Option<U>, x: u8)",
        first: "let (t, u) = (&t[1], match &u { Some(u) => u, None => return 0 });",
        call: "f(&[*t, *t], Some(*u), x)",
        called: ["t[1]", "u.unwrap()"],
        copies: false,
    },
    Takes {
        around: ["", ""],
        head: "f<T: Tr>(t: &T, u: &T, x: u8)",
        first: "",
        call: "f(t, u, x)",
        called: ["t", "u"],
        copies: false,
    },
];

struct Program {
    /// Which types have the trait, with the bodies of `a` and `b`, the constant, and what they
    /// have in the place of `p`.
    kinds: Vec<(usize, [String; 4])>,
    provided: String,
    takes: usize,
    body: String,
    says: String,
    /// What `p` of the trait says.
    claims: String,
    /// Whether anybody can have the trait.
    open: bool,
    by_macro: bool,
}

impl Program {
    fn new(dice: &mut Dice) -> Program {
        let mut kinds = Vec::new();
        while kinds.is_empty() {
            for k in 0..KINDS.len() {
                if dice.roll(if k == 2 { 2 } else { 3 }) == 0 {
                    let of = ["n", "x", "2u8"];
                    let own = if dice.roll(2) == 0 { number(dice, &of) } else { String::new() };
                    let c = dice.roll(8).to_string();
                    kinds.push((k, [number(dice, &["n", "n", "3u8"]), number(dice, &of), c, own]));
                }
            }
        }
        let of = ["self.a()", "self.b(x)", "Self::C", "x", "1u8"];
        let provided = value(dice, &of);
        let claims = claim(dice, &["ret", "self.a()", "self.b(x)", "Self::C", "x", "5u8"]);
        let mut body = String::new();
        let mut of = vec!["t.a()", "u.a()", "t.b(x)", "u.b(7)", "T::C", "t.p(x)", "x", "2u8"];
        for name in ["v", "w"].iter().take(dice.roll(3)) {
            let _ = writeln!(body, "    let {name} = {};", value(dice, &of));
            of.push(name);
        }
        let _ = writeln!(body, "    {}", value(dice, &of));
        let of = ["ret", "ret", "t.a()", "u.a()", "t.b(x)", "u.p(x)", "T::C", "x", "3u8", "6u8"];
        Program {
            kinds,
            provided,
            takes: dice.roll(TAKES.len()),
            body,
            says: claim(dice, &of),
            claims,
            open: dice.roll(12) == 0,
            by_macro: dice.roll(4) == 0,
        }
    }

    /// The module, with contracts or, to run it, without.
    fn text(&self, i: usize, checked: bool) -> String {
        let doc = |c: &str| match checked {
            true => format!("/// requires: x < 8\n/// ensures: {c}\n"),
            false => String::new(),
        };
        let takes = &TAKES[self.takes];
        let public = if self.open { "pub " } else { "" };
        let copy = if takes.copies { ": Copy" } else { "" };
        let mut out = format!(
            "pub mod m{i} {{
trait Up {{ fn up(&self) -> u8; }}
impl Up for bool {{ fn up(&self) -> u8 {{ *self as u8 * 3 }} }}
pub struct Both<T, U>(T, U);
{public}trait Tr{copy} {{
    const C: u8;
    fn a(&self) -> u8;
    fn b(&self, x: u8) -> u8;
    {}    fn p(&self, x: u8) -> u8 {{ let x = x & 7; {} }}
}}
",
            doc(&self.claims),
            self.provided
        );
        for (k, _) in &self.kinds {
            out += KINDS[*k].decl;
        }
        for (k, [a, b, c, p]) in &self.kinds {
            let Kind { block, number, .. } = &KINDS[*k];
            let p = match p.as_str() {
                "" => String::new(),
                p => format!(
                    "\n    fn p(&self, x: u8) -> u8 {{ let (n, x) = ({number}, x & 7); let _ = n; {p} }}"
                ),
            };
            let block = format!(
                "impl{}{block} {{
    const C: u8 = {c};
    fn a(&self) -> u8 {{ let n = {number}; {a} }}
    fn b(&self, x: u8) -> u8 {{ let (n, x) = ({number}, x & 7); let _ = n; {b} }}{p}
}}",
                if block.starts_with('<') { "" } else { " " }
            );
            let _ = match self.by_macro {
                true => writeln!(out, "macro_rules! made {{ () => {{ {block} }} }}\nmade!();"),
                false => writeln!(out, "{block}"),
            };
        }
        let [before, after] = takes.around;
        let (says, head) = (self.in_a_contract(), takes.head);
        let bounds = if takes.copies { "where T: Tr, U: Tr " } else { "" };
        let _ = writeln!(
            out,
            "{before}{}pub fn {head} -> u8 {bounds}{{\n    let x = x & 7; {}\n{}}}{after}",
            doc(&says),
            takes.first,
            self.body
        );
        if !checked {
            out += &self.runs();
        }
        out + "}\n"
    }

    /// The contract of `f`, by the names that it has for what it works on.
    fn in_a_contract(&self) -> String {
        let [t, u] = TAKES[self.takes].called;
        // Not the end of `ret`.
        let says = self.says.replace("ret.", "\u{1}").replace("t.", "\u{2}");
        let says = says.replace("u.", &format!("{u}.")).replace('\u{2}', &format!("{t}."));
        let says = says.replace('\u{1}', "ret.");
        match TAKES[self.takes].head.contains("Option") {
            true => format!("u.is_none() || ({says})"),
            false => says,
        }
    }

    /// Whether the contract of `f` holds, that of the `p` that the trait provides, and that of
    /// the `p` of each type that has its own, by trying everything.
    fn runs(&self) -> String {
        let takes = &TAKES[self.takes];
        let (says, claims) = (&self.says, self.claims.replace("self", "t"));
        let same = takes.head.starts_with("f<T: Tr>");
        let second = if same { "" } else { ", U: Tr + Copy" };
        let mut out = format!(
            "fn one<T: Tr + Copy{second}>(t: &T, u: &{}, x: u8) -> bool {{ let ret = {}; {says} }}
fn two<T: Tr>(t: &T, x: u8) -> bool {{ let ret = t.p(x); {} }}
",
            if same { "T" } else { "U" },
            takes.call,
            claims.replace("Self", "T")
        );
        let all: Vec<_> = self.kinds.iter().flat_map(|(k, _)| KINDS[*k].each).collect();
        out += "pub fn holds() -> bool {\n    let mut ok = true;\n";
        for (tn, ts) in &all {
            for (un, us) in &all {
                if same && tn != un {
                    continue;
                }
                let generics = if same { tn.to_string() } else { format!("{tn}, {un}") };
                let _ = writeln!(
                    out,
                    "    for t in {ts} {{ for u in {us} {{ for x in 0..8 {{ ok &= one::<{generics}>(&t, &u, x); }} }} }}"
                );
            }
        }
        out += "    ok\n}\npub fn keeps() -> Vec<Option<bool>> {\n    let (mut ok, mut all) = (None, Vec::new());\n";
        // Those that have what the trait provides together, and then each of the others.
        let (own, provided): (Vec<_>, _) = self.kinds.iter().partition(|(_, of)| !of[3].is_empty());
        let mut some = |of: &[&(usize, [String; 4])]| {
            for (name, each) in of.iter().flat_map(|(k, _)| KINDS[*k].each) {
                let _ = writeln!(
                    out,
                    "    for t in {each} {{ for x in 0..8 {{ ok = Some(ok != Some(false) && two::<{name}>(&t, x)); }} }}"
                );
            }
            out += "    all.push(ok.take());\n";
        };
        some(&provided);
        own.iter().for_each(|k| some(&[*k]));
        out + "    all\n}\n"
    }
}

/// A number below 8.
fn number(dice: &mut Dice, of: &[&str]) -> String {
    let (p, q) = (dice.pick(of), dice.pick(of));
    match dice.roll(7) {
        0 => format!("{p}.min({q})"),
        1 => format!("{p}.max({q})"),
        2 => format!("({p} ^ {q})"),
        3 => format!("(({p} + {q}) & 7)"),
        4 => format!("{p}.saturating_sub({q})"),
        _ => p.to_string(),
    }
}

fn test(dice: &mut Dice, of: &[&str]) -> String {
    let how = dice.pick(&["==", "!=", "<=", "<=", "<"]);
    format!("{} {how} {}", number(dice, of), number(dice, of))
}

fn value(dice: &mut Dice, of: &[&str]) -> String {
    match dice.roll(3) {
        0 => number(dice, of),
        _ => {
            format!("if {} {{ {} }} else {{ {} }}", test(dice, of), number(dice, of), {
                number(dice, of)
            })
        }
    }
}

/// Something that is often true.
fn claim(dice: &mut Dice, of: &[&str]) -> String {
    match dice.roll(5) {
        0 => format!("ret <= {}", dice.roll(8)),
        1 => format!("{} || {}", test(dice, of), test(dice, of)),
        _ => format!("{} || {} || {}", test(dice, of), test(dice, of), test(dice, of)),
    }
}

#[test]
fn random_functions_hold_for_each_type_or_are_refuted() {
    let Some(rustc) = rustc() else {
        eprintln!("skipped: no compiler");
        return;
    };
    let (seed, cases, mut dice) = sweep(60);
    let programs: Vec<Program> = (0..cases).map(|_| Program::new(&mut dice)).collect();
    let dir = std::env::temp_dir().join(format!("verif-kinds-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let run: Vec<String> = programs.iter().enumerate().map(|(i, p)| p.text(i, false)).collect();
    let rows = compile_and_run(&rustc, &dir, "", &run, |i| {
        format!("print!(\"{{}} {{:?}}\", m{i}::holds(), m{i}::keeps());\n")
    });
    assert!(rows.len() * 4 > programs.len() * 3, "{} of {} compile", rows.len(), programs.len());

    let (mut text, mut wanted) = (String::new(), Vec::new());
    for (&i, row) in &rows {
        text += &programs[i].text(i, true);
        let (holds, keeps) = row.split_once(' ').expect("two answers");
        let of_both = !TAKES[programs[i].takes].around[0].is_empty();
        let name = if of_both { format!("<m{i}::Both<T, U>>::f") } else { format!("m{i}::f") };
        wanted.push((name, i, holds == "true"));
        let own = programs[i].kinds.iter().filter(|(_, of)| !of[3].is_empty());
        let own = own.map(|(k, _)| match KINDS[*k].decl {
            "" => format!("<{} as m{i}::Tr>::p", KINDS[*k].name),
            _ => format!("<m{i}::{} as Tr>::p", KINDS[*k].name),
        });
        let names = std::iter::once(format!("m{i}::Tr::p")).chain(own);
        let keeps = keeps.trim_matches(['[', ']']).split(", ");
        for (name, keeps) in names.zip(keeps).filter(|(_, k)| *k != "None") {
            wanted.push((name, i, keeps == "Some(true)"));
        }
    }
    agrees(&dir, &text, &wanted, |i| programs[i].text(i, true));
}
