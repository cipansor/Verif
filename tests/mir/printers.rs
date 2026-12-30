//! What it takes to print something, against what comes out of it.
//!
//! Each program has two types, one in the other, with a `Display` and a `Debug` that write their
//! texts and numbers in some of the many ways that there are, or that `#[derive]` wrote. It makes
//! a text of one, or gives it to a `Formatter` of the caller. The texts are made of a letter that
//! no program has, so it is seen how much of them was written, and each loop counts its rounds. A
//! bound that is less than that must never be verified, and one that is far more must not be
//! refuted.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{Dice, SPEC, agrees, compile_and_run, rustc, sweep};

const HEAD: &str = "
use std::fmt::{self, Debug, Display, Write};
";

const RUN: &str = "
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
static TICKS: AtomicUsize = AtomicUsize::new(0);
fn tick() { TICKS.fetch_add(1, Relaxed); }
struct Via<F>(F);
impl<F: Fn(&mut fmt::Formatter<'_>) -> fmt::Result> Display for Via<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { (self.0)(f) }
}
fn took(text: String) -> usize { TICKS.load(Relaxed) + text.matches('q').count() }
";

const CHECKED: &str = "
fn tick() {}
";

/// Something of the struct that is a `&str`.
fn text(dice: &mut Dice, outer: bool) -> &'static str {
    let own = ["&self.s", "&self.s", "self.s.as_str()", "self.s.get(1..).unwrap_or(\"\")"];
    let all = [
        "&self.s",
        "&self.a.s",
        "self.o.as_deref().unwrap_or(\"none\")",
        "&self.a.to_string()",
        "&format!(\"{:?}\", self.a)",
        "&(self.s.clone() + &self.a.s)",
    ];
    if outer && dice.roll(2) == 0 { dice.pick(&all) } else { dice.pick(&own) }
}

/// One thing that a `fmt` does.
fn deed(dice: &mut Dice, outer: bool, depth: u32) -> String {
    let t = text(dice, outer);
    let n = if depth > 1 { 13 } else { 20 };
    let one = match dice.roll(n) {
        0 | 1 => "f.write_str(T)?;",
        2 => "f.pad(T)?;",
        3 => "f.pad_integral(true, \"\", T)?;",
        4 => "write!(f, \"{}\", T)?;",
        5 => "write!(f, \"<{}> {}\", T, self.v.len())?;",
        6 => dice.pick(&["write!(f, \"{:?}\", T)?;", "write!(f, \"{:>9}\", T)?;"]),
        7 => dice.pick(&["Display::fmt(T, f)?;", "Debug::fmt(T, f)?;"]),
        8 => dice.pick(&["write!(f, \"{0} {0}\", T)?;", "f.write_fmt(format_args!(\"{}\", T))?;"]),
        9 => dice.pick(&[
            "f.debug_struct(\"N\").field(\"m\", &T).finish()?;",
            "f.debug_struct(\"N\").field(\"m\", &1u8).field(\"n\", &T).finish_non_exhaustive()?;",
            "f.debug_tuple(\"N\").field(&T).field(&self.v).finish()?;",
            "f.debug_list().entry(&T).finish()?;",
            "f.debug_map().entry(&1u8, &T).finish()?;",
        ]),
        10 => "write!(f, \"{:?}\", self.v)?;",
        11 | 12 if outer => dice.pick(&[
            "write!(f, \"{}\", self.a)?;",
            "write!(f, \"{:?}\", self.a)?;",
            "write!(f, \"{} {:?}\", self.v.len(), &self.a)?;",
            "Display::fmt(&self.a, f)?;",
            "Debug::fmt(&self.a, f)?;",
            "write!(f, \"{:?}\", self.o)?;",
            "f.debug_struct(\"N\").field(\"a\", &self.a).field(\"o\", &self.o).finish()?;",
            "f.debug_tuple(\"N\").field(&self.a).finish()?;",
        ]),
        11 | 12 => "f.write_char('c')?;",
        13 => "for x in &self.v { tick(); write!(f, \"{x}\")?; }",
        14 => "for c in (T).chars() { tick(); f.write_char(c)?; }",
        15 => return format!("for _ in 0..3 {{ tick(); {} }}", deed(dice, outer, depth + 1)),
        16 => {
            let (one, other) = (deed(dice, outer, depth + 1), deed(dice, outer, depth + 1));
            let when = dice.pick(&["self.v.len() > 2", "f.alternate()", "self.s.is_empty()"]);
            return format!("if {when} {{ {one} }} else {{ {other} }}");
        }
        17 => {
            return format!("for x in &self.v {{ if *x > 3 {{ {} }} }}", deed(dice, outer, 2));
        }
        18 if outer => "if let Some(t) = &self.o { f.write_str(t)?; }",
        _ => "f.write_char('c')?;",
    };
    one.replace('T', t).replace("&&", "&")
}

/// The `impl` of a trait for one of the types.
fn printed(dice: &mut Dice, tr: &str, of: &str, outer: bool) -> String {
    let all: Vec<String> = (0..1 + dice.roll(2)).map(|_| deed(dice, outer, 0)).collect();
    format!(
        "impl {tr} for {of} {{\n    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {{\n        \
         {}\n        Ok(())\n    }}\n}}\n",
        all.join("\n        ")
    )
}

/// The two types of a program.
fn types(dice: &mut Dice, i: usize) -> String {
    let mut all = String::new();
    for (name, held, outer) in [("A", String::new(), false), ("X", format!(", a: A{i}"), true)] {
        let name = format!("{name}{i}");
        let is_derived = dice.roll(3) == 0;
        let o = if outer { ", o: Option<String>" } else { "" };
        all += if is_derived { "#[derive(Debug)]\n" } else { "" };
        all += &format!("pub struct {name} {{ s: String, v: Vec<u8>{held}{o} }}\n");
        all += &printed(dice, "Display", &name, outer);
        if !is_derived {
            all += &printed(dice, "Debug", &name, outer);
        }
    }
    all
}

/// What is done with `x`, and whether it goes to a `Formatter` that the function is given.
fn body(dice: &mut Dice) -> (&'static str, bool) {
    let to_a_text = [
        "x.to_string()",
        "format!(\"{x}\")",
        "format!(\"{x:?}\")",
        "format!(\"{} and {x:?}\", x)",
        "format!(\"{}{}\", x.s, x)",
        "format!(\"{:?}\", x.a) + &x.a.to_string()",
        "format!(\"{:?}\", x.o)",
        "format!(\"{:>7}\", x)",
        "{ let mut t = String::new(); let _ = write!(t, \"{x}\"); t }",
        "{ let mut t = String::from(\"a\"); t += &x.to_string(); t }",
        "{ let b = Box::new(&x.a); b.to_string() }",
        "{ let d: &dyn Debug = x; format!(\"{d:?}\") }",
        "x.o.as_ref().map_or_else(|| x.to_string(), |o| format!(\"{o} {}\", x.a))",
    ];
    let to_the_caller = ["Display::fmt(x, f)", "Debug::fmt(x, f)", "write!(f, \"{x} {x:?}\")"];
    match dice.roll(4) {
        0 => (dice.pick(&to_the_caller), true),
        _ => (dice.pick(&to_a_text), false),
    }
}

/// How long the texts of a value are, what is in its `Vec`s, and whether it has an `o`.
struct Input {
    s: usize,
    v: &'static [u8],
    a_s: usize,
    a_v: &'static [u8],
    o: Option<usize>,
}

const INPUTS: [Input; 6] = [
    Input { s: 0, v: &[], a_s: 0, a_v: &[], o: None },
    Input { s: 3, v: &[7, 1], a_s: 2, a_v: &[9], o: Some(1) },
    Input { s: 70, v: &[1], a_s: 1, a_v: &[], o: None },
    Input { s: 2, v: &[200, 4, 5], a_s: 90, a_v: &[8, 8], o: None },
    Input { s: 40, v: &[], a_s: 50, a_v: &[1, 2, 3], o: Some(60) },
    Input { s: 1, v: &[9, 9, 9, 9], a_s: 0, a_v: &[], o: Some(80) },
];

impl Input {
    fn made(&self, i: usize) -> String {
        let q = |n: usize| format!("\"q\".repeat({n})");
        format!(
            "X{i} {{ s: {}, v: vec!{:?}, a: A{i} {{ s: {}, v: vec!{:?} }}, o: {} }}",
            q(self.s),
            self.v,
            q(self.a_s),
            self.a_v,
            self.o.map_or("None".into(), |n| format!("Some({})", q(n)))
        )
    }

    /// This one, as far as it matters.
    fn is(&self) -> String {
        let mut all =
            vec![format!("x.s.len() == {}", self.s), format!("x.a.s.len() == {}", self.a_s)];
        for (name, v) in [("x.v", self.v), ("x.a.v", self.a_v)] {
            all.push(format!("{name}.len() == {}", v.len()));
            all.extend(v.iter().enumerate().map(|(i, b)| format!("{name}[{i}] == {b}")));
        }
        all.push(match self.o {
            Some(n) => format!("x.o.is_some_and(|o| o.len() == {n})"),
            None => "x.o.is_none()".into(),
        });
        all.join(" && ")
    }

    fn size(&self) -> usize {
        self.s + self.v.len() + self.a_s + self.a_v.len() + self.o.unwrap_or(0)
    }
}

#[test]
fn what_is_printed_is_counted() {
    let Some(rustc) = rustc() else {
        eprintln!("skipped: no compiler");
        return;
    };
    let (seed, cases, mut dice) = sweep(40);
    let programs: Vec<(String, (&str, bool))> =
        (0..cases as usize).map(|i| (types(&mut dice, i), body(&mut dice))).collect();
    let function = |name: &str, i: usize| match programs[i].1 {
        (body, false) => format!("pub fn {name}(x: &X{i}) -> String {{ {body} }}\n"),
        (body, true) => format!(
            "pub fn {name}(x: &X{i}, f: &mut fmt::Formatter<'_>) -> fmt::Result {{ {body} }}\n"
        ),
    };

    let dir = std::env::temp_dir().join(format!("verif-printers-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let sources: Vec<String> = (0..programs.len())
        .map(|i| format!("{}{}", programs[i].0, function(&format!("f{i}"), i)))
        .collect();
    let rows = compile_and_run(&rustc, &dir, &format!("{HEAD}{RUN}"), &sources, |i| {
        let each = INPUTS.iter().map(|input| {
            let all = match programs[i].1.1 {
                // How often its writer is called is not seen in what it wrote.
                true => format!("drop(Via(|f: &mut fmt::Formatter<'_>| f{i}(&x, f)).to_string()); took(String::new())"),
                false => format!("took(f{i}(&x))"),
            };
            format!(
                "let x = {}; TICKS.store(0, Relaxed); print!(\"{{}} \", {{ {all} }});\n",
                input.made(i)
            )
        });
        each.collect()
    });
    let bad: Vec<&String> =
        (0..programs.len()).filter(|i| !rows.contains_key(i)).map(|i| &sources[i]).collect();
    assert!(bad.is_empty(), "these do not compile: {bad:#?}");

    let mut text = format!("{HEAD}{SPEC}{CHECKED}");
    let mut wanted: Vec<(String, usize, bool)> = Vec::new();
    for (&i, row) in &rows {
        text += &programs[i].0;
        let took: Vec<usize> = row.split_whitespace().map(|n| n.parse().unwrap()).collect();
        let mut add = |name: String, may: bool, clauses: &[String]| {
            clauses.iter().for_each(|c| text += &format!("/// {c}\n"));
            text += &function(&name, i);
            wanted.push((name, i, may));
        };
        let at = (i + seed as usize) % INPUTS.len();
        let this = format!("requires: {}", INPUTS[at].is());
        let most = 20 * (took[at] + INPUTS[at].size()) + 200;
        add(format!("good{i}"), true, &[this, format!("steps: {most}")]);
        let (at, most) = took.iter().enumerate().max_by_key(|(_, n)| **n).expect("a run");
        if *most > 0 {
            let this = format!("requires: {}", INPUTS[at].is());
            add(format!("bad{i}"), false, &[this, format!("steps: {}", most - 1)]);
        }
        type Bound = (&'static str, fn(&Input) -> usize);
        let bounds: [Bound; 3] = [
            ("9", |_| 9),
            ("x.s.len() + x.v.len() + 9", |x| x.s + x.v.len() + 9),
            ("x.a.s.len() + 9", |x| x.a_s + 9),
        ];
        for (k, (bound, of)) in bounds.iter().enumerate() {
            if INPUTS.iter().zip(&took).any(|(x, n)| *n > of(x)) {
                add(format!("over{i}_{k}"), false, &[format!("steps: {bound}")]);
            }
        }
    }
    agrees(&dir, &text, &wanted, |i| {
        format!("{}{}\ntook: {}", programs[i].0, programs[i].1.0, rows[&i])
    });
}
