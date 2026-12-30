//! Random programs with several `Rc`s of one thing, or several `Arc`s, against the machine that
//! runs them.
//!
//! How many there are decides what a program does: whether what is in one can be changed, taken
//! out or found again, and when it is dropped. Two that a program is given can be of one thing,
//! somebody else can have more of them, and in between there is code that nobody here has, which
//! can keep one, or change what is in it. So each is run in all these ways.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{Dice, agrees, compile_and_run, rustc, sweep};

const HEAD: &str = "#![allow(unused)]
use std::cell::Cell;
use std::rc::{Rc, Weak as RcWeak};
use std::sync::{Arc, Weak as ArcWeak};
";

/// What there is one of for each of the two.
const TYPES: &str = "
#[derive(Clone, PartialEq)]
pub struct NRc { v: u8, c: Cell<u8>, next: Option<Rc<NRc>> }
impl NRc {
    fn new(v: u8) -> NRc { NRc { v, c: Cell::new(1), next: None } }
}
fn tailRc(n: &Rc<NRc>) -> Rc<NRc> { match &n.next { Some(n) => n.clone(), None => n.clone() } }
";

const LAST: &str = "
pub struct Last<'a>(&'a Cell<u8>, u8);
impl Drop for Last<'_> {
    fn drop(&mut self) { self.0.set(self.0.get().wrapping_mul(3) ^ self.1); }
}
";

/// What the program is run with, and prints what it gave.
const RUN: &str = "
type Gave = (u8, u8, u8, u8, u8);
fn goRc(which: usize, f: impl Fn(Rc<NRc>, Rc<NRc>, &dyn Fn(Rc<NRc>), u8, bool) -> Gave) {
    let (one, k, more, others) = (which % 2 == 0, which / 2 % 2 == 0, which / 4 % 4, which / 16);
    let next = || (!k).then(|| Rc::new(NRc { v: 9, c: Cell::new(4), next: None }));
    let p = Rc::new(NRc { v: 7, c: Cell::new(2), next: next() });
    let q = if one { p.clone() } else { Rc::new(NRc { v: 5, c: Cell::new(6), next: next() }) };
    let (clones, weaks) = [(0, 0), (1, 0), (0, 1), (2, 3)][more];
    // Of what comes next there can be others just as well.
    let all: Vec<_> = [Some(&p), Some(&q), p.next.as_ref(), q.next.as_ref()].into_iter().flatten().collect();
    // Not as many of each, or a program could tell that there are.
    let some = |times: usize| all.iter().enumerate().flat_map(move |(i, n)| vec![*n; times * (i + 1)]);
    let kept: Vec<_> = some(clones).map(Rc::clone).collect();
    let weak: Vec<_> = some(weaks).map(Rc::downgrade).collect();
    drop(all);
    let store = std::cell::RefCell::new(Vec::new());
    let keeps = |n: Rc<NRc>| {
        n.c.set(n.c.get() ^ 32);
        store.borrow_mut().push(n);
    };
    let g: &dyn Fn(Rc<NRc>) = if others == 0 { &|_| () } else { &keeps };
    let run = std::panic::AssertUnwindSafe(|| f(p, q, g, 3, k));
    match std::panic::catch_unwind(run) {
        Ok((v, w, x, y, z)) => print!(\"{v},{w},{x},{y},{z} \"),
        Err(_) => print!(\"panic \"),
    }
}
";
/// What a precondition tells apart, and in how many ways each of them is run.
const TOLD: usize = 4;
const WAYS: usize = 8;

fn given(which: usize) -> String {
    let (one, k) = (which % 2 == 0, which / 2 % 2 == 0);
    let same = if one { "" } else { "!" };
    let (v, c) = if one { (7, 2) } else { (5, 6) };
    let next = |of: &str| match k {
        true => format!("{of}.next.is_none()"),
        false => format!("{of}.next.is_some() && {of}.next.as_ref().unwrap().v == 9"),
    };
    format!(
        "/// requires: {same}Rc::ptr_eq(&p, &q) && x == 3 && k == {k}\n\
         /// requires: p.v == 7 && p.c.get() == 2 && {}\n\
         /// requires: q.v == {v} && q.c.get() == {c} && {}\n",
        next("p"),
        next("q")
    )
}

const ALL: [&str; 5] = ["p", "q", "a", "b", "c"];
const LASTS: [&str; 2] = ["d", "e"];

struct Maker<'d> {
    dice: &'d mut Dice,
    asks: bool,
}

impl Maker<'_> {
    /// One of the function's own as often as not.
    fn one(&mut self) -> &'static str {
        let all: &[&str] = if self.dice.roll(3) == 0 { &ALL } else { &ALL[2..] };
        self.dice.pick(all)
    }

    fn number(&mut self, deep: usize) -> String {
        let (n, m) = (self.one(), self.one());
        match self.dice.roll(if deep < 2 { 15 } else { 12 }) {
            0 => "x".into(),
            1 => self.dice.pick(&["0", "5", "7"]).into(),
            2 | 3 => format!("{n}.v"),
            4 => format!("{n}.c.get()"),
            5 | 6 => format!("Rc::strong_count(&{n}) as u8"),
            7 => format!("Rc::weak_count(&{n}) as u8"),
            8 => format!("Rc::ptr_eq(&{n}, &{m}) as u8"),
            9 => format!("({n} == {m}) as u8"),
            10 => "w.upgrade().map_or(9, |n| n.v)".into(),
            11 => format!("{n}.next.as_ref().map_or(3, |n| n.v)"),
            _ => format!("({} ^ {})", self.number(deep + 1), self.number(deep + 1)),
        }
    }

    /// Something about a `Vec` of them.
    fn of_all(&mut self, n: &str) -> String {
        let all = [
            "l.clear();",
            "l.truncate(1);",
            "l = l.clone();",
            "l = l.iter().skip(1).cloned().collect();",
            "l = l[..l.len() / 2].to_vec();",
            "let z = l.clone(); l.extend_from_slice(&z);",
            "l = vec![#.clone(); 2];",
            "if let Some(n) = l.pop() { # = n; }",
            "if let Some(n) = l.first().cloned() { # = n; }",
            "o = l.last().cloned();",
            "l.insert(0, #.clone());",
            "l.retain(|n| Rc::strong_count(n) > 2);",
            "y ^= l.iter().map(|n| Rc::strong_count(n) as u8).fold(l.len() as u8, |a, b| a ^ b);",
        ];
        self.dice.pick(&all).replace('#', n)
    }

    fn statement(&mut self, deep: usize) -> String {
        let (n, m, last) = (self.one(), self.one(), self.dice.pick(&LASTS));
        let new = self.number(1);
        match self.dice.roll(if deep < 2 { 40 } else { 34 }) {
            0..=2 => format!("{n} = {m}.clone();"),
            3 | 4 => format!("{n} = Rc::new(NRc::new({new}));"),
            5 | 6 => {
                let z = self.number(1);
                format!(
                    "let z = {z}; if let Some(n) = Rc::get_mut(&mut {n}) {{ n.v = z; }} else {{ y ^= 1; }}"
                )
            }
            7 | 8 => format!("let z = {new}; Rc::make_mut(&mut {n}).v = z;"),
            9 => format!("{n}.c.set({new});"),
            10 | 11 => format!("w = Rc::downgrade(&{n});"),
            12 => format!("if let Some(n) = w.upgrade() {{ {n} = n; }}"),
            13 => format!("o = Some({n}.clone());"),
            14 => self
                .dice
                .pick(&["o = None;", "o = o.clone();", "u = o.clone();", "w = w.clone();"])
                .into(),
            15 => format!("if let Some(n) = o.take() {{ {n} = n; }}"),
            16 => format!("std::mem::swap(&mut {n}, &mut {m});"),
            17 => format!("let old = std::mem::replace(&mut {n}, {m}.clone()); y ^= old.v;"),
            18 => format!(
                "match Rc::try_unwrap(std::mem::replace(&mut {n}, {m}.clone())) {{ Ok(n) => y ^= n.v, Err(n) => {m} = n }}"
            ),
            19 => format!("y ^= Rc::unwrap_or_clone({n}.clone()).v;"),
            20 => format!(
                "{n} = Rc::new(NRc {{ v: {new}, c: Cell::new(x), next: Some({m}.clone()) }});"
            ),
            21 => format!("{n} = tailRc(&{m});"),
            22 => format!(
                "let r = [{n}.clone(), {m}.clone()]; let s = r.clone(); y ^= Rc::strong_count(&s[0]) as u8;"
            ),
            23 => self.dice.pick(&["d = None;", "e = d.clone();", "d = e.take();"]).into(),
            24 => format!("{last} = Some(Rc::new(Last(&t, {new})));"),
            25 => format!("std::mem::forget({n}.clone());"),
            26 if deep == 0 => {
                self.asks = true;
                format!("g({n}.clone());")
            }
            27 => format!("y ^= {};", self.number(0)),
            28..=30 => {
                let gets = self.dice.pick(&[
                    "if let Some(n) = Rc::get_mut(&mut #) { n.next = Some(z); }",
                    "Rc::make_mut(&mut #).next = Some(z);",
                    "l.push(#.clone()); l.push(z);",
                ]);
                format!("let z = {m}.clone(); {}", gets.replace('#', n))
            }
            31..=33 => self.of_all(n),
            34 | 35 => {
                let on = self.dice.pick(&["k", "a.v > 5", "y == 0", "Rc::ptr_eq(&a, &b)"]);
                let (yes, no) = (self.statement(deep + 1), self.statement(deep + 1));
                format!("if {on} {{ {yes} }} else {{ {no} }}")
            }
            36 => {
                let laps = self.dice.pick(&["2", "3", "x"]);
                format!("for i in 0..{laps} {{ {} }}", self.statement(deep + 1))
            }
            // An own one goes with a given one, if nobody else has that.
            37 if deep == 0 => {
                let kept = self.dice.pick(&["g(#.clone());", "std::mem::forget(#.clone());", ""]);
                let gone = self
                    .dice
                    .pick(&["# = c.clone();", "drop(std::mem::replace(&mut #, b.clone()));"]);
                self.asks |= kept.starts_with('g');
                let put = "if let Some(n) = Rc::get_mut(&mut #) { n.next = Some(a.clone()); }";
                format!("{put} {kept} {gone}").replace('#', self.dice.pick(&["p", "q"]))
            }
            // Too many laps to go through one by one.
            38 => format!("for i in 0..9_001u16 {{ let n = {n}.clone(); }}"),
            _ => format!("y = {};", self.number(0)),
        }
    }
}

struct Program {
    statements: Vec<String>,
    /// Whether it calls what it is given.
    asks: bool,
    atomic: bool,
}

impl Program {
    fn new(dice: &mut Dice) -> Program {
        let mut maker = Maker { asks: false, dice };
        let many = 2 + maker.dice.roll(5);
        let statements = (0..many).map(|_| maker.statement(0)).collect();
        let asks = maker.asks;
        Program { statements, asks, atomic: dice.roll(3) == 0 }
    }

    /// The same without one of its statements. What this one gives is what the whole one seems to
    /// give to who does not notice that there is one more, or one less.
    fn without_one(&self, dice: &mut Dice) -> Program {
        let mut statements = self.statements.clone();
        statements.remove(dice.roll(statements.len()));
        Program { statements, ..*self }
    }

    /// A text about `Rc`s, for the one of the two that the program is about.
    fn of_these(&self, text: &str) -> String {
        if self.atomic { text.replace("Rc", "Arc") } else { text.to_string() }
    }

    fn text(&self, name: &str, contract: &str) -> String {
        self.of_these(&format!(
            "{contract}pub fn {name}(mut p: Rc<NRc>, mut q: Rc<NRc>, \
             g: &dyn Fn(Rc<NRc>), x: u8, k: bool) -> (u8, u8, u8, u8, u8) {{\n    \
             let t = Cell::new(1);\n    \
             let mut a = Rc::new(NRc::new(x));\n    \
             let (mut b, mut c) = (a.clone(), Rc::new(NRc::new(8)));\n    \
             let (mut w, mut y): (RcWeak<NRc>, _) = (Rc::downgrade(&c), 0u8);\n    \
             let (mut o, mut u): (Option<Rc<NRc>>, Option<Rc<NRc>>) = (None, None);\n    \
             let mut d = Some(Rc::new(Last(&t, 2)));\n    \
             let mut l = vec![c.clone()];\n    \
             let mut e = d.clone();\n    {}\n    \
             let many = [Rc::strong_count(&a), Rc::weak_count(&b), Rc::strong_count(&c)];\n    \
             let many = many.map(|n| n as u8 % 8);\n    \
             let many = many[0] ^ many[1] << 3 ^ many[2] << 5;\n    \
             (p.v ^ p.c.get(), q.v ^ y, a.v ^ b.c.get(), many, t.get() ^ c.v)\n}}\n",
            self.statements.join("\n    ")
        ))
    }
}

#[test]
fn random_programs_count_as_the_machine_does() {
    let Some(rustc) = rustc() else {
        eprintln!("skipped: no compiler");
        return;
    };
    let both = |text: &str| format!("{text}{}", text.replace("Rc", "Arc"));
    let head = format!("{HEAD}{}{LAST}", both(TYPES));
    let run = RUN.replacen("type Gave = (u8, u8, u8, u8, u8);\n", "", 1);
    let run = format!("type Gave = (u8, u8, u8, u8, u8);\n{}", both(&run));
    let (seed, cases, mut dice) = sweep(40);
    let mut programs: Vec<Program> = (0..cases).map(|_| Program::new(&mut dice)).collect();
    let less: Vec<Program> = programs.iter().map(|p| p.without_one(&mut dice)).collect();
    let many = programs.len();
    programs.extend(less);
    let dir = std::env::temp_dir().join(format!("verif-sharers-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let texts = programs.iter().enumerate().map(|(i, p)| p.text(&format!("f{i}"), ""));
    let rows =
        compile_and_run(&rustc, &dir, &format!("{head}{run}"), &texts.collect::<Vec<_>>(), |i| {
            let go = programs[i].of_these("goRc");
            (0..TOLD * WAYS).map(|n| format!("{go}({n}, f{i});\n")).collect()
        });
    println!("{} of {} compile", rows.len(), programs.len());
    assert!(rows.len() * 3 > programs.len(), "{} of {} compile", rows.len(), programs.len());

    let (mut text, mut wanted) = (head, Vec::new());
    for (&i, row) in rows.range(..many) {
        let (gave, asks): (Vec<&str>, _) = (row.split_whitespace().collect(), programs[i].asks);
        assert_eq!(gave.len(), TOLD * WAYS, "{row}");
        let mut check = |name: String, contract: String, holds: bool| {
            text += &programs[i].text(&name, &contract);
            wanted.push((name, i, holds));
        };
        for n in 0..2 {
            // Two that are one are not a counterexample to anything.
            let at = dice.roll(TOLD) | usize::from(dice.roll(4) != 0);
            let ways = |at: usize| (0..WAYS).map(|w| gave[at + w * TOLD]).collect::<Vec<_>>();
            let says_at = |at, v: &str| format!("{}/// ensures: ret == ({v})\n", given(at));
            let (same, all) = (at & !1, ways(at & !1));
            if same != at && !asks && all.iter().all(|w| *w == all[0]) {
                check(format!("same{i}_{n}"), says_at(same, all[0]), true);
            }
            let ways = ways(at);
            let says = |v: &str| says_at(at, v);
            let (one, is_known) = (ways[0], ways.iter().all(|w| *w == ways[0]));
            // What holds in all of these ways need not hold in any.
            if is_known && !asks {
                check(format!("one{i}_{n}"), says(one), true);
            }
            let wrong = match one.split_once(',') {
                Some((v, rest)) if is_known => {
                    format!("{},{rest}", v.parse::<u8>().unwrap() ^ 1)
                }
                // One of them gave something else than the others.
                _ => one.to_string(),
            };
            check(format!("wrong{i}_{n}"), says(&wrong), false);
            let less = rows.get(&(i + many)).and_then(|row| row.split_whitespace().nth(at));
            if let Some(less) = less.filter(|less| ways.iter().any(|w| w != less)) {
                check(format!("less{i}_{n}"), says(less), false);
            }
        }
    }
    agrees(&dir, &text, &wanted, |i| programs[i].text(&format!("f{i}"), ""));
}
