//! Random programs that write in cells through one `&` and read them through another one,
//! against the machine that runs them.
//!
//! Two that a program is given can be the same. A `RefCell` that it is given can be borrowed
//! already. And in between there is code that nobody here has, which can write in all that it can
//! get at. So each is run with cells that are the same and with such that are not, with a
//! `RefCell` in each state, and with functions that do nothing, or a lot.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{Dice, agrees, compile_and_run, rustc, sweep};

const HEAD: &str = "#![allow(unused)]
use std::cell::{Cell, Ref, RefCell, RefMut};
pub struct S { m: Cell<u8>, n: Cell<u8>, t: RefCell<u8> }
impl S {
    fn bump(&self) -> u8 { let was = self.m.get(); self.m.set(was.wrapping_add(1)); was }
    fn both(&self, c: &Cell<u8>) { c.set(3); self.n.set(4); }
}
pub struct Last<'a>(&'a Cell<u8>);
impl Drop for Last<'_> { fn drop(&mut self) { self.0.set(self.0.get() ^ 9); } }
fn put(c: &Cell<u8>, v: u8) -> u8 { c.set(v); c.get() }
fn read(r: &RefCell<u8>) -> u8 { match r.try_borrow() { Ok(v) => *v, Err(_) => 99 } }
";

/// What the program is run with, and prints what it gave.
const RUN: &str = "
type Gave = (u8, u8, u8, u8, u8);
fn go(which: usize, f: impl Fn(&Cell<u8>, &Cell<u8>, &RefCell<u8>, &S, &dyn Fn(&Cell<u8>), u8, bool) -> Gave) {
    let (one, k, held, others) = (which % 2 == 0, which / 2 % 2 == 0, which / 4 % 3, which / 12);
    let (a, two) = (Cell::new(7), Cell::new(if k { 7 } else { 1 }));
    let (r, s) = (RefCell::new(5), S { m: Cell::new(2), n: Cell::new(6), t: RefCell::new(8) });
    let b = if one { &a } else { &two };
    match held {
        0 => {}
        1 => std::mem::forget(r.borrow()),
        _ => std::mem::forget(r.borrow_mut()),
    }
    let writes = |c: &Cell<u8>| {
        a.set(a.get() ^ 32);
        s.m.set(64);
        c.set(c.get() ^ 16);
        if let Ok(mut r) = r.try_borrow_mut() { *r ^= 128; }
        if let Ok(mut t) = s.t.try_borrow_mut() { *t = 21; }
    };
    let g: &dyn Fn(&Cell<u8>) = if others == 0 { &|_| () } else { &writes };
    let run = std::panic::AssertUnwindSafe(|| f(&a, b, &r, &s, g, 3, k));
    match std::panic::catch_unwind(run) {
        Ok((v, w, x, y, z)) => print!(\"{v},{w},{x},{y},{z} \"),
        Err(_) => print!(\"panic \"),
    }
}
";
const INPUTS: usize = 24;

/// The same input as a precondition, but for what the function that it is given does.
fn given(which: usize) -> String {
    let (one, k, held) = (which % 2 == 0, which / 2 % 2 == 0, which / 4 % 3);
    let same = if one { "" } else { "!" };
    let b = if one || k { 7 } else { 1 };
    let r =
        ["r.try_borrow_mut().is_ok()", "r.try_borrow_mut().is_err()", "r.try_borrow().is_err()"];
    let has = ["&& *r.borrow() == 5", "&& r.try_borrow().is_ok() && *r.borrow() == 5", ""];
    format!(
        "/// requires: {same}std::ptr::eq(a, b) && a.get() == 7 && b.get() == {b} && x == 3 && k == {k}\n\
         /// requires: {} {}\n/// requires: s.m.get() == 2 && s.n.get() == 6\n\
         /// requires: s.t.try_borrow_mut().is_ok() && *s.t.borrow() == 8\n",
        r[held], has[held]
    )
}

const CELLS: [&str; 8] = ["a", "b", "&s.m", "&s.n", "&c", "&d", "cur", "row_at(&row, x)"];
const REFS: [&str; 4] = ["r", "&s.t", "&l", "&e"];

/// The guards that are there, by the number of the statement that made each.
type Guards = Vec<(usize, bool)>;

struct Maker<'d> {
    dice: &'d mut Dice,
    guards: Guards,
    asks: bool,
}

impl Maker<'_> {
    fn number(&mut self, deep: usize) -> String {
        let cell = self.dice.pick(&CELLS);
        let of = self.dice.pick(&REFS);
        match self.dice.roll(if deep < 2 { 16 } else { 10 }) {
            0 => "x".into(),
            1 => self.dice.pick(&["0", "5", "7"]).into(),
            2..=5 => format!("({cell}).get()"),
            6 => format!("read({of})"),
            7 => format!("({of}).try_borrow_mut().is_ok() as u8"),
            8 => match self.guards.is_empty() {
                true => "y".into(),
                false => format!("*g{}", self.guards[self.dice.roll(self.guards.len())].0),
            },
            9 => format!("std::ptr::eq({cell}, {}) as u8", self.dice.pick(&CELLS)),
            10 => format!("({cell}).replace({})", self.number(deep + 1)),
            11 => format!("put({cell}, {})", self.number(deep + 1)),
            12 => "s.bump()".into(),
            13 => format!("*({of}).borrow()"),
            _ => format!("({} ^ {})", self.number(deep + 1), self.number(deep + 1)),
        }
    }

    fn statement(&mut self, at: usize, deep: usize) -> String {
        let (cell, of) = (self.dice.pick(&CELLS), self.dice.pick(&REFS));
        match self.dice.roll(if deep < 2 { 29 } else { 20 }) {
            0..=3 => format!("({cell}).set({});", self.number(0)),
            4 => format!("({cell}).swap({});", self.dice.pick(&CELLS)),
            5 => format!("y = ({cell}).take();"),
            6 => format!("cur = {cell};"),
            7 => format!("*({of}).borrow_mut() = {};", self.number(1)),
            8 => format!("y = ({of}).replace({});", self.number(1)),
            9 => format!("s.both({cell});"),
            10 | 11 if deep == 0 => {
                let mutable = self.dice.roll(3) == 0;
                self.guards.push((at, mutable));
                let way = if mutable { "borrow_mut" } else { "borrow" };
                format!("let mut g{at} = ({of}).{way}();")
            }
            12 if deep == 0 && !self.guards.is_empty() => {
                let (n, _) = self.guards.remove(self.dice.roll(self.guards.len()));
                let way = self.dice.pick(&["drop", "std::mem::forget"]);
                format!("{way}(g{n});")
            }
            13 => match self.guards.iter().find(|(_, mutable)| *mutable).copied() {
                Some((n, _)) => format!("*g{n} = {};", self.number(1)),
                None => format!("y = {};", self.number(0)),
            },
            14 | 15 => {
                self.asks = true;
                format!("f({cell});")
            }
            16 => format!("{{ let last = Last({cell}); y ^= {}; }}", self.number(1)),
            17 => "let e = e.clone();".into(),
            18 => "let h = |v: u8| c.set(v ^ c.get()); h(x); h(y);".into(),
            19 => format!("y ^= {};", self.number(0)),
            20 | 21 => {
                let on = self.dice.pick(&["k", "a.get() > 5", "y == 0"]);
                let (yes, no) =
                    (self.statement(at + 10, deep + 1), self.statement(at + 20, deep + 1));
                format!("if {on} {{ {yes} }} else {{ {no} }}")
            }
            22 => format!(
                "if let Ok(mut t) = ({of}).try_borrow_mut() {{ *t ^= 3; {} }}",
                self.statement(at + 10, deep + 1)
            ),
            23 | 24 => {
                let laps = self.dice.pick(&["2", "3", "x"]);
                format!("for i in 0..{laps} {{ {} }}", self.statement(at + 10, deep + 1))
            }
            // Too many laps to go through one by one, so `cur` is any that it was put to.
            25 | 26 => {
                let all: &[&str] = if self.dice.roll(3) == 0 { &CELLS } else { &["&c", "&d"] };
                let (first, second) = (self.dice.pick(all), self.dice.pick(all));
                let new = self.number(1);
                format!(
                    "for i in 0..9_001u16 {{ cur = if i % 2 == 0 {{ {first} }} else {{ {second} }}; }}
    cur.set({new});"
                )
            }
            _ => format!("y = {};", self.number(0)),
        }
    }
}

struct Program {
    statements: Vec<String>,
    /// Whether it calls what it is given.
    asks: bool,
}

impl Program {
    fn new(dice: &mut Dice) -> Program {
        let mut maker = Maker { asks: false, guards: Vec::new(), dice };
        let many = 2 + maker.dice.roll(5);
        let statements = (0..many).map(|i| maker.statement(i, 0)).collect();
        Program { statements, asks: maker.asks }
    }

    /// The same without one of its statements. What this one gives is what the whole one seems to
    /// give to who does not notice that something was written.
    fn without_one(&self, dice: &mut Dice) -> Program {
        let mut statements = self.statements.clone();
        statements.remove(dice.roll(statements.len()));
        Program { statements, asks: self.asks }
    }

    fn text(&self, name: &str, contract: &str) -> String {
        format!(
            "{contract}pub fn {name}(a: &Cell<u8>, b: &Cell<u8>, r: &RefCell<u8>, s: &S, \
             f: &dyn Fn(&Cell<u8>), x: u8, k: bool) -> (u8, u8, u8, u8, u8) {{\n    \
             let (c, d) = (Cell::new(x), Cell::new(1));\n    \
             let row = [const {{ Cell::new(0u8) }}; 2];\n    \
             let (l, e) = (RefCell::new(x), RefCell::new(2));\n    \
             let (mut y, mut cur) = (0u8, &c);\n    {}\n    \
             (a.get(), b.get() ^ y, c.get() ^ read(&l), s.m.get() ^ d.get(), read(r) ^ read(&s.t))\n}}\n",
            self.statements.join("\n    ")
        )
    }
}

#[test]
fn random_cells_have_in_them_what_the_machine_finds_there() {
    let Some(rustc) = rustc() else {
        eprintln!("skipped: no compiler");
        return;
    };
    let head = format!(
        "{HEAD}fn row_at(row: &[Cell<u8>; 2], x: u8) -> &Cell<u8> {{ &row[(x % 2) as usize] }}\n"
    );
    let (seed, cases, mut dice) = sweep(40);
    let mut programs: Vec<Program> = (0..cases).map(|_| Program::new(&mut dice)).collect();
    let less: Vec<Program> = programs.iter().map(|p| p.without_one(&mut dice)).collect();
    let many = programs.len();
    programs.extend(less);
    let dir = std::env::temp_dir().join(format!("verif-borrowers-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let run = programs.iter().enumerate().map(|(i, p)| p.text(&format!("f{i}"), ""));
    let rows =
        compile_and_run(&rustc, &dir, &format!("{head}{RUN}"), &run.collect::<Vec<_>>(), |i| {
            (0..INPUTS).map(|n| format!("go({n}, f{i});\n")).collect()
        });
    println!("{} of {} compile", rows.len(), programs.len());
    assert!(rows.len() * 3 > programs.len(), "{} of {} compile", rows.len(), programs.len());

    let (mut text, mut wanted) = (head, Vec::new());
    for (&i, row) in rows.range(..many) {
        let (gave, asks): (Vec<&str>, _) = (row.split_whitespace().collect(), programs[i].asks);
        assert_eq!(gave.len(), INPUTS, "{row}");
        let mut check = |name: String, contract: String, holds: bool| {
            text += &programs[i].text(&name, &contract);
            wanted.push((name, i, holds));
        };
        // If one of them panics, that has to be seen. What else there is to give it is not tried.
        if gave.contains(&"panic") {
            check(format!("all{i}"), "/// requires: x == 3\n/// ensures: true\n".into(), false);
        }
        // Without what it is given, the two halves are the same.
        for n in 0..2 {
            let at = dice.roll(INPUTS / 2);
            let (one, other) = (gave[at], gave[at + INPUTS / 2]);
            let says = |v: &str| format!("{}/// ensures: ret == ({v})\n", given(at));
            let is_known = one != "panic" && one == other;
            // What holds with both functions need not hold with any.
            if is_known && !asks {
                check(format!("one{i}_{n}"), says(one), true);
            }
            let wrong = match one.split_once(',') {
                _ if !is_known => other.replace("panic", "0,0,0,0,0"),
                Some((v, rest)) => format!("{},{rest}", v.parse::<u8>().unwrap() ^ 1),
                None => unreachable!("five numbers"),
            };
            // One of the two gave something else than the other.
            let wrong = if one == "panic" || is_known { wrong } else { one.to_string() };
            check(format!("wrong{i}_{n}"), says(&wrong), false);
            let less = rows.get(&(i + many)).and_then(|row| row.split_whitespace().nth(at));
            if let Some(less) = less.filter(|less| one != "panic" && !["panic", one].contains(less))
            {
                check(format!("less{i}_{n}"), says(less), false);
            }
        }
    }
    agrees(&dir, &text, &wanted, |i| programs[i].text(&format!("f{i}"), ""));
}
