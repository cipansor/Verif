//! Random programs that move, swap, free and point into what is on the heap, against the
//! machine that runs them.
//!
//! Each is a list of statements over a few boxes, two vectors and two raw pointers. What the
//! statements do to them is followed here as well, only as far as which allocation is whose,
//! so that no pointer is looked through after what it pointed at was freed. What the program
//! gives is what rustc's machine code gave, and that becomes its contract.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{Dice, SPEC, agrees, compile_and_run, rustc, sweep};
use std::collections::BTreeSet;
use std::fmt::Write;
use std::rc::Rc;

const HEAD: &str = "
pub struct Holder { b: Box<u32>, n: u32 }
fn id(b: Box<u32>) -> Box<u32> { b }
fn hold(b: Box<u32>, n: u32) -> Holder { Holder { b, n } }
fn twice(b: &mut Box<u32>) { **b = b.wrapping_mul(2); }
fn fresh(b: &mut Box<u32>, n: u32) { *b = Box::new(n); }
fn poke(p: *mut u32, n: u32) { unsafe { *p ^= n } }
";

/// What each program starts with, and what it gives.
const FIRST: &str = "let mut a = Box::new(x);
    let mut b = Box::new(x ^ 1);
    let mut h = Holder { b: Box::new(2), n: x };
    let mut o = Some(Box::new(x & 7));
    let mut v = vec![Box::new(4), Box::new(x ^ 5)];
    let mut w = vec![6, x ^ 7];
    let mut p = &raw mut *a;
    let mut q = &raw mut w[0];";
const LAST: &str = "let last = [
        x, *a, *b, *h.b, h.n, o.map_or(77, |t| *t), v.len() as u32, *v[0], *v[v.len() - 1],
        w.len() as u32, w[0], w[w.len() - 1],
    ];
    last";
const GIVES: usize = 12;

/// Where a raw pointer leads: into an allocation, at an element.
type To = (usize, usize);

/// Which allocation is whose on one path.
#[derive(Clone)]
struct World {
    next: usize,
    a: usize,
    b: usize,
    h: usize,
    o: Option<usize>,
    v: Vec<usize>,
    w: (usize, usize),
    p: [To; 2],
    alive: BTreeSet<usize>,
}

impl World {
    fn first() -> World {
        World {
            next: 8,
            a: 0,
            b: 1,
            h: 2,
            o: Some(3),
            v: vec![4, 5],
            w: (6, 2),
            p: [(0, 0), (6, 0)],
            alive: (0..7).collect(),
        }
    }

    fn allocate(&mut self) -> usize {
        self.next += 1;
        self.alive.insert(self.next);
        self.next
    }

    fn leads(&self, k: usize) -> bool {
        let (to, i) = self.p[k];
        self.alive.contains(&to) && (to != self.w.0 || i < self.w.1)
    }

    /// The box with this name.
    fn boxed(&mut self, name: &str) -> &mut usize {
        match name {
            "a" => &mut self.a,
            "b" => &mut self.b,
            "h.b" => &mut self.h,
            name => {
                let i = name.trim_start_matches("v[").trim_end_matches(']');
                &mut self.v[i.parse::<usize>().unwrap()]
            }
        }
    }

    fn has(&self, name: &str) -> bool {
        match name.strip_prefix("v[") {
            Some(i) => i.trim_end_matches(']').parse::<usize>().unwrap() < self.v.len(),
            None => true,
        }
    }
}

/// What a statement does on every path that reaches it, or `None` where it must not run.
type Effect = Rc<dyn Fn(Vec<World>) -> Option<Vec<World>>>;

/// When a number can be read.
type Reads = Rc<dyn Fn(&World) -> bool>;

/// On each path by itself. `false` where the statement must not run.
fn each(f: impl Fn(&mut World) -> bool + 'static) -> Effect {
    Rc::new(move |mut all| all.iter_mut().all(&f).then_some(all))
}

#[derive(Clone)]
struct Stmt {
    text: String,
    does: Effect,
}

const BOXES: [&str; 5] = ["a", "b", "h.b", "v[0]", "v[1]"];

/// A number, and when it can be read.
fn number(dice: &mut Dice) -> (String, Reads) {
    let always: Reads = Rc::new(|_| true);
    match dice.roll(9) {
        0 | 1 => (["x", "1", "3", "9"][dice.roll(4)].into(), always),
        2 => ("h.n".into(), always),
        3 | 4 => {
            let name = dice.pick(&BOXES);
            (format!("*{name}"), Rc::new(|w| w.has(name)))
        }
        5 => ("w[1]".into(), Rc::new(|w| w.w.1 > 1)),
        6 => {
            let ((x, f), (y, g)) = (number(dice), number(dice));
            let op = dice.pick(&["^", "&", "|"]);
            (format!("({x} {op} {y})"), Rc::new(move |w| f(w) && g(w)))
        }
        _ => {
            let k = dice.roll(2);
            (format!("unsafe {{ *{} }}", ["p", "q"][k]), Rc::new(move |w| w.leads(k)))
        }
    }
}

fn statement(dice: &mut Dice, depth: usize) -> Stmt {
    let (n, reads) = number(dice);
    let (s, t) = (dice.pick(&BOXES), dice.pick(&BOXES));
    let (one, i) = (dice.pick(&["a", "b", "h.b"]), dice.roll(2));
    let k = dice.roll(2);
    let ptr = ["p", "q"][k];
    let swap = move |w: &mut World| {
        if s == t || !w.has(s) || !w.has(t) {
            return false;
        }
        let (x, y) = (*w.boxed(s), *w.boxed(t));
        (*w.boxed(s), *w.boxed(t)) = (y, x);
        true
    };
    let replace = move |w: &mut World| {
        let new = w.allocate();
        w.has(s) && {
            let old = std::mem::replace(w.boxed(s), new);
            w.alive.remove(&old)
        }
    };
    let grow = |w: &mut World, by: usize| {
        let old = w.w.0;
        w.alive.remove(&old);
        w.w = (w.allocate(), w.w.1 + by);
    };
    let (text, does): (String, Effect) = match dice.roll(if depth < 2 { 29 } else { 26 }) {
        0 => (format!("x = {n};"), each(move |w| reads(w))),
        1 | 2 => (format!("*{s} = {n};"), each(move |w| reads(w) && w.has(s))),
        3 => (format!("{s} = Box::new({n});"), each(move |w| reads(w) && replace(w))),
        4 => (format!("fresh(&mut {s}, {n});"), each(move |w| reads(w) && replace(w))),
        5 => (format!("twice(&mut {s});"), each(move |w| w.has(s))),
        6 => (format!("std::mem::swap(&mut {s}, &mut {t});"), each(swap)),
        7 => {
            let text = format!("a = std::mem::replace(&mut {t}, a);");
            (
                text,
                each(move |w| {
                    t != "a" && w.has(t) && {
                        let a = w.a;
                        w.a = std::mem::replace(w.boxed(t), a);
                        true
                    }
                }),
            )
        }
        8 => (format!("{one} = id({one});"), each(|_| true)),
        9 => {
            let text = "let t = a; a = b; b = t;".into();
            (
                text,
                each(|w| {
                    std::mem::swap(&mut w.a, &mut w.b);
                    true
                }),
            )
        }
        10 | 11 => {
            let make = ["Holder { b: a, n: h.n }", "hold(a, h.n)"][k];
            let text = format!("let t = {make}; a = Box::new({n}); h = t;");
            // The number is read after the box went into the holder.
            let reads = move |w: &World| reads(w) && !uses(&n, "a");
            (
                text,
                each(move |w| {
                    let ok = reads(w);
                    let new = w.allocate();
                    let old = std::mem::replace(&mut w.h, std::mem::replace(&mut w.a, new));
                    ok && w.alive.remove(&old)
                }),
            )
        }
        12 => {
            let text = "let t = h; h = Holder { n: t.n ^ 1, b: t.b };".into();
            (text, each(|_| true))
        }
        13 | 14 => {
            let text = format!("{ptr} = &raw mut *{s};");
            (
                text,
                each(move |w| {
                    w.has(s) && {
                        w.p[k] = (*w.boxed(s), 0);
                        true
                    }
                }),
            )
        }
        15 => {
            let text = format!("{ptr} = &raw mut w[{i}];");
            (
                text,
                each(move |w| {
                    i < w.w.1 && {
                        w.p[k] = (w.w.0, i);
                        true
                    }
                }),
            )
        }
        16 => (
            format!("{ptr} = {};", ["q", "p"][k]),
            each(move |w| {
                w.p[k] = w.p[1 - k];
                true
            }),
        ),
        17 | 18 => {
            let text = format!("unsafe {{ *{ptr} = {n} }};");
            (text, each(move |w| reads(w) && w.leads(k)))
        }
        19 => (format!("poke({ptr}, {n});"), each(move |w| reads(w) && w.leads(k))),
        20 => match i {
            0 => (
                format!("w.push({n});"),
                each(move |w| {
                    let ok = reads(w);
                    grow(w, 1);
                    ok
                }),
            ),
            _ => (
                "w.pop();".into(),
                each(|w| {
                    w.w.1 > 1 && {
                        w.w.1 -= 1;
                        true
                    }
                }),
            ),
        },
        21 => (format!("w[{i}] = {n};"), each(move |w| reads(w) && i < w.w.1)),
        22 => {
            let text = format!("v.push(b); b = Box::new({});", if k == 0 { "x" } else { "8" });
            (
                text,
                each(|w| {
                    let new = w.allocate();
                    w.v.push(std::mem::replace(&mut w.b, new));
                    w.v.len() < 5
                }),
            )
        }
        23 => {
            let how = ["v.pop().unwrap()", "v.remove(1)"][i];
            (
                format!("b = {how};"),
                each(move |w| {
                    w.v.len() > 1 && {
                        let old = w.b;
                        w.b = if i == 0 { w.v.pop().unwrap() } else { w.v.remove(1) };
                        w.alive.remove(&old)
                    }
                }),
            )
        }
        24 => (
            "v.swap(0, 1);".into(),
            each(|w| {
                w.v.len() > 1 && {
                    w.v.swap(0, 1);
                    true
                }
            }),
        ),
        25 => match i {
            0 => (
                format!("if let Some(t) = o.take() {{ {one} = t; }}"),
                each(move |w| match w.o.take() {
                    Some(t) => {
                        let old = std::mem::replace(w.boxed(one), t);
                        w.alive.remove(&old)
                    }
                    None => true,
                }),
            ),
            _ => (
                "o = Some(b); b = Box::new(5);".into(),
                each(|w| {
                    let new = w.allocate();
                    if let Some(old) = w.o.replace(std::mem::replace(&mut w.b, new)) {
                        w.alive.remove(&old);
                    }
                    true
                }),
            ),
        },
        26 | 27 => {
            let (yes, no) = (block(dice, depth + 1), block(dice, depth + 1));
            let on = ["k", "x & 1 == 1"][i];
            let text = format!("if {on} {{ {} }} else {{ {} }}", yes.text, no.text);
            (
                text,
                Rc::new(move |all| {
                    let (mut one, two) = ((yes.does)(all.clone())?, (no.does)(all)?);
                    one.extend(two);
                    Some(one)
                }),
            )
        }
        _ => {
            let body = block(dice, depth + 1);
            let text = format!("for _ in 0..2 {{ {} }}", body.text);
            (text, Rc::new(move |all| (body.does)((body.does)(all)?)))
        }
    };
    Stmt { text, does }
}

/// Whether a number is read from a variable.
fn uses(n: &str, name: &str) -> bool {
    n.split(|c: char| !c.is_alphanumeric()).any(|word| word == name)
}

fn block(dice: &mut Dice, depth: usize) -> Stmt {
    let all: Vec<Stmt> = (0..=dice.roll(3)).map(|_| statement(dice, depth)).collect();
    let text = all.iter().map(|s| s.text.as_str()).collect::<Vec<_>>().join(" ");
    let does = move |worlds| all.iter().try_fold(worlds, |worlds, s| (s.does)(worlds));
    Stmt { text, does: Rc::new(does) }
}

/// The body of a program: statements that can all run, one after another.
fn program(dice: &mut Dice) -> String {
    let (mut worlds, mut body) = (vec![World::first()], String::new());
    let mut left = 4 + dice.roll(8);
    while left > 0 {
        let s = statement(dice, 0);
        let Some(after) = (s.does)(worlds.clone()).filter(|all| all.len() <= 16) else { continue };
        worlds = after;
        let _ = write!(body, "\n    {}", s.text);
        left -= 1;
    }
    body
}

const INPUTS: [(u32, bool); 4] = [(0, false), (3, true), (6, false), (0xFFFF_FFFF, true)];

#[test]
fn random_heaps_hold_what_the_verifier_says() {
    let Some(rustc) = rustc() else {
        return;
    };
    let (seed, cases, mut dice) = sweep(40);
    let bodies: Vec<String> = (0..cases).map(|_| program(&mut dice)).collect();
    let function = |name: &str, i: usize| {
        format!(
            "#[allow(unused)]\npub fn {name}(mut x: u32, k: bool) -> [u32; {GIVES}] {{\n    \
             {FIRST}{}\n    {LAST}\n}}\n",
            bodies[i]
        )
    };
    let dir = std::env::temp_dir().join(format!("verif-heaps-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let programs: Vec<String> = (0..bodies.len()).map(|i| function(&format!("f{i}"), i)).collect();
    let rows = compile_and_run(&rustc, &dir, HEAD, &programs, |i| {
        let each = INPUTS.iter().map(|(x, k)| format!("print!(\"{{:?}};\", f{i}({x}, {k}));\n"));
        each.collect()
    });
    assert!(rows.len() * 4 > bodies.len() * 3, "only {} of {cases} compile", rows.len());

    let mut text = format!("{SPEC}{HEAD}");
    let mut wanted = Vec::new();
    for (&i, row) in &rows {
        let given: Vec<Vec<u32>> = row
            .trim_end_matches(';')
            .split(';')
            .map(|r| r.trim_matches(['[', ']']).split(", ").map(|n| n.parse().unwrap()).collect())
            .collect();
        let is = |(x, k): (u32, bool)| format!("(x == {x} && k == {k})");
        let any: Vec<String> = INPUTS.iter().map(|x| is(*x)).collect();
        let says = |of: &[u32]| {
            let all = of.iter().enumerate().map(|(j, n)| format!("ret[{j}] == {n}"));
            all.collect::<Vec<_>>().join(" && ")
        };
        let mut add = |name: String, may: bool, ensures: &[String]| {
            let _ = writeln!(text, "/// requires: {}", any.join(" || "));
            ensures.iter().for_each(|e| text += &format!("/// ensures: {e}\n"));
            text += &function(&name, i);
            wanted.push((name, i, may));
        };
        let good = INPUTS.iter().zip(&given).map(|(x, r)| format!("!{} || {}", is(*x), says(r)));
        add(format!("good{i}"), true, &good.collect::<Vec<_>>());
        let (at, one) = ((i + seed as usize) % INPUTS.len(), dice.roll(GIVES));
        let wrong = given[at][one] ^ (1 << dice.roll(3));
        let bad = format!("!{} || ret[{one}] == {wrong}", is(INPUTS[at]));
        add(format!("bad{i}"), false, &[bad]);
    }
    agrees(&dir, &text, &wanted, |i| format!("{}\nrust: {}", bodies[i], rows[&i]));
}
