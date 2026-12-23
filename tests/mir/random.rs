//! Programs nobody chose, against the machine that runs them.
//!
//! Each program is a function of two small inputs. It is compiled and run on all sixteen
//! of them, and its results become its contract. Then the verifier reads the same source:
//!
//! * with the true table it must not be refuted, and should be verified;
//! * that it returns something else than it does, on one input, must never be verified. A
//!   verifier that gets any value wrong on the way there would prove just that;
//! * a program that panics on some input must never be verified at all;
//! * and with an invariant that says nothing on its loops, neither may be.
//!
//! Some programs call functions that the verifier has only a contract of, which says less
//! than they do. There the true table need not be proved, but what is wrong still must not be.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does, and
//! `VERIF_RANDOM_SHOW` prints the programs left undecided for a reason that contains it.

use crate::support::{SPEC, rustc};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::Path;
use std::process::Command;
use verif::mir::verify::{self, Edition, FnOutcome, MirOptions};

/// What the programs call: writes through references, methods, an enum, a destructor.
const PRELUDE: &str = r#"#![allow(warnings)]
#[derive(Clone, Copy)]
pub struct Pt { pub x: u8, pub y: i8 }
#[derive(Clone, Copy)]
pub struct Nest { pub p: Pt, pub a: [u8; 3] }
#[derive(Clone, Copy)]
pub enum E { A, B(u8), C { x: u8, y: u8 } }
pub struct Noisy<'t>(pub &'t mut u8);
impl Drop for Noisy<'_> { fn drop(&mut self) { *self.0 = self.0.wrapping_add(1); } }
impl Pt {
    pub fn bump(&mut self, k: u8) -> u8 { self.x = self.x.wrapping_add(k); self.x }
    pub fn sum(&self) -> u8 { self.x.wrapping_add(self.y as u8) }
    pub fn at(&mut self) -> &mut u8 { &mut self.x }
}
impl E {
    pub fn get(&self) -> u8 { match self { E::A => 1, E::B(v) => *v, E::C { x, .. } => *x } }
    pub fn turn(&mut self) {
        *self = match *self { E::A => E::B(3), E::B(v) => E::C { x: v, y: 1 }, E::C { y, .. } => E::B(y) }
    }
}
pub trait Size { fn size(&self) -> u8 { 1 } fn twice(&self) -> u8 { self.size().wrapping_mul(2) } }
impl Size for Pt { fn size(&self) -> u8 { self.x } }
impl Size for E {}
pub fn set(p: &mut u8, v: u8) { *p = v; }
pub fn add(p: &mut u8, v: u8) -> u8 { let old = *p; *p = old.wrapping_add(v); old }
pub fn swap(p: &mut u8, q: &mut u8) { let t = *p; *p = *q; *q = t; }
pub fn pick<'t>(c: bool, p: &'t mut u8, q: &'t mut u8) -> &'t mut u8 { if c { p } else { q } }
pub fn clear(s: &mut [u8]) { let mut i = 0; while i < s.len() { s[i] = 0; i += 1; } }
pub fn total(s: &[u8]) -> u8 { let mut t = 0u8; for x in s { t = t.wrapping_add(*x); } t }
pub fn flip(o: &mut Option<u8>) { *o = match *o { Some(_) => None, None => Some(7) }; }
pub fn half(v: u8) -> Option<u8> { if v % 2 == 0 { Some(v / 2) } else { None } }
pub fn both(v: u8, w: u8) -> Option<u8> { let x = half(v)?; let y = half(w)?; Some(x.wrapping_add(y)) }
pub fn same<T>(t: T) -> T { t }
pub fn vec_of(k: u8) -> Vec<u8> { let mut v = Vec::new(); v.push(k); v }
"#;

/// Functions the verifier sees the contracts of, and not the bodies: a signature, then what
/// is said of it and what it does.
const OUTSIDE: [(&str, &str, &str); 9] = [
    ("zero(x: &mut u8) -> &mut u8", "ensures: *x == 0", "*x = 0; x"),
    ("low(x: u8) -> u8", "ensures: ret < 200", "x % 100"),
    ("peek(x: &u8) -> u8", "ensures: ret == *x", "*x"),
    (
        "bump(x: &mut u8, k: u8)",
        "ensures: *x == old(*x).wrapping_add(k)",
        "*x = x.wrapping_add(k);",
    ),
    ("first(x: &mut [u8; 3], k: u8)", "ensures: x[0] == k", "x[0] = k; x[2] ^= 1;"),
    ("under(x: u8, k: u8) -> u8", "requires: k > 0\n/// ensures: ret < k", "x % k"),
    (
        "maybe(x: u8) -> Option<u8>",
        "ensures: ret.is_none_or(|v| v == x)",
        "(x % 2 == 0).then_some(x)",
    ),
    ("some(x: &mut u8) -> Option<&mut u8>", "ensures: ret.is_some()", "Some(x)"),
    ("which<'t>(p: &'t mut u8, q: &'t mut u8) -> &'t mut u8", "ensures: true", "*p ^= 1; q"),
];

/// The module of those functions, with their bodies or with their contracts.
fn outside(bodies: bool) -> String {
    let mut out = "pub mod outside {\n".to_string();
    if !bodies {
        out += "extern \"C\" {\n";
    }
    for (sig, says, does) in OUTSIDE {
        let _ = match bodies {
            true => writeln!(out, "pub unsafe fn {sig} {{ {does} }}"),
            false => writeln!(out, "/// {says}\npub fn {sig};"),
        };
    }
    out + if bodies { "}\n" } else { "}\n}\n" }
}

/// Over each loop, where a contract can be.
const LOOP: &str = "// loop";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum T {
    U8,
    I8,
    Bool,
    Arr,
    Pair,
    Pt,
    Nest,
    Opt,
    Enum,
    Vec,
    Box,
}

const TYPES: [T; 11] =
    [T::U8, T::I8, T::Bool, T::Arr, T::Pair, T::Pt, T::Nest, T::Opt, T::Enum, T::Vec, T::Box];

struct Writer {
    seed: u64,
    vars: Vec<(String, T)>,
    next: usize,
    out: String,
    depth: usize,
    loops: usize,
    /// Whether a function is called that the verifier has only a contract of.
    outside: bool,
}

/// One program: its body, how many loops it has, and whether it calls [`outside`].
struct Program {
    text: String,
    loops: usize,
    outside: bool,
}

impl Writer {
    fn roll(&mut self, n: usize) -> usize {
        self.seed = self.seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.seed >> 33) % n as u64) as usize
    }

    fn pick<'t>(&mut self, of: &[&'t str]) -> &'t str {
        of[self.roll(of.len())]
    }

    fn line(&mut self, text: &str) {
        let _ = writeln!(self.out, "{}{text}", "    ".repeat(self.depth + 1));
    }

    fn fresh(&mut self) -> String {
        self.next += 1;
        format!("v{}", self.next)
    }

    /// A variable of a type, if there is one.
    fn var(&mut self, t: T) -> Option<String> {
        let of: Vec<String> = self.vars.iter().filter(|v| v.1 == t).map(|v| v.0.clone()).collect();
        if of.is_empty() { None } else { Some(of[self.roll(of.len())].clone()) }
    }

    /// An index into three elements. Rarely one that can be out of range.
    fn index(&mut self) -> String {
        match self.roll(12) {
            0 => format!("{} as usize", self.pick(&["a", "b"])),
            1..=5 => format!("(({}) % 3) as usize", self.byte(1)),
            _ => self.pick(&["0", "1", "2"]).into(),
        }
    }

    /// A place that holds a `u8` and can be written.
    fn slot(&mut self) -> String {
        for _ in 0..6 {
            let t = [T::U8, T::Arr, T::Pair, T::Pt, T::Nest, T::Box][self.roll(6)];
            let Some(v) = self.var(t) else { continue };
            return match t {
                T::U8 => v,
                T::Arr => format!("{v}[{}]", self.index()),
                T::Pair => format!("{v}.{}", self.roll(2)),
                T::Pt => format!("{v}.x"),
                T::Nest if self.roll(2) == 0 => format!("{v}.p.x"),
                T::Nest => format!("{v}.a[{}]", self.index()),
                _ => format!("*{v}"),
            };
        }
        "acc".into()
    }

    fn byte(&mut self, depth: usize) -> String {
        if depth == 0 || self.roll(4) == 0 {
            return match self.roll(6) {
                0 => self.roll(6).to_string(),
                1 => self.pick(&["a", "b"]).into(),
                2 => self.pick(&["100", "200", "255", "128"]).into(),
                _ => self.slot(),
            };
        }
        let d = depth - 1;
        match self.roll(32) {
            0..=3 => {
                let op = self.pick(&["add", "sub", "mul"]);
                format!("u8::wrapping_{op}({}, {})", self.byte(d), self.byte(d))
            }
            4 => {
                let op = self.pick(&["saturating_sub", "saturating_add", "max", "min", "abs_diff"]);
                format!("u8::{op}({}, {})", self.byte(d), self.byte(d))
            }
            5 | 6 => format!("({} {} {})", self.byte(d), self.pick(&["&", "|", "^"]), self.byte(d)),
            7 => format!("({} {} {})", self.byte(d), self.pick(&["/", "%"]), 1 + self.roll(4)),
            8 => format!("({} + {})", self.pick(&["a", "b", "1"]), self.byte(d)),
            9 => format!("({} as u8)", self.signed(d)),
            10 | 11 => {
                format!("(if {} {{ {} }} else {{ {} }})", self.cond(d), self.byte(d), self.byte(d))
            }
            12 => format!("({} as u8)", self.cond(d)),
            13 | 14 => match self.var(T::Opt) {
                Some(o) => match self.roll(5) {
                    0 => format!("{o}.unwrap()"),
                    1 => format!("{o}.unwrap_or({})", self.byte(d)),
                    2 => format!("{o}.map(|q| q.wrapping_add(1)).unwrap_or(9)"),
                    3 => format!("(match {o} {{ Some(q) => q, None => {} }})", self.byte(d)),
                    _ => format!("(if let Some(q) = {o} {{ q }} else {{ 4 }})"),
                },
                None => format!("half({}).unwrap_or(3)", self.byte(d)),
            },
            15 => format!("both({}, {}).unwrap_or(5)", self.byte(d), self.byte(d)),
            16 | 17 => match self.var(T::Enum) {
                Some(e) => match self.roll(4) {
                    0 => format!("{e}.get()"),
                    1 => format!("{e}.size()"),
                    2 => format!("{e}.twice()"),
                    _ => format!(
                        "(match {e} {{ E::A => 0, E::B(q) => q, E::C {{ x, y }} => x ^ y }})"
                    ),
                },
                None => "7".into(),
            },
            18 | 19 => match self.var(T::Pt) {
                Some(p) => format!("{p}.{}", self.pick(&["sum()", "size()", "twice()"])),
                None => "6".into(),
            },
            20 | 21 => match self.var(T::Arr) {
                Some(v) => match self.roll(8) {
                    0 => format!("total(&{v})"),
                    1 => format!("total(&{v}[1..])"),
                    2 => format!("(*{v}.iter().max().unwrap())"),
                    3 => format!("({v}.len() as u8)"),
                    4 => format!("{v}.iter().fold(0u8, |s, q| s.wrapping_mul(3).wrapping_add(*q))"),
                    5 => format!("(*{v}.last().unwrap())"),
                    6 => format!("({v}.iter().filter(|q| **q > 1).count() as u8)"),
                    _ => format!("(match &{v}[..] {{ [f, .., l] => *f ^ *l, _ => 0 }})"),
                },
                None => "5".into(),
            },
            22 | 23 => match self.var(T::Vec) {
                Some(v) => match self.roll(5) {
                    0 => format!("({v}.len() as u8)"),
                    1 => format!("total(&{v})"),
                    2 => format!("{v}.first().copied().unwrap_or(8)"),
                    3 => format!("{v}[0]"),
                    _ => format!("{v}.iter().copied().max().unwrap_or(2)"),
                },
                None => "4".into(),
            },
            24 => format!("same({})", self.byte(d)),
            25 | 26 => self.chain(d),
            _ => self.byte(d),
        }
    }

    /// Adapters on the elements of an array, and something that consumes them.
    fn chain(&mut self, depth: usize) -> String {
        let Some(v) = self.var(T::Arr) else { return "2".into() };
        let mut out = format!("{v}.iter().copied()");
        for _ in 0..1 + self.roll(4) {
            let n = self.roll(4);
            out += &match self.roll(9) {
                0 | 1 => ".rev()".to_string(),
                2 | 3 => format!(".take({n})"),
                4 | 5 => format!(".skip({n})"),
                6 => format!(".map(|q| q.wrapping_add({n}))"),
                7 => format!(".filter(|q| *q > {n})"),
                _ => format!(".step_by({})", n.max(1)),
            };
        }
        let e = self.byte(depth);
        out += &match self.roll(8) {
            0 => ".next().unwrap_or(9)".to_string(),
            1 => ".last().unwrap_or(9)".into(),
            2 => ".fold(1u8, |s, q| s.wrapping_mul(3) ^ q)".into(),
            3 => ".max().unwrap_or(9)".into(),
            4 => ".nth(1).unwrap_or(9)".into(),
            5 => ".enumerate().map(|(i, q)| q ^ i as u8).fold(0, |s, q| s ^ q)".into(),
            6 => return format!("({out}.count() as u8)"),
            _ => {
                return format!(
                    "{{ let k = {e}; ({out}.position(|q| q == k).unwrap_or(9) as u8) }}"
                );
            }
        };
        out
    }

    fn signed(&mut self, depth: usize) -> String {
        match self.var(T::I8) {
            Some(v) if depth == 0 || self.roll(2) == 0 => v,
            _ if depth == 0 => self.pick(&["-1i8", "5i8", "-100i8"]).into(),
            _ => {
                let d = depth - 1;
                match self.roll(4) {
                    0 => format!("({} as i8)", self.byte(d)),
                    1 => format!("({} >> 1)", self.signed(d)),
                    2 => format!("i8::wrapping_sub({}, {})", self.signed(d), self.signed(d)),
                    _ => format!("({} / 3)", self.signed(d)),
                }
            }
        }
    }

    fn cond(&mut self, depth: usize) -> String {
        if depth == 0 || self.roll(3) == 0 {
            return match self.var(T::Bool) {
                Some(v) if self.roll(2) == 0 => v,
                _ => format!(
                    "{} {} {}",
                    self.pick(&["a", "b"]),
                    self.pick(&["<", "==", ">"]),
                    self.roll(4)
                ),
            };
        }
        let d = depth - 1;
        match self.roll(7) {
            0 => format!("!({})", self.cond(d)),
            1 => format!("({} {} {})", self.cond(d), self.pick(&["&&", "||", "^"]), self.cond(d)),
            2 => format!("({} < {})", self.signed(d), self.signed(d)),
            3 => match self.var(T::Opt) {
                Some(o) => format!("{o}.{}()", self.pick(&["is_some", "is_none"])),
                None => "true".into(),
            },
            4 => match self.var(T::Arr) {
                Some(v) => format!("{v}.iter().any(|q| *q == {})", self.roll(4)),
                None => "false".into(),
            },
            _ => {
                let op = self.pick(&["<", "==", ">=", "!="]);
                format!("(({}) {op} {})", self.byte(d), self.byte(d))
            }
        }
    }

    fn value(&mut self, t: T) -> String {
        match t {
            T::U8 => self.byte(2),
            T::I8 => self.signed(2),
            T::Bool => self.cond(2),
            T::Arr if self.roll(4) == 0 => format!("[{}; 3]", self.byte(1)),
            T::Arr => format!("[{}, {}, {}]", self.byte(1), self.byte(1), self.byte(1)),
            T::Pair => format!("({}, {})", self.byte(1), self.byte(1)),
            T::Pt => format!("Pt {{ x: {}, y: {} }}", self.byte(1), self.signed(1)),
            T::Nest => format!("Nest {{ p: {}, a: {} }}", self.value(T::Pt), self.value(T::Arr)),
            T::Opt => match self.roll(4) {
                0 => "None".into(),
                1 => format!("half({})", self.byte(1)),
                2 => format!("both({}, {})", self.byte(1), self.byte(1)),
                _ => format!("Some({})", self.byte(1)),
            },
            T::Enum => match self.roll(3) {
                0 => "E::A".into(),
                1 => format!("E::B({})", self.byte(1)),
                _ => format!("E::C {{ x: {}, y: {} }}", self.byte(1), self.byte(1)),
            },
            T::Vec => format!("vec_of({})", self.byte(1)),
            T::Box => format!("Box::new({})", self.byte(1)),
        }
    }

    fn block(&mut self, n: usize) {
        let vars = self.vars.len();
        self.depth += 1;
        for _ in 0..n {
            self.statement();
        }
        self.depth -= 1;
        self.vars.truncate(vars);
    }

    /// Something done through references and pointers that are chosen, kept or changed.
    fn through(&mut self) {
        let (Some(x), Some(y)) = (self.var(T::Arr), self.var(T::U8)) else { return };
        let (c, k, n) = (self.cond(1), self.byte(1), self.roll(3));
        let turn =
            |what: &str| format!("let mut j = 0u8;\n{LOOP}\nwhile j < {n} {{ {what} j += 1; }}");
        let how = match self.roll(14) {
            0 => format!(
                "let mut o = Some(&mut {y}); if c {{ o = None; }} if let Some(q) = o {{ *q = k; }}"
            ),
            1 => format!(
                "let mut rs = [&mut {x}[0], &mut {y}]; if c {{ rs.swap(0, 1); }} *rs[0] = k; *rs[1] ^= 3;"
            ),
            2 => format!(
                "let (mut r, mut s) = (&mut {x}[1], &mut {y}); {} *r = k; *s ^= 1;",
                turn("std::mem::swap(&mut r, &mut s);")
            ),
            3 => format!(
                "let mut o = Some(&mut {y}); {} if let Some(q) = o {{ *q = k; }}",
                turn("o = o.take();")
            ),
            4 => format!(
                "let (mut o, mut s) = (Some(&mut {x}[2]), Some(&mut {y})); {} *o.unwrap() = k;",
                turn("std::mem::swap(&mut o, &mut s); if let Some(q) = &mut s { **q ^= 1; }")
            ),
            5 => format!(
                "let mut rs = [&mut {x}[0], &mut {y}]; {} *rs[1] = k;",
                turn("rs.swap(0, 1); *rs[0] = rs[0].wrapping_add(1);")
            ),
            6 => format!(
                "let p = &mut {y} as *mut u8; unsafe {{ *p = k; *p = (*p).wrapping_add(1); }}"
            ),
            7 => format!(
                "let p = &mut {y} as *mut u8; let q = p; unsafe {{ *p = k; *q ^= 1; acc = *p; }}"
            ),
            8 => format!(
                "let p = if c {{ &mut {x}[1] as *mut u8 }} else {{ &mut {y} as *mut u8 }}; unsafe {{ *p = k; }}"
            ),
            9 => format!("let (l, r) = {x}.split_at_mut(1); l[0] = k; r[1] = l[0] ^ r[0];"),
            10 => format!(
                "for (i, q) in {x}.iter_mut().enumerate().rev() {{ *q = q.wrapping_add(i as u8 ^ k); }}"
            ),
            11 => format!("let r = &mut {x}; let [f, m, _] = r; std::mem::swap(f, m); *m = k;"),
            12 => format!(
                "let mut rs = [&mut {y}; 1]; let i = (k % 2) as usize; if i < rs.len() {{ *rs[i] = 7; *rs[0] ^= 2; }}"
            ),
            _ => format!(
                "let mut v = vec![&mut {x}[0], &mut {y}]; let q = v.pop().unwrap(); *q = k; *v[0] ^= 1;"
            ),
        };
        self.loops += how.matches(LOOP).count();
        self.line(&format!("{{ let (c, k) = ({c}, {k}); {how} }}"));
    }

    /// A call that is answered by a contract.
    fn call_outside(&mut self) {
        let (Some(x), Some(y)) = (self.var(T::Arr), self.var(T::U8)) else { return };
        let (k, m) = (self.byte(1), 1 + self.roll(4));
        let how = match self.roll(12) {
            0 => format!("let r = outside::zero(&mut {y}); *r = k;"),
            1 => format!("let r = outside::zero(&mut {x}[1]); *r ^= k;"),
            2 => format!("{y} = outside::low(k) / 2;"),
            3 => format!("acc = outside::peek(&{y}) ^ outside::peek(&{x}[0]);"),
            4 => format!("outside::bump(&mut {x}[2], k); outside::bump(&mut {y}, 1);"),
            5 => format!("outside::first(&mut {x}, k);"),
            6 => format!("{y} = outside::under(k, {m});"),
            7 => format!("if let Some(q) = outside::maybe(k) {{ {y} = q; }}"),
            8 => format!("if let Some(q) = outside::some(&mut {y}) {{ *q = k; }}"),
            9 => format!("*outside::which(&mut {x}[0], &mut {y}) = k;"),
            10 => format!("outside::zero(&mut {y}); {x}[1] ^= {y};"),
            _ => format!("let r = &mut {x}; outside::first(r, k); r[0] ^= 1;"),
        };
        self.outside = true;
        self.line(&format!("unsafe {{ let k = {k}; {how} }}"));
    }

    fn statement(&mut self) {
        let deep = self.depth >= 2;
        // The rest are as likely as they were, so that a seed is about as hard.
        match self.roll(8) {
            0 => return self.through(),
            1 if self.outside => return self.call_outside(),
            _ => {}
        }
        match self.roll(if deep { 21 } else { 30 }) {
            0..=3 => {
                let t = TYPES[self.roll(TYPES.len())];
                let v = self.fresh();
                if t == T::Vec {
                    self.line(&format!("let mut {v}: Vec<u8> = Vec::new();"));
                } else {
                    let e = self.value(t);
                    self.line(&format!("let mut {v} = {e};"));
                }
                self.vars.push((v, t));
            }
            4..=6 => {
                let (e, p) = (self.byte(2), self.slot());
                self.line(&format!("{p} = {e};"));
            }
            7 | 8 => {
                let t = [T::Arr, T::Pair, T::Pt, T::Nest, T::Opt, T::Enum, T::I8, T::Bool]
                    [self.roll(8)];
                if let Some(v) = self.var(t) {
                    let e = self.value(t);
                    self.line(&format!("{v} = {e};"));
                }
            }
            9 => {
                let (e, p) = (self.byte(1), self.slot());
                self.line(&format!("{{ let k = {e}; set(&mut {p}, k); }}"));
            }
            10 => {
                let (e, p) = (self.byte(1), self.slot());
                self.line(&format!("{{ let k = {e}; let r = &mut {p}; *r = r.wrapping_add(k); }}"));
            }
            11 => {
                let (c, k) = (self.cond(1), self.byte(1));
                let (x, y) = (self.var(T::Arr), self.var(T::U8));
                if let (Some(x), Some(y)) = (x, y) {
                    let how = match self.roll(3) {
                        0 => format!("let r = if c {{ &mut {x}[1] }} else {{ &mut {y} }}; *r = k;"),
                        1 => format!("*pick(c, &mut {x}[2], &mut {y}) = k;"),
                        _ => format!("let mut r = &mut {x}[0]; if c {{ r = &mut {y}; }} *r = k;"),
                    };
                    self.line(&format!("{{ let (c, k) = ({c}, {k}); {how} }}"));
                }
            }
            12 => {
                let (x, y) = (self.var(T::Pair), self.var(T::Arr));
                if let (Some(x), Some(y)) = (x, y) {
                    let i = self.roll(3);
                    self.line(&format!("swap(&mut {x}.0, &mut {y}[{i}]);"));
                }
            }
            13 => {
                if let Some(o) = self.var(T::Opt) {
                    let how = match self.roll(4) {
                        0 => format!("flip(&mut {o});"),
                        1 => format!("if let Some(q) = &mut {o} {{ *q = q.wrapping_add(1); }}"),
                        2 => format!("let q = {o}.take(); {o} = q.or(Some(1));"),
                        _ => format!("if let Some(ref mut q) = {o} {{ set(q, 9); }}"),
                    };
                    self.line(&format!("{{ {how} }}"));
                }
            }
            14 => {
                if let Some(e) = self.var(T::Enum) {
                    let how = match self.roll(3) {
                        0 => format!("{e}.turn();"),
                        1 => format!(
                            "match &mut {e} {{ E::B(q) => *q = 6, E::C {{ y, .. }} => *y = 2, _ => {{}} }}"
                        ),
                        _ => format!("if let E::B(q) = {e} {{ {e} = E::C {{ x: q, y: q }}; }}"),
                    };
                    self.line(&how);
                }
            }
            15 => {
                if let Some(p) = self.var(T::Pt) {
                    let k = self.byte(1);
                    let how = match self.roll(3) {
                        0 => format!("{p}.bump(k);"),
                        1 => format!("*{p}.at() = k;"),
                        _ => format!("let r = &mut {p}; r.y = k as i8; r.x = r.x ^ k;"),
                    };
                    self.line(&format!("{{ let k = {k}; {how} }}"));
                }
            }
            16 => {
                if let Some(v) = self.var(T::Arr) {
                    let k = self.byte(1);
                    let how = match self.roll(6) {
                        0 => format!("clear(&mut {v}[1..]);"),
                        1 => format!("for q in {v}.iter_mut() {{ *q = q.wrapping_add(k); }}"),
                        2 => format!("let [p, q, r] = {v}; {v} = [r, k, p];"),
                        3 => format!("if let [f, .., l] = &mut {v}[..] {{ *f = *l; *l = k; }}"),
                        4 => format!("let s = &mut {v}[..]; s[0] = k; s[2] = s[0] ^ s[1];"),
                        _ => format!("clear(&mut {v});"),
                    };
                    self.line(&format!("{{ let k = {k}; {how} }}"));
                }
            }
            17 | 18 => {
                if let Some(v) = self.var(T::Vec) {
                    let k = self.byte(1);
                    let how = match self.roll(6) {
                        0 => format!("{v}.clear();"),
                        1 => format!("let q = {v}.pop(); acc ^= q.unwrap_or(1);"),
                        2 => format!("if let Some(q) = {v}.last_mut() {{ *q = k; }}"),
                        _ => format!("{v}.push(k);"),
                    };
                    self.line(&format!("{{ let k = {k}; {how} }}"));
                }
            }
            19 => {
                if let Some(v) = self.var(T::U8) {
                    let (e, p) = (self.byte(1), self.byte(1));
                    let how = match self.roll(3) {
                        0 => format!("{{ let n = Noisy(&mut {v}); *n.0 = {}; }}", self.roll(9)),
                        1 => format!(
                            "{{ let (k, m) = ({e}, {p}); let mut f = |q: u8| {{ {v} = {v}.wrapping_add(q); }}; f(k); f(m); }}"
                        ),
                        _ => {
                            format!("{{ let k = {e}; let f = move |q: u8| q ^ k; {v} = f({v}); }}")
                        }
                    };
                    self.line(&how);
                }
            }
            20 => {
                let p = self.slot();
                self.line(&format!("acc = acc.wrapping_mul(5).wrapping_add({p});"));
            }
            21..=24 => {
                let c = self.cond(2);
                self.line(&format!("if {c} {{"));
                self.block(2);
                if self.roll(8) == 0 {
                    let e = self.byte(1);
                    self.line(&format!("    return {e};"));
                }
                if self.roll(2) == 0 {
                    self.line("} else {");
                    self.block(2);
                }
                self.line("}");
            }
            25 => {
                let e = self.byte(1);
                self.line(&format!("match {e} {{"));
                for arm in ["0", "1..=3", "q if q % 2 == 0", "_"] {
                    self.line(&format!("{arm} => {{"));
                    self.block(1);
                    self.line("}");
                }
                self.line("}");
            }
            _ => {
                self.loops += 1;
                let n = 1 + self.roll(3);
                let marker = |w: &mut Writer| w.line(LOOP);
                match self.roll(4) {
                    0 => {
                        let i = self.fresh();
                        self.line(&format!("let mut {i} = 0u8;"));
                        marker(self);
                        self.line(&format!("while {i} < {n} {{"));
                        self.line(&format!("    {i} += 1;"));
                    }
                    1 => {
                        marker(self);
                        self.line(&format!("for i in 0..{n}u8 {{"));
                    }
                    2 => {
                        let end = self.pick(&["a", "b"]);
                        marker(self);
                        self.line(&format!("for i in 0..={end} {{"));
                    }
                    _ => {
                        let v = self.var(T::Arr).unwrap_or("[1u8, 2]".into());
                        marker(self);
                        self.line(&format!("for i in {v} {{"));
                    }
                }
                self.block(2);
                if self.roll(5) == 0 {
                    let (c, how) = (self.cond(1), self.pick(&["break", "continue"]));
                    self.line(&format!("    if {c} {{ {how}; }}"));
                }
                self.line("}");
            }
        }
    }

    fn program(seed: u64) -> Program {
        let mut w = Writer {
            seed: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15),
            vars: vec![("acc".into(), T::U8)],
            next: 0,
            out: "    let mut acc = 0u8;\n".into(),
            depth: 0,
            loops: 0,
            outside: false,
        };
        for _ in 0..5 {
            w.roll(2);
        }
        // One in four, and it is only then that there is such a call at all.
        w.outside = w.roll(4) == 0;
        for t in [T::Arr, TYPES[w.roll(TYPES.len())], TYPES[w.roll(TYPES.len())]] {
            let v = w.fresh();
            let e = if t == T::Vec { "Vec::<u8>::new()".into() } else { w.value(t) };
            w.line(&format!("let mut {v} = {e};"));
            w.vars.push((v, t));
        }
        for _ in 0..4 {
            w.statement();
        }
        let e = w.byte(2);
        w.line(&format!("acc ^ {e}"));
        let outside = w.out.contains("outside::");
        Program { text: w.out, loops: w.loops, outside }
    }
}

/// What a program does on `(a, b)`, for `a` and `b` below four. `None` where it panics.
type Table = Vec<Option<u8>>;

/// Compile and run the programs. One that does not compile is left out.
fn run(rustc: &str, dir: &Path, programs: &[Program]) -> BTreeMap<usize, Table> {
    let mut keep: BTreeSet<usize> = (0..programs.len()).collect();
    let (src, exe) = (dir.join("run.rs"), dir.join("run"));
    loop {
        let mut text = PRELUDE.to_string() + &outside(true);
        let mut starts = Vec::new();
        for &i in &keep {
            starts.push((text.lines().count() + 1, i));
            let _ = write!(text, "pub fn f{i}(a: u8, b: u8) -> u8 {{\n{}}}\n", programs[i].text);
        }
        let end = text.lines().count();
        let list: Vec<String> = keep.iter().map(|i| format!("f{i}")).collect();
        let _ = write!(
            text,
            "static FS: [fn(u8, u8) -> u8; {}] = [{}];\nfn main() {{\n    \
             std::panic::set_hook(Box::new(|_| ()));\n    for f in FS {{ for a in 0..4 {{ for b in 0..4 {{\n        \
             match std::panic::catch_unwind(|| f(a, b)) {{ Ok(v) => print!(\"{{v}} \"), Err(_) => print!(\"p \") }}\n    \
             }} }} println!(); }}\n}}\n",
            list.len(),
            list.join(", ")
        );
        std::fs::write(&src, text).unwrap();
        let out = Command::new(rustc)
            .args(["--edition", "2021", "-Cdebuginfo=0", "--error-format=short", "-o"])
            .args([&exe, &src])
            .output()
            .unwrap();
        if out.status.success() {
            break;
        }
        let before = keep.len();
        let errors = String::from_utf8_lossy(&out.stderr);
        for line in errors.lines().filter(|l| l.contains(": error")) {
            let at = line.split("run.rs:").nth(1).and_then(|r| r.split(':').next()?.parse().ok());
            let Some(at) = at.filter(|a: &usize| *a <= end) else { continue };
            if let Some((_, i)) = starts.iter().rev().find(|(s, _)| *s <= at) {
                keep.remove(i);
            }
        }
        assert!(keep.len() < before, "rustc failed for no program's sake:\n{errors}");
    }
    let out = Command::new(&exe).output().unwrap();
    let rows = String::from_utf8(out.stdout).unwrap();
    let table = |l: &str| l.split_whitespace().map(|v| v.parse().ok()).collect();
    keep.into_iter().zip(rows.lines().map(table)).collect()
}

fn ensures(table: &Table) -> String {
    let row = |(k, v): (usize, &Option<u8>)| {
        format!("a == {} && b == {} && ret == {}", k / 4, k % 4, v.unwrap_or(0))
    };
    table.iter().enumerate().map(row).collect::<Vec<_>>().join(" || ")
}

#[test]
fn random_programs_do_what_the_verifier_says() {
    let Some(rustc) = rustc() else {
        eprintln!("skipped: no compiler");
        return;
    };
    let var = |n: &str, or: u64| std::env::var(n).ok().and_then(|v| v.parse().ok()).unwrap_or(or);
    let (seed, cases) = (var("VERIF_RANDOM_SEED", 1), var("VERIF_RANDOM_CASES", 120));
    let programs: Vec<Program> =
        (0..cases).map(|k| Writer::program(seed * 1_000_003 + k)).collect();
    let dir = std::env::temp_dir().join(format!("verif-random-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let tables = run(&rustc, &dir, &programs);

    let mut text = PRELUDE.to_string() + SPEC + &outside(false);
    // What each function is and whether it may be verified.
    let mut wanted: Vec<(String, usize, bool)> = Vec::new();
    let mut add = |name: String, i: usize, may: bool, clauses: &[String], over_loops: &str| {
        for c in clauses {
            let _ = writeln!(text, "/// {c}");
        }
        let body = programs[i].text.replace(LOOP, over_loops);
        let _ = write!(text, "pub fn {name}(a: u8, b: u8) -> u8 {{\n{body}}}\n");
        wanted.push((name, i, may));
    };
    for (&i, table) in &tables {
        let small = "requires: a < 4 && b < 4".to_string();
        let good = format!("ensures: {}", ensures(table));
        if table.contains(&None) {
            add(format!("panics{i}"), i, false, &[small, "ensures: true".into()], "");
            continue;
        }
        let k = (i * 7 + seed as usize) % 16;
        let at = format!("requires: a == {} && b == {}", k / 4, k % 4);
        let bad = format!("ensures: ret != {}", table[k].unwrap());
        if !programs[i].outside {
            add(format!("good{i}"), i, true, &[small, good], "");
        }
        add(format!("bad{i}"), i, false, &[at.clone(), bad.clone()], "");
        if programs[i].loops > 0 {
            add(format!("vague{i}"), i, false, &[at, bad], "spec! { invariant: true }");
        }
    }
    let src = dir.join("check.rs");
    std::fs::write(&src, &text).unwrap();
    let opts = MirOptions {
        edition: Some(Edition::Rust2021),
        time_budget: Some(std::time::Duration::from_secs(3)),
        ..MirOptions::default()
    };
    let share = wanted.len().div_ceil(4).max(1);
    let outcomes: Vec<(String, FnOutcome)> = std::thread::scope(|s| {
        let parts: Vec<_> = wanted
            .chunks(share)
            .map(|part| {
                let only: Vec<String> = part.iter().map(|w| w.0.clone()).collect();
                let (src, opts) = (&src, &opts);
                let work = move || verify::verify_file(src, &only, opts);
                std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(s, work).unwrap()
            })
            .collect();
        parts.into_iter().flat_map(|p| p.join().unwrap().expect("a report").outcomes).collect()
    });
    std::fs::remove_dir_all(&dir).unwrap();

    let by_name: BTreeMap<&str, &FnOutcome> =
        outcomes.iter().map(|(n, o)| (n.as_str(), o)).collect();
    let (mut wrong, mut proved, mut open) = (Vec::new(), 0, BTreeMap::new());
    for (name, i, may) in &wanted {
        let Some(o) = by_name.get(name.as_str()) else { panic!("`{name}` was not reported") };
        match (o, may) {
            (FnOutcome::Verified { .. }, true) => proved += 1,
            (FnOutcome::Verified { .. }, false) | (FnOutcome::Failed { .. }, true) => {
                let table = &tables[i];
                wrong.push(format!("{name}: {o}\nrust: {table:?}\n{}", programs[*i].text));
            }
            (_, true) => {
                let why = o.to_string();
                if std::env::var("VERIF_RANDOM_SHOW").is_ok_and(|s| why.contains(&s)) {
                    println!("{name}: {why}\n{}", programs[*i].text);
                }
                *open.entry(why).or_insert(0) += 1;
            }
            _ => {}
        }
    }
    let goods = wanted.iter().filter(|w| w.2).count();
    if std::env::var("VERIF_RANDOM_CASES").is_ok() {
        println!("{proved} of {goods} proved, {} programs panic", tables.len() - goods);
        let mut open: Vec<_> = open.into_iter().map(|(why, n)| (n, why)).collect();
        open.sort_by(|a, b| b.cmp(a));
        open.iter().take(25).for_each(|(n, why)| println!("{n:4} {why}"));
    }
    assert!(wrong.is_empty(), "{} wrong:\n{}", wrong.len(), wrong.join("\n\n"));
    assert!(proved * 2 > goods, "only {proved} of {goods} true contracts were proved");
}
