//! Random programs that walk raw pointers over an array, a `Vec` with room for more, and
//! numbers that are taken apart into bytes, against the machine that runs them.
//!
//! Where each pointer can be is followed here as well, as the least and the most bytes from the
//! start of what it points into, so that no program does what is undefined. One twin of each
//! ends by doing so, and is not to be proved.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{Dice, hold_what_they_gave, rustc, sweep};
use std::fmt::Write;
use std::rc::Rc;

const HEAD: &str = "
fn put(p: *mut u8, n: u8) -> *mut u8 { unsafe { p.write(n); p.add(1) } }
fn both(p: *const u8) -> u16 { unsafe { p.cast::<u16>().read_unaligned() } }
fn total(xs: &[u8]) -> u32 {
    let (mut p, mut s) = (xs.as_ptr(), 0);
    let end = unsafe { p.add(xs.len()) };
    while p != end { unsafe { s += *p as u32; p = p.add(1); } }
    s
}
";

/// What each program starts with, and what it gives.
const FIRST: &str = "let mut a = [1u8, 2, 3, x as u8, 5, 6, 7, k as u8];
    let mut b = Box::new(x ^ 0x0102_0304);
    let mut s = [x as u16, 7, 0x1234, 9];
    let mut v = Vec::with_capacity(6);
    v.push(4u8);
    v.push(x as u8);
    v.push(8);
    let mut p = a.as_mut_ptr();
    let mut q = v.as_mut_ptr();";
const LAST: &str = "let last = [
        x, u32::from_le_bytes([a[0], a[1], a[2], a[3]]), u32::from_le_bytes([a[4], a[5], a[6], a[7]]),
        *b, s[0] as u32, s[1] as u32, s[2] as u32, s[3] as u32,
        v.len() as u32, v[0] as u32, v[v.len() - 1] as u32,
    ];
    last";
const GIVES: usize = 11;

/// How many bytes there are to point into: `a`, `*b`, `s` and `v`.
const SIZES: [usize; 4] = [8, 4, 8, 6];
const V: usize = 3;

/// Where a pointer can be: in which of the four, and at how many bytes from its start.
#[derive(Clone, Copy)]
struct To {
    of: usize,
    least: usize,
    most: usize,
    /// The part of it that the pointer was made to. Whether it may lead to what is next to
    /// that is not settled in Rust.
    part: (usize, usize),
}

impl To {
    fn new(of: usize) -> To {
        To { of, least: 0, most: 0, part: (0, SIZES[of]) }
    }

    /// Whether some bytes from here on are there on every path.
    fn has(self, n: usize) -> bool {
        self.part.0 <= self.least && self.most + n <= self.part.1
    }

    fn moved(self, by: isize) -> To {
        let by = |n: usize| n.wrapping_add_signed(by);
        To { least: by(self.least), most: by(self.most), ..self }
    }
}

#[derive(Clone)]
struct World {
    p: [To; 2],
    len: usize,
    /// Which bytes where the elements of `v` are have been written.
    written: [bool; 6],
}

impl World {
    fn first() -> World {
        let written = [true, true, true, false, false, false];
        World { p: [To::new(0), To::new(V)], len: 3, written }
    }

    /// Whether some bytes from a pointer on can be read.
    fn reads(&self, k: usize, n: usize) -> bool {
        let at = self.p[k];
        at.has(n) && (at.of != V || (at.least..at.most + n).all(|i| self.written[i]))
    }

    fn writes(&mut self, k: usize, n: usize) -> bool {
        let at = self.p[k];
        if at.of == V && at.has(n) {
            (at.most..at.least + n).for_each(|i| self.written[i] = true);
        }
        at.has(n)
    }

    fn apart(&self, n: usize) -> bool {
        let [p, q] = self.p;
        p.of != q.of || p.most + n <= q.least || q.most + n <= p.least
    }
}

type Effect = Rc<dyn Fn(Vec<World>) -> Option<Vec<World>>>;
type Reads = Rc<dyn Fn(&World) -> bool>;

fn each(f: impl Fn(&mut World) -> bool + 'static) -> Effect {
    Rc::new(move |mut all| all.iter_mut().all(&f).then_some(all))
}

struct Stmt {
    text: String,
    does: Effect,
}

/// A number, and when it can be read.
fn number(dice: &mut Dice) -> (String, Reads) {
    let always: Reads = Rc::new(|_| true);
    let (k, i) = (dice.roll(2), dice.roll(4));
    let p = ["p", "q"][k];
    match dice.roll(12) {
        0 | 1 => (["x", "1", "3", "200"][i].into(), always),
        2 => (format!("a[{i}] as u32"), always),
        3 => (format!("s[{i}] as u32"), always),
        4 => (format!("v[{i}] as u32"), Rc::new(move |w| i < w.len)),
        5 => {
            let ((x, f), (y, g)) = (number(dice), number(dice));
            let op = dice.pick(&["^", "&", "|"]);
            (format!("(({x}) {op} ({y}))"), Rc::new(move |w| f(w) && g(w)))
        }
        6 => (format!("both({p}) as u32"), Rc::new(move |w| w.reads(k, 2))),
        7 => {
            let text = format!("unsafe {{ {p}.cast::<u32>().read_unaligned() }}");
            (text, Rc::new(move |w| w.reads(k, 4)))
        }
        8 => {
            let text = format!("total(unsafe {{ std::slice::from_raw_parts({p}, {i}) }})");
            (text, Rc::new(move |w| w.reads(k, i)))
        }
        9 => {
            let text = "unsafe { p.offset_from(q) } as u32";
            (text.into(), Rc::new(|w| w.p[0].of == w.p[1].of))
        }
        10 => {
            let op = ["==", "<", "!=", ">="][i];
            (format!("(p {op} q) as u32"), Rc::new(|w| w.p[0].of == w.p[1].of))
        }
        _ => (format!("unsafe {{ *{p} }} as u32"), Rc::new(move |w| w.reads(k, 1))),
    }
}

fn statement(dice: &mut Dice, depth: usize) -> Stmt {
    let (n, reads) = number(dice);
    let (k, i, j) = (dice.roll(2), dice.roll(8), dice.roll(5));
    let (p, q) = (["p", "q"][k], ["q", "p"][k]);
    let (text, does): (String, Effect) = match dice.roll(if depth < 2 { 27 } else { 24 }) {
        0 => (format!("x = {n};"), each(move |w| reads(w))),
        1 => {
            let of = j % 4;
            let to = ["a.as_mut_ptr()", "(&raw mut *b).cast()", "s.as_mut_ptr().cast()"];
            let to = to.get(of).unwrap_or(&"v.as_mut_ptr()");
            let go = move |w: &mut World| {
                w.p[k] = To::new(of);
                true
            };
            (format!("{p} = {to};"), each(go))
        }
        2 => {
            let text = format!("{p} = &raw mut a[{i}];");
            let go = move |w: &mut World| {
                w.p[k] = To { of: 0, least: i, most: i, part: (i, i + 1) };
                true
            };
            (text, each(go))
        }
        3 | 4 => {
            let how = ["add", "wrapping_add"][i % 2];
            let ahead = move |w: &mut World| {
                w.p[k] = w.p[k].moved(j as isize);
                w.p[k].has(0)
            };
            (format!("{p} = unsafe {{ {p}.{how}({j}) }};"), each(ahead))
        }
        5 | 6 => {
            let how = [format!("sub({j})"), format!("offset(-{j})")][i % 2].clone();
            let back = move |w: &mut World| {
                let back = w.p[k].least >= j;
                w.p[k] = w.p[k].moved(-(j as isize));
                back && w.p[k].has(0)
            };
            (format!("{p} = unsafe {{ {p}.{how} }};"), each(back))
        }
        // As far as an input says.
        7 | 8 => {
            let ahead = move |w: &mut World| {
                w.p[k].most += 3;
                w.p[k].has(0)
            };
            (format!("{p} = unsafe {{ {p}.add((x & 3) as usize) }};"), each(ahead))
        }
        9 => {
            let same = move |w: &mut World| {
                w.p[k] = w.p[1 - k];
                true
            };
            (format!("{p} = {q};"), each(same))
        }
        10 | 11 => {
            let text = format!("unsafe {{ *{p} = ({n}) as u8 }};");
            (text, each(move |w| reads(w) && w.writes(k, 1)))
        }
        12 => {
            let text = format!("unsafe {{ {p}.cast::<u16>().write_unaligned(({n}) as u16) }};");
            (text, each(move |w| reads(w) && w.writes(k, 2)))
        }
        13 => {
            let text = format!("unsafe {{ {p}.cast::<u32>().write_unaligned({n}) }};");
            (text, each(move |w| reads(w) && w.writes(k, 4)))
        }
        14 => {
            let ahead = move |w: &mut World| {
                let there = reads(w) && w.writes(k, 1);
                w.p[k] = w.p[k].moved(1);
                there
            };
            (format!("{p} = put({p}, ({n}) as u8);"), each(ahead))
        }
        15 => {
            let text = format!("unsafe {{ std::ptr::copy({q}, {p}, {j}) }};");
            (text, each(move |w| w.reads(1 - k, j) && w.writes(k, j)))
        }
        16 => {
            let text = format!("unsafe {{ {p}.copy_from_nonoverlapping({q}, {j}) }};");
            (text, each(move |w| w.apart(j) && w.reads(1 - k, j) && w.writes(k, j)))
        }
        17 => {
            let text = "unsafe { std::ptr::swap(p, q) };".into();
            (text, each(|w| w.reads(0, 1) && w.reads(1, 1)))
        }
        18 => {
            let text = format!("x ^= unsafe {{ {p}.replace(({n}) as u8) }} as u32;");
            (text, each(move |w| reads(w) && w.reads(k, 1)))
        }
        19 => {
            let text = format!("unsafe {{ {p}.write_bytes(({n}) as u8, {j}) }};");
            (text, each(move |w| reads(w) && w.writes(k, j)))
        }
        20 => {
            let push = move |w: &mut World| {
                let there = reads(w) && w.len < SIZES[V];
                if there {
                    w.written[w.len] = true;
                    w.len += 1;
                }
                there
            };
            (format!("v.push(({n}) as u8);"), each(push))
        }
        21 => {
            let pop = |w: &mut World| {
                w.len -= 1;
                w.len > 0
            };
            ("v.pop();".into(), each(pop))
        }
        22 => {
            let n = i % 6 + 1;
            let set = move |w: &mut World| {
                w.len = n;
                w.written[..n].iter().all(|w| *w)
            };
            (format!("unsafe {{ v.set_len({n}) }};"), each(set))
        }
        23 => {
            let text = format!("unsafe {{ *a.get_unchecked_mut({i}) = ({n}) as u8 }};");
            (text, each(move |w| reads(w)))
        }
        24 | 25 => {
            let (yes, no) = (block(dice, depth + 1), block(dice, depth + 1));
            let same: Reads = Rc::new(|w| w.p[0].of == w.p[1].of);
            let (on, may): (_, Reads) = match i % 3 {
                0 => ("k", Rc::new(|_| true)),
                1 => ("x & 1 == 1", Rc::new(|_| true)),
                _ => ("p <= q", same),
            };
            let text = format!("if {on} {{ {} }} else {{ {} }}", yes.text, no.text);
            let either = move |all: Vec<World>| {
                all.iter().all(|w| may(w)).then_some(())?;
                let (mut one, two) = ((yes.does)(all.clone())?, (no.does)(all)?);
                one.extend(two);
                Some(one)
            };
            (text, Rc::new(either))
        }
        _ => {
            let body = block(dice, depth + 1);
            let text = format!("for _ in 0..2 {{ {} }}", body.text);
            (text, Rc::new(move |all| (body.does)((body.does)(all)?)))
        }
    };
    Stmt { text, does }
}

fn block(dice: &mut Dice, depth: usize) -> Stmt {
    let all: Vec<Stmt> = (0..=dice.roll(3)).map(|_| statement(dice, depth)).collect();
    let text = all.iter().map(|s| s.text.as_str()).collect::<Vec<_>>().join(" ");
    let does = move |worlds| all.iter().try_fold(worlds, |worlds, s| (s.does)(worlds));
    Stmt { text, does: Rc::new(does) }
}

/// The body of a program, and what goes wrong at the end of its twin.
fn program(dice: &mut Dice) -> (String, String) {
    let (mut worlds, mut body) = (vec![World::first()], String::new());
    let mut left = 4 + dice.roll(8);
    while left > 0 {
        let s = statement(dice, 0);
        let after = (s.does)(worlds.clone());
        let Some(after) = after.filter(|all| all.len() <= 16) else { continue };
        worlds = after;
        let _ = write!(body, "\n    {}", s.text);
        left -= 1;
    }
    let k = dice.roll(2);
    let p = ["p", "q"][k];
    let most = worlds.iter().map(|w| SIZES[w.p[k].of] - w.p[k].least).max().unwrap();
    let wrong = match dice.roll(4) {
        0 => format!("x ^= unsafe {{ *{p}.wrapping_add({most}) }} as u32;"),
        1 => format!("unsafe {{ {p}.wrapping_add({most}).write(1) }};"),
        2 => format!("{p} = unsafe {{ {p}.add({}) }};", most + 1),
        _ => format!("unsafe {{ std::ptr::write_bytes({p}, 0, {}) }};", most + 1),
    };
    (body, wrong)
}

#[test]
fn random_cursors_hold_what_the_verifier_says() {
    let Some(rustc) = rustc() else {
        return;
    };
    let (seed, cases, mut dice) = sweep(40);
    let (bodies, wrong): (Vec<_>, Vec<_>) = (0..cases).map(|_| program(&mut dice)).unzip();
    let function = |name: &str, body: &str| {
        format!(
            "#[allow(unused)]\npub fn {name}(mut x: u32, k: bool) -> [u32; {GIVES}] {{\n    \
             {FIRST}{body}\n    {LAST}\n}}\n"
        )
    };
    let twin = |i: usize| Some(format!("{}\n    {}", bodies[i], wrong[i]));
    hold_what_they_gave(
        &rustc,
        ("cursors", seed),
        HEAD,
        &bodies,
        GIVES,
        &mut dice,
        &function,
        &twin,
    );
}
