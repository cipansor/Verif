//! Loops nobody chose, and how many steps they take, against the machine that runs them.
//!
//! Each program has a few loops, one in another or one after another, some with an end that
//! depends on what is in the slice, and calls of functions with loops of their own. It is run
//! on a few inputs with a counter in each loop and each function, so it is known how many
//! steps there were. A bound that one of the runs is over must never be verified, whatever the
//! verifier guessed about the loops, and what a run took must not be refuted for its input.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{Dice, SPEC, agrees, compile_and_run, rustc, sweep};
use std::fmt::Write;

/// The functions that the programs call. `TICK` is a step when it is run, and nothing when it
/// is checked.
const HELPERS: &str = "
fn once(s: &[u8]) -> usize { TICK let mut t = 0; for x in s { t ^= *x as usize; TICK } t }
fn down(n: usize) -> usize { TICK let mut n = n; while n > 0 { n -= 1; TICK } n }
fn bits(n: usize) -> usize { TICK let mut n = n; while n > 0 { n /= 2; TICK } n }
fn flat(n: usize) -> usize { TICK n & 3 }
fn deep(n: usize) -> usize { TICK if n == 0 { 0 } else { deep(n - 1) } }
struct Heavy(u8);
impl Drop for Heavy { fn drop(&mut self) { TICK self.0 = 0; } }
";

struct Writer<'d> {
    dice: &'d mut Dice,
    /// How many variables there are, each with a number of its own.
    names: usize,
    text: String,
}

impl Writer<'_> {
    fn line(&mut self, deep: usize, text: &str) {
        let _ = writeln!(self.text, "{}{text}", "    ".repeat(deep));
    }

    fn name(&mut self, of: char) -> String {
        self.names += 1;
        format!("{of}{}", self.names)
    }

    /// Something that ends a loop early, or skips the rest of a round.
    fn leave(&mut self, deep: usize) {
        let of = self.dice.pick(&["t & 3 == 1", "s.len() > 3", "n == 5", "t % 5 == 4"]);
        let what = self.dice.pick(&["TICK continue;", "break;", "TICK continue;"]);
        self.line(deep, &format!("if {of} {{ {what} }}"));
    }

    /// The inside of a loop. What it `moves` comes first, so that no round is without it.
    fn body(&mut self, deep: usize, moves: &str, uses: &str) {
        if !moves.is_empty() {
            self.line(deep, moves);
        }
        self.line(deep, uses);
        if self.dice.roll(4) == 0 {
            self.leave(deep);
        }
        if deep < 4 && self.dice.roll(3) == 0 {
            self.piece(deep);
        }
        self.line(deep, "TICK");
    }

    fn piece(&mut self, deep: usize) {
        let i = self.name('i');
        let (head, moves, uses) = match self.dice.roll(16) {
            0 | 1 => (format!("for {i} in s {{"), String::new(), format!("t ^= *{i} as usize;")),
            2 | 3 => (format!("for {i} in 0..n {{"), String::new(), format!("t ^= {i};")),
            4 => {
                self.line(deep, &format!("let mut {i} = 0;"));
                let by = self.dice.pick(&["1", "1", "2"]);
                (format!("while {i} < s.len() {{"), format!("{i} += {by};"), "t ^= 1;".into())
            }
            5 => {
                self.line(deep, &format!("let mut {i} = n;"));
                let how = self.dice.pick(&["/= 2", "-= 1", ">>= 1"]);
                (format!("while {i} > 0 {{"), format!("{i} {how};"), "t ^= 2;".into())
            }
            6 => {
                // Which of the two moves depends on what is there.
                let j = self.name('j');
                self.line(deep, &format!("let (mut {i}, mut {j}) = (0, s.len());"));
                let moves = format!("if s[{i}] > 1 {{ {i} += 1; }} else {{ {j} -= 1; }}");
                (format!("while {i} < {j} {{"), moves, "t ^= 1;".into())
            }
            7 => {
                self.line(deep, &format!("let mut {i} = vec![1u8];"));
                self.line(deep, &format!("for x in s {{ {i}.push(*x); TICK }}"));
                let uses = "t ^= x as usize;".into();
                (format!("while let Some(x) = {i}.pop() {{"), String::new(), uses)
            }
            8 => {
                // Back to the start, but only so often.
                let j = self.name('j');
                self.line(deep, &format!("let (mut {i}, mut {j}) = (0, 0);"));
                let uses = format!("if {i} == n && {j} < 2 {{ {j} += 1; {i} = 0; }}");
                (format!("while {i} < n {{"), format!("{i} += 1;"), uses)
            }
            9 => {
                self.line(deep, &format!("let {i} = Heavy(t as u8);"));
                self.line(deep, &format!("if {i}.0 == 1 {{ t ^= 1; }}"));
                return;
            }
            10..=12 => {
                // Each item that a closure is asked about is one step, and the call is one.
                let items = self.dice.pick(&[
                    "filter(|x| { TICK TICK **x > 1 })",
                    "filter(|x| { TICK TICK **x > 1 }).skip(1)",
                    "filter_map(|x| { TICK TICK if *x == 0 { None } else { Some(x) } })",
                    "map(|x| { TICK TICK x }).step_by(3)",
                    "rev().filter(|x| { TICK TICK **x == 1 })",
                ]);
                self.line(deep, &format!("let mut {i} = s.iter().{items};"));
                for _ in 0..1 + self.dice.roll(3) {
                    let end = self.dice.pick(&["next()", "next()", "nth(1)", "by_ref().last()"]);
                    let uses = "map_or(0, |x| { TICK *x as usize + n })";
                    self.line(deep, &format!("t ^= {i}.{end}.{uses};"));
                }
                return;
            }
            _ => {
                let call = self.dice.pick(&[
                    "once(s)",
                    "down(n)",
                    "bits(n)",
                    "flat(t)",
                    "deep(n)",
                    "down(t & 7)",
                    "once(s)",
                ]);
                self.line(deep, &format!("t ^= {call};"));
                return;
            }
        };
        self.line(deep, &head);
        self.body(deep + 1, &moves, &uses);
        self.line(deep, "}");
    }
}

fn program(dice: &mut Dice) -> String {
    let mut w = Writer { dice, names: 0, text: String::new() };
    w.line(1, "let mut t = 0usize;");
    (0..1 + w.dice.roll(2)).for_each(|_| w.piece(1));
    w.line(1, "t");
    w.text
}

/// The arguments of one run.
struct Input {
    s: Vec<u8>,
    n: usize,
}

impl Input {
    fn is(&self) -> String {
        let each = self.s.iter().enumerate().map(|(i, x)| format!(" && s[{i}] == {x}"));
        format!("s.len() == {} && n == {}{}", self.s.len(), self.n, each.collect::<String>())
    }
}

/// A bound: so many for each element, for each of `n`, and besides.
#[derive(Clone, Copy)]
struct Bound(usize, usize, usize);

impl Bound {
    fn of(self, x: &Input) -> usize {
        self.0 * x.s.len() + self.1 * x.n + self.2
    }

    fn text(self) -> String {
        format!("{} * s.len() + {} * n + {}", self.0, self.1, self.2)
    }
}

#[test]
fn random_loops_take_as_long_as_the_verifier_says() {
    let Some(rustc) = rustc() else {
        eprintln!("skipped: no compiler");
        return;
    };
    let (seed, cases, mut dice) = sweep(12);
    let mut inputs = Vec::new();
    for len in [0, 1, 2, 3, 4, 6, 13, 40] {
        for n in [0, 1, 5, 6, 17, 40] {
            let small = 1 + dice.roll(5);
            inputs.push(Input { s: (0..len).map(|_| dice.roll(small) as u8).collect(), n });
        }
    }
    let bodies: Vec<String> = (0..cases).map(|_| program(&mut dice)).collect();
    let function = |name: &str, i: usize, tick: &str| {
        let text = format!("pub fn {name}(s: &[u8], n: usize) -> usize {{\n{}}}\n", bodies[i]);
        text.replace("TICK", tick)
    };

    let dir = std::env::temp_dir().join(format!("verif-rounds-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let counter = "use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
static STEPS: AtomicUsize = AtomicUsize::new(0);
fn tick() { STEPS.fetch_add(1, Relaxed); }
";
    let head = format!("{counter}{}", HELPERS.replace("TICK", "tick();"));
    let programs: Vec<String> =
        (0..bodies.len()).map(|i| function(&format!("f{i}"), i, "tick();")).collect();
    let rows = compile_and_run(&rustc, &dir, &head, &programs, |i| {
        let each = inputs.iter().map(|Input { s, n }| {
            format!("STEPS.store(0, Relaxed); f{i}(&{s:?}, {n}); print!(\"{{}} \", STEPS.load(Relaxed));\n")
        });
        each.collect()
    });
    assert_eq!(rows.len(), bodies.len(), "some do not compile");

    let mut text = format!("{SPEC}{}", HELPERS.replace("TICK", ""));
    let mut wanted: Vec<(String, usize, bool)> = Vec::new();
    let mut add = |name: String, i: usize, may: bool, clauses: &[String]| {
        clauses.iter().for_each(|c| text += &format!("/// {c}\n"));
        text += &function(&name, i, "");
        wanted.push((name, i, may));
    };
    for (&i, row) in &rows {
        let took: Vec<usize> = row.split_whitespace().map(|n| n.parse().unwrap()).collect();
        // Small enough to go round one by one.
        let at = 6 + (i * 5 + seed as usize) % 20;
        let is = format!("requires: {}", inputs[at].is());
        let ensures = |n: usize| format!("ensures: steps() <= {n}");
        add(format!("good{i}"), i, true, &[is.clone(), ensures(took[at])]);
        if took[at] > 0 {
            add(format!("bad{i}"), i, false, &[is, ensures(took[at] - 1)]);
        }
        // For every input. One that no run is over can hold or not, so only the others tell.
        for k in 0..6 {
            let bound = Bound(dice.roll(5), dice.roll(5), dice.roll(12));
            if inputs.iter().zip(&took).any(|(x, t)| *t > bound.of(x)) {
                add(format!("over{i}_{k}"), i, false, &[format!("steps: {}", bound.text())]);
            }
        }
    }
    agrees(&dir, &text, &wanted, |i| format!("{}\nrust: {}", bodies[i], rows[&i]));
}
