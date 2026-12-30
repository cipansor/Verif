//! Random formulas over every operation there is, on every input.
//!
//! What a formula means is computed here with Rust's own arithmetic. The answers of
//! [`prove`] and [`find_model`], the numbers [`evaluate`] gives, and the text for another
//! solver, read back by a small SMT-LIB reader, all have to agree with that.

mod smtlib;

use std::io::Write;
use std::process::{Command, Stdio};
use verif::smt::{self, Pred, Shift, Var, Verdict, evaluate, evaluate_pred, find_model, prove};
use verif::smtscript::Query;

/// A repeatable stream of numbers.
struct Random(u64);

impl Random {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) % n
    }

    fn pick<T: Copy>(&mut self, of: &[T]) -> T {
        of[self.below(of.len() as u64) as usize]
    }
}

/// What a width leaves of a number.
fn low(v: u128, w: u8) -> u128 {
    v & (u128::MAX >> (128 - w))
}

/// A number of a width as a signed one.
fn signed(v: u128, w: u8) -> i128 {
    (v << (128 - w)) as i128 >> (128 - w)
}

type Words = (&'static str, fn(Var, Var) -> Var, fn(u128, u128, u8) -> u128);
type Truths = (&'static str, fn(Var, Var) -> Pred, fn(u128, u128, u8) -> bool);

/// Of two signed numbers, with what a division by zero gives.
fn division(x: u128, y: u128, w: u8, by: fn(i128, i128) -> i128, zero: u128) -> u128 {
    if y == 0 { zero } else { by(signed(x, w), signed(y, w)) as u128 }
}

/// The operations on two words. Dividing by zero gives all ones and leaves the dividend.
/// Only as many of the bits count as the width has.
const WORDS: [Words; 10] = [
    ("add", smt::add, |x, y, _| x.wrapping_add(y)),
    ("sub", smt::sub, |x, y, _| x.wrapping_sub(y)),
    ("mul", smt::mul, |x, y, _| x.wrapping_mul(y)),
    ("and", smt::band, |x, y, _| x & y),
    ("or", smt::bor, |x, y, _| x | y),
    ("xor", smt::bxor, |x, y, _| x ^ y),
    ("udiv", smt::udiv, |x, y, _| x.checked_div(y).unwrap_or(u128::MAX)),
    ("urem", smt::urem, |x, y, _| x.checked_rem(y).unwrap_or(x)),
    ("sdiv", smt::sdiv, |x, y, w| division(x, y, w, i128::wrapping_div, u128::MAX)),
    ("srem", smt::srem, |x, y, w| division(x, y, w, i128::wrapping_rem, x)),
];

const COMPARISONS: [Truths; 7] = [
    ("eq", smt::eq, |x, y, _| x == y),
    ("ult", smt::ult, |x, y, _| x < y),
    ("ule", smt::ule, |x, y, _| x <= y),
    ("slt", smt::slt, |x, y, w| signed(x, w) < signed(y, w)),
    ("sle", smt::sle, |x, y, w| signed(x, w) <= signed(y, w)),
    ("sgt", smt::sgt, |x, y, w| signed(x, w) > signed(y, w)),
    ("sge", smt::sge, |x, y, w| signed(x, w) >= signed(y, w)),
];

/// With a number that may be larger than the word can be.
type Against = (&'static str, fn(Var, u128) -> Pred, fn(u128, u128) -> bool);
const AGAINST: [Against; 5] = [
    ("eq_const", smt::eq_const, |x, k| x == k),
    ("ult_const", smt::ult_const, |x, k| x < k),
    ("ule_const", smt::ule_const, |x, k| x <= k),
    ("ugt_const", smt::ugt_const, |x, k| x > k),
    ("uge_const", smt::uge_const, |x, k| x >= k),
];

const SHIFTS: [Shift; 3] = [Shift::Left, Shift::LogicalRight, Shift::ArithmeticRight];

fn shifted(op: Shift, x: u128, n: u128, w: u8) -> u128 {
    let far = n >= w.into();
    let n = n as u32;
    match op {
        Shift::ArithmeticRight if far => (signed(x, w) >> 127) as u128,
        _ if far => 0,
        Shift::Left => x << n,
        Shift::LogicalRight => x >> n,
        Shift::ArithmeticRight => (signed(x, w) >> n) as u128,
    }
}

type Connective = (&'static str, fn(Pred, Pred) -> Pred, fn(bool, bool) -> bool);
const CONNECTIVES: [Connective; 5] = [
    ("and", smt::and, |p, q| p & q),
    ("or", smt::or, |p, q| p | q),
    ("xor", smt::xor, |p, q| p ^ q),
    ("implies", smt::implies, |p, q| !p | q),
    ("iff", smt::iff, |p, q| p == q),
];

/// A term, and what it is for each input.
struct Word {
    term: Var,
    of: Vec<u128>,
}

struct Truth {
    term: Pred,
    of: Vec<bool>,
}

/// The inputs are a word of five bits and one of three.
const X: u8 = 5;
const Y: u8 = 3;
const INPUTS: u64 = 1 << (X + Y);

/// The width of a variable that an input is only a part of. A question about eight bits is
/// answered by trying all of them, and one about these is for the diagram and the solver.
const WIDE: u8 = 40;

/// An input that is made of a variable, the same as the variable where that has no more bits.
fn part_of(z: Var, w: u8) -> Var {
    smt::truncate(smt::bxor(z, smt::lshr(z, 20)), w)
}

/// [`part_of`] of a number.
fn part(z: u128, w: u8) -> u128 {
    low(z ^ z >> 20, w)
}

struct Maker {
    r: Random,
    x: Var,
    y: Var,
}

impl Maker {
    fn word(&mut self, w: u8, depth: u32) -> Word {
        let each = |f: &dyn Fn(usize) -> u128| (0..INPUTS as usize).map(|i| low(f(i), w)).collect();
        if depth == 0 || self.r.below(6) == 0 {
            return match self.r.below(3) {
                0 => {
                    let k = self.r.below(1 << w).into();
                    Word { term: smt::word(k, w), of: each(&|_| k) }
                }
                1 => Word { term: smt::truncate(self.x, w), of: each(&|i| i as u128 & 31) },
                _ => Word { term: smt::truncate(self.y, w), of: each(&|i| i as u128 >> X) },
            };
        }
        match self.r.below(9) {
            0..=3 => {
                let (_, term, value) = self.r.pick(&WORDS);
                let (a, b) = (self.word(w, depth - 1), self.word(w, depth - 1));
                Word { term: term(a.term, b.term), of: each(&|i| value(a.of[i], b.of[i], w)) }
            }
            4 => {
                // By a number that has a width of its own, or by a constant.
                let op = self.r.pick(&SHIFTS);
                let v = 1 + self.r.below(6) as u8;
                let (a, n) = (self.word(w, depth - 1), self.word(v, depth - 1));
                let of = each(&|i| shifted(op, a.of[i], n.of[i], w));
                Word { term: smt::shift_var(op, a.term, n.term), of }
            }
            5 => {
                let k = self.r.below(9) as u32;
                let op = self.r.pick(&SHIFTS);
                let a = self.word(w, depth - 1);
                let by = match op {
                    Shift::Left => smt::shl,
                    Shift::LogicalRight => smt::lshr,
                    Shift::ArithmeticRight => smt::ashr,
                };
                let of = each(&|i| shifted(op, a.of[i], k.into(), w));
                Word { term: by(a.term, k), of }
            }
            6 => {
                let v = 1 + self.r.below(7) as u8;
                let a = self.word(v, depth - 1);
                Word { term: smt::truncate(a.term, w), of: each(&|i| a.of[i]) }
            }
            7 => {
                let v = 1 + self.r.below(7) as u8;
                let a = self.word(v, depth - 1);
                Word {
                    term: smt::sign_extend(a.term, w),
                    of: each(&|i| signed(a.of[i], v) as u128),
                }
            }
            _ => {
                let p = self.truth(depth - 1);
                let (a, b) = (self.word(w, depth - 1), self.word(w, depth - 1));
                let of = each(&|i| if p.of[i] { a.of[i] } else { b.of[i] });
                Word { term: smt::ite(p.term, a.term, b.term), of }
            }
        }
    }

    fn truth(&mut self, depth: u32) -> Truth {
        let each = |f: &dyn Fn(usize) -> bool| (0..INPUTS as usize).map(f).collect();
        let w = 1 + self.r.below(6) as u8;
        let below = depth.saturating_sub(1);
        match self.r.below(if depth == 0 { 5 } else { 9 }) {
            0..=2 => {
                let (_, term, value) = self.r.pick(&COMPARISONS);
                let (a, b) = (self.word(w, below), self.word(w, below));
                Truth { term: term(a.term, b.term), of: each(&|i| value(a.of[i], b.of[i], w)) }
            }
            3 => {
                let (_, term, value) = self.r.pick(&AGAINST);
                let a = self.word(w, below);
                let k = self.r.below(1 << (w + 1)).into();
                Truth { term: term(a.term, k), of: each(&|i| value(a.of[i], k)) }
            }
            4 => {
                let a = self.word(w, below);
                let k = self.r.below(u64::from(w) + 1) as u32;
                match self.r.below(2) {
                    0 => Truth {
                        term: smt::bit_set(a.term, k),
                        of: each(&|i| a.of[i] >> k & 1 == 1),
                    },
                    _ => {
                        Truth { term: smt::negative(a.term), of: each(&|i| signed(a.of[i], w) < 0) }
                    }
                }
            }
            5 => {
                let a = self.truth(below);
                Truth { term: smt::not(a.term), of: each(&|i| !a.of[i]) }
            }
            _ => {
                let (_, term, value) = self.r.pick(&CONNECTIVES);
                let (a, b) = (self.truth(below), self.truth(below));
                Truth { term: term(a.term, b.term), of: each(&|i| value(a.of[i], b.of[i])) }
            }
        }
    }
}

fn input(i: u64) -> impl Fn(u32) -> Option<u128> {
    let i = u128::from(i);
    move |v| [Some(i & 31), Some(i >> X)].get(v as usize).copied().flatten()
}

fn sweep(seeds: std::ops::Range<u64>) {
    let (mut always, mut never) = (0, 0);
    for seed in seeds {
        smt::with_fresh(|| {
            let r = Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
            let wide = seed / 3 % 2 == 1;
            let vars = if wide { [WIDE; 2] } else { [X, Y] }.map(smt::var);
            let [x, y] = if wide { [part_of(vars[0], X), part_of(vars[1], Y)] } else { vars };
            let mut m = Maker { r, x, y };
            let depth = 2 + (seed % 3) as u32;
            let p = m.truth(depth);
            let text = Query::new(&vars, p.term).to_smtlib2();
            let shown = || format!("seed {seed}\n{text}");
            let exported = smtlib::read(&text);

            for i in 0..INPUTS {
                let want = p.of[i as usize];
                assert_eq!(evaluate_pred(p.term, input(i)), Some(want), "at {i} {}", shown());
                if (i + seed) % 8 != 0 {
                    continue;
                }
                // The text asserts the opposite of the goal.
                let named = |n: &str| match n {
                    "x0_5" | "x0_40" => u128::from(i) & 31,
                    "x1_3" | "x1_40" => u128::from(i) >> X,
                    _ => panic!("{n} is no variable of {}", shown()),
                };
                assert_eq!(exported.holds(&named), !want, "at {i} {}", shown());
            }
            let (all, none) = (!p.of.contains(&false), !p.of.contains(&true));
            always += usize::from(all);
            never += usize::from(none);
            let at = |c: smt::Cex| {
                let of = |v, w| part(c.value_of(v).unwrap_or(0), w);
                p.of[(of(0, X) | of(1, Y) << X) as usize]
            };
            match prove(p.term) {
                Verdict::Valid => assert!(all, "{}", shown()),
                Verdict::Unsat => assert!(none, "{}", shown()),
                Verdict::Counterexample(c) => assert!(!at(c), "{c} {}", shown()),
                Verdict::Unknown => panic!("no answer {}", shown()),
            }
            match find_model(p.term) {
                Verdict::Valid => assert!(all, "{}", shown()),
                Verdict::Unsat => assert!(none, "{}", shown()),
                Verdict::Counterexample(c) => assert!(at(c), "{c} {}", shown()),
                Verdict::Unknown => panic!("no answer {}", shown()),
            }
        });
    }
    assert!(always > 20 && never > 20, "{always} are always true and {never} never");
}

#[test]
fn every_formula_means_what_rust_computes_1() {
    sweep(0..2500);
}

#[test]
fn every_formula_means_what_rust_computes_2() {
    sweep(2500..5000);
}

#[test]
fn every_formula_means_what_rust_computes_3() {
    sweep(5000..7500);
}

/// At the widths programs use, on the numbers where something changes.
fn every_operation_is_rusts(w: u8) {
    let half = 1u128 << (w - 1);
    let all = low(u128::MAX, w);
    let mut edge = vec![0, 1, 2, 7, half - 1, half, half + 1, all];
    if w > 64 {
        // Where the lower half of a number ends, and one with no two halves the same.
        edge.extend([u64::MAX.into(), 1 << 64, low(0x0123_4567_89ab_cdef_fedc_ba98_7654_3210, w)]);
    }
    for &x in &edge {
        smt::with_fresh(|| {
            for &y in &edge {
                // As constants, and as inputs the engine has to reason about.
                let (a, b) = (smt::word(x, w), smt::word(y, w));
                let (p, q) = (smt::var_named(0, w), smt::var_named(1, w));
                let at = |i| Some([x, y][i as usize]);
                let given = smt::and(smt::eq(p, a), smt::eq(q, b));
                let same = |name: &str, folded: Var, term: Var, want: u128| {
                    assert_eq!(evaluate(folded, |_| None), Some(want), "{x} {name} {y} u{w}");
                    assert_eq!(evaluate(term, at), Some(want), "{x} {name} {y} u{w}");
                    let is = smt::eq_const(term, want);
                    assert!(smt::prove_implies(given, is).is_proved(), "{x} {name} {y} u{w}");
                };
                for (name, term, value) in WORDS {
                    same(name, term(a, b), term(p, q), low(value(x, y, w), w));
                }
                for op in SHIFTS {
                    let name = format!("{op:?}");
                    let want = low(shifted(op, x, y, w), w);
                    same(&name, smt::shift_var(op, a, b), smt::shift_var(op, p, q), want);
                }
                for (name, term, value) in COMPARISONS {
                    let want = value(x, y, w);
                    assert_eq!(term(a, b), smt::truth(want), "{x} {name} {y} u{w}");
                    let is = smt::iff(term(p, q), smt::truth(want));
                    assert!(smt::prove_implies(given, is).is_proved(), "{x} {name} {y} u{w}");
                }
            }
        });
    }
}

#[test]
fn every_operation_is_rusts_at_8_and_16_bits() {
    every_operation_is_rusts(8);
    every_operation_is_rusts(16);
}

#[test]
fn every_operation_is_rusts_at_32_bits() {
    every_operation_is_rusts(32);
}

#[test]
fn every_operation_is_rusts_at_64_bits() {
    every_operation_is_rusts(64);
}

#[test]
fn every_operation_is_rusts_at_65_bits() {
    every_operation_is_rusts(65);
}

#[test]
fn every_operation_is_rusts_at_128_bits() {
    every_operation_is_rusts(128);
}

/// Every bit of a constant is in the text, also those above the 64 that one node has.
#[test]
fn the_text_has_a_constant_of_any_width_whole() {
    for w in [1, 8, 63, 64, 65, 100, 127, 128] {
        for k in [0, 1, 1 << 63, 1 << 64, (1 << 64) + 1, 3 << 126, u128::MAX - 1, u128::MAX] {
            let k = low(k, w);
            let text = smt::with_fresh(|| {
                let x = smt::var(w);
                Query::new(&[x], smt::ule(x, smt::word(k, w))).to_smtlib2()
            });
            let script = smtlib::read(&text);
            let above = |x: u128| script.holds(&|_| x);
            assert!(!above(k), "{text}");
            assert_eq!(
                k.checked_add(1).is_some_and(|x| low(x, w) == x && above(x)),
                k != low(u128::MAX, w)
            );
        }
    }
}

/// Words that were made wider, which are computed with in fewer bits than they have.
#[test]
fn what_fits_in_fewer_bits_is_the_same_in_more() {
    type Both = (fn(Var, Var) -> Var, fn(u128, u128) -> u128);
    let sums: [Both; 5] = [
        (|x, _| x, |x, _| x),
        (smt::add, |x, y| x + y),
        (smt::sub, |x, y| x.wrapping_sub(y)),
        (
            |x, y| smt::add(smt::udiv(x, smt::word(3, 128)), smt::urem(y, x)),
            |x, y| x / 3 + y.checked_rem(x).unwrap_or(y),
        ),
        (|x, y| smt::lshr(smt::bxor(x, y), 60), |x, y| (x ^ y) >> 60),
    ];
    const EDGE: [u64; 7] = [0, 1, 2, 3, u32::MAX as u64, 1 << 63, u64::MAX];
    let inputs = EDGE.into_iter().flat_map(|x| {
        EDGE.into_iter()
            .flat_map(move |y| [[x, y, 0], [x, y, 7], [x, y, 1 << 40], [x, y, u64::MAX]])
    });
    for (term, sum) in sums {
        smt::with_fresh(|| {
            let v = [0, 1, 2].map(|i| smt::truncate(smt::var_named(i, 64), 128));
            let (x, z) = (term(v[0], v[1]), v[2]);
            for (name, term, value) in WORDS {
                let both = [term(x, z), term(z, x)];
                for input in inputs.clone() {
                    let at = |i| Some(input[i as usize].into());
                    let [a, b, c] = input.map(u128::from);
                    let want = [value(sum(a, b), c, 128), value(c, sum(a, b), 128)];
                    let got = both.map(|t| evaluate(t, at));
                    assert_eq!(got, want.map(Some), "{name} of {input:?}");
                }
            }
        });
    }
}

/// A product and a quotient by a number are not computed as those by an input are.
#[test]
fn a_product_by_a_number_is_a_product() {
    for c in [0, 1, 2, 3, 5, 7, 10, 15, 17, 100, 127, 128, 129, 170, 254, 255] {
        smt::with_fresh(|| {
            let (x, y, k) = (smt::var(8), smt::var(8), smt::word(c, 8));
            let is_k = smt::eq(y, k);
            for op in [smt::mul, smt::udiv, smt::urem, smt::sdiv, smt::srem] {
                let same = smt::eq(op(x, k), op(x, y));
                assert!(smt::prove_implies(is_k, same).is_proved(), "{c}");
            }
        });
    }
}

#[test]
fn a_mistake_in_the_widths_is_refused() {
    smt::with_fresh(|| {
        let (x, y, p) = (smt::var(8), smt::var(2), smt::truth(true));
        let mixed = [
            smt::eq(x, y),
            smt::ult(x, y),
            smt::eq(smt::add(x, y), x),
            smt::eq(smt::udiv(x, y), x),
            smt::eq(smt::sdiv(x, y), x),
            smt::eq(smt::sdiv(x, smt::word(2, 4)), x),
            smt::eq(smt::ite(p, x, y), x),
            smt::ult(smt::word(300, 8), x),
            smt::ult_const(smt::add(x, y), 1000),
            smt::bit_set(smt::add(x, y), 9),
        ];
        for m in mixed {
            assert_eq!(prove(m), Verdict::Unknown);
            assert_eq!(find_model(m), Verdict::Unknown);
            let text = Query::new(&[x, y], m).to_smtlib2();
            assert_eq!(text, "; refused: the formula is ill-formed\n");
        }
        let fine = smt::ule(smt::truncate(x, 2), smt::word(3, 2));
        assert_eq!(prove(fine), Verdict::Valid);
    });
}

#[test]
fn the_text_is_as_long_as_the_formula_is_large() {
    let text = smt::with_fresh(|| {
        let x = smt::var(16);
        let t = (0..300).fold(x, |t, i| smt::add(smt::mul(t, t), smt::word(i, 16)));
        Query::new(&[x], smt::eq(t, x)).to_smtlib2()
    });
    assert!(text.len() < 60_000, "{}", text.len());
    let exported = smtlib::read(&text);
    let grown = (0..300u16).fold(3u16, |t, i| t.wrapping_mul(t).wrapping_add(i));
    assert_eq!(exported.holds(&|_| 3), grown != 3);
}

#[test]
fn the_text_declares_what_it_uses() {
    smt::with_fresh(|| {
        let (x, y, z) = (smt::var(8), smt::var(8), smt::var(8));
        let (vars, known) = ([z], [smt::eq(y, z), smt::slt(z, x)]);
        let text = Query::new(&vars, smt::ult(x, y)).assuming(&known).to_smtlib2();
        let declared: Vec<&str> = text.lines().filter(|l| l.starts_with("(declare")).collect();
        let names: Vec<&str> = declared.iter().map(|l| l.split(' ').nth(1).unwrap()).collect();
        assert_eq!(names, ["x2_8", "x0_8", "x1_8"]);
        assert_eq!(text.matches("(assert ").count(), 3);
        // Both assumptions and not the goal: z = y, z < x with a sign, and not x < y.
        let exported = smtlib::read(&text);
        let at = |x, y, z| {
            exported.holds(&|n: &str| match n {
                "x0_8" => x,
                "x1_8" => y,
                _ => z,
            })
        };
        assert!(at(9, 5, 5) && !at(9, 5, 4) && !at(3, 5, 5) && !at(200, 5, 5));
        assert!(!at(3, 200, 200) && at(250, 200, 200));
    });
}

#[test]
fn a_formula_that_is_gone_is_not_written() {
    let gone = smt::with_fresh(|| smt::ult(smt::var(8), smt::var(8)));
    smt::with_fresh(|| {
        let _ = smt::ult(smt::var(8), smt::var(8));
        let text = Query::new(&[], gone).to_smtlib2();
        assert_eq!(text, "; refused: the formula is from another arena\n");
        let text = Query::new(&[], smt::truth(true)).assuming(&[gone]).to_smtlib2();
        assert_eq!(text, "; refused: the formula is from another arena\n");
    });
}

/// The engine and z3 on the same text, for formulas too large to try every input of.
///
/// It needs Python with the `z3-solver` package, which `scripts/gate.sh z3` sees to.
#[test]
#[ignore = "needs z3"]
fn z3_gives_the_same_answers() {
    let mut texts = Vec::new();
    let mut ours = Vec::new();
    let mut undecided = 0;
    for seed in 0..3000u64 {
        smt::with_fresh(|| {
            let mut r = Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
            let w = r.pick(&[8, 12, 16, 32, 64, 100, 128]);
            let vars = [smt::var(w), smt::var(w), smt::var(w)];
            let p = large(&mut r, &vars, 3);
            match prove(p) {
                Verdict::Unknown => undecided += 1,
                v => {
                    texts.push(Query::new(&vars, p).to_smtlib2());
                    ours.push(v.is_proved());
                }
            }
        });
    }
    let script = "import sys, z3\n\
                  for text in sys.stdin.read().split('\\0'):\n    \
                  s = z3.Solver(); s.set('timeout', 20000)\n    \
                  s.add(z3.parse_smt2_string(text)); print(s.check())\n";
    let mut z3 = Command::new("python3")
        .args(["-c", script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("python3 runs");
    z3.stdin.take().unwrap().write_all(texts.join("\0").as_bytes()).unwrap();
    let out = z3.wait_with_output().unwrap();
    let answers = String::from_utf8(out.stdout).unwrap();
    let answers: Vec<&str> = answers.lines().collect();
    assert!(
        out.status.success() && answers.len() == texts.len(),
        "z3 refused text {}",
        answers.len()
    );
    // The text asserts the opposite, so nothing satisfies it when the formula is proved.
    let wrong = |i: &usize| answers[*i] == if ours[*i] { "sat" } else { "unsat" };
    if let Some(i) = (0..texts.len()).find(wrong) {
        panic!("proved: {}, z3: {}\n{}", ours[i], answers[i], texts[i]);
    }
    let proved = ours.iter().filter(|p| **p).count();
    println!("{} formulas, {proved} proved, {undecided} undecided", texts.len());
    assert!(proved > 200 && texts.len() - proved > 200 && undecided < 600);
}

/// A formula over words of 8 to 128 bits. Half of them say that a term is equal to one that
/// is another way to write it, or almost.
fn large(r: &mut Random, vars: &[Var; 3], depth: u32) -> Pred {
    if r.below(2) == 0 {
        let (_, compare, _) = r.pick(&COMPARISONS);
        let (_, connect, _) = r.pick(&CONNECTIVES);
        let p = compare(large_word(r, vars, depth), large_word(r, vars, depth));
        return connect(p, compare(large_word(r, vars, 1), large_word(r, vars, 1)));
    }
    let w = smt::bits(vars[0]);
    let (a, b, c) =
        (large_word(r, vars, 1), large_word(r, vars, 1), large_word(r, vars, depth - 1));
    let one = smt::word(1, w);
    let zero = smt::word(0, w);
    let p = smt::ult(a, b);
    let (x, y) = r.pick(&[
        (smt::add(a, smt::add(b, c)), smt::add(smt::add(c, a), b)),
        (smt::sub(a, b), smt::add(a, smt::add(smt::bxor(b, smt::all_ones(w)), one))),
        (smt::add(a, b), smt::add(smt::bxor(a, b), smt::shl(smt::band(a, b), 1))),
        (smt::mul(a, smt::word(6, w)), smt::add(smt::shl(a, 2), smt::shl(a, 1))),
        (smt::band(a, smt::bor(b, c)), smt::bor(smt::band(a, b), smt::band(a, c))),
        (smt::ite(p, a, b), smt::ite(smt::ule(b, a), b, a)),
        (smt::lshr(smt::lshr(a, 2), 3), smt::lshr(a, 5)),
        (smt::ashr(a, u32::from(w) - 1), smt::ite(smt::slt(a, zero), smt::all_ones(w), zero)),
        (smt::udiv(a, smt::word(4, w)), smt::lshr(a, 2)),
        (smt::urem(a, smt::word(8, w)), smt::band(a, smt::word(7, w))),
        (smt::truncate(smt::sign_extend(smt::truncate(a, 7), w), 7), smt::truncate(a, 7)),
    ]);
    // One that is off by one, or that forgets a term.
    match r.below(4) {
        0 => smt::eq(x, smt::add(y, one)),
        1 => smt::eq(x, smt::sub(y, smt::band(c, one))),
        _ => smt::eq(x, y),
    }
}

fn large_word(r: &mut Random, vars: &[Var; 3], depth: u32) -> Var {
    let w = smt::bits(vars[0]);
    if depth == 0 || r.below(5) == 0 {
        return match r.below(4) {
            0 => smt::word(low(u128::from(r.below(1 << 20)).wrapping_sub(1 << 19), w), w),
            _ => r.pick(vars),
        };
    }
    let (a, k) = (large_word(r, vars, depth - 1), r.below(u64::from(w) + 2) as u32);
    match r.below(7) {
        0 => smt::shl(a, k),
        1 => smt::lshr(a, k),
        2 => smt::ashr(a, k),
        3 => smt::sign_extend(smt::truncate(a, 1 + r.below(7) as u8), w),
        4 => {
            let p = smt::sle(large_word(r, vars, depth - 1), a);
            smt::ite(p, a, large_word(r, vars, depth - 1))
        }
        // What is cheap at every width. The products and quotients are above, by a number.
        n => {
            let (_, op, _) = WORDS[[0, 1, 3, 4, 5][(n as usize + k as usize) % 5]];
            op(a, large_word(r, vars, depth - 1))
        }
    }
}
