//! Every way to put two operations together, for every input.
//!
//! A rule looks at an operation and at what its operands are made of, so what it gets
//! wrong it gets wrong here.

use super::{BINARY, width_of};
use crate::smt::arena::Terms;
use crate::smt::semantics::apply;
use crate::smt::term::{FIRST, Id, Op};

/// An arena, with what each of its terms is for every input `x`, `y`.
struct Known {
    terms: Box<Terms>,
    w: u8,
    of: Vec<Vec<u64>>,
}

impl Known {
    fn new(w: u8) -> Known {
        let mut terms = Box::new(Terms::new());
        terms.reset(1);
        Known { terms, w, of: vec![Vec::new(); FIRST as usize] }
    }

    fn inputs(&self) -> usize {
        1 << (2 * self.w)
    }

    /// The table of a term, from those of its operands.
    fn table(&mut self, id: Id) -> &[u64] {
        assert!(id >= FIRST, "no term");
        while self.of.len() <= id as usize {
            let n = self.terms.node(self.of.len() as Id);
            let of = |x: u32, i: usize| self.of.get(x as usize).map_or(0, |t| t[i]);
            let row = |i: usize| match n.op {
                Op::Var => (i >> (n.a * u32::from(self.w))) as u64 & ((1 << self.w) - 1),
                Op::Const => u64::from(n.a),
                _ => {
                    let w = self.terms.width(n.a);
                    let (y, z) = match n.op.arity() {
                        1 => (0, 0),
                        2 => (of(n.b, i), 0),
                        _ => (of(n.b, i), of(n.c, i)),
                    };
                    apply(n.op, of(n.a, i), y, z, w, n.width).unwrap()
                }
            };
            let table = (0..self.inputs()).map(row).collect();
            self.of.push(table);
        }
        &self.of[id as usize]
    }

    /// Make an operation and compare it with what it means.
    fn check(&mut self, op: Op, width: u8, [a, b, c]: [Id; 3]) -> Id {
        let made = self.terms.operation(op, width, a, b, c);
        assert_eq!(self.terms.width(made), width, "{op:?} of {a} {b} {c}");
        let w = self.terms.width(a);
        let of = [a, b, c].map(|x| if x >= FIRST { self.table(x).to_vec() } else { Vec::new() });
        let at = |k: usize, i: usize| of[k].get(i).copied().unwrap_or(0);
        let want: Vec<u64> = (0..self.inputs())
            .map(|i| apply(op, at(0, i), at(1, i), at(2, i), w, width).unwrap())
            .collect();
        let parts = [a, b, c].map(|x| self.terms.node(x));
        assert_eq!(self.table(made), want, "{op:?} of {parts:?}");
        made
    }

    fn leaves(&mut self) -> Vec<Id> {
        let w = self.w;
        let mut out = vec![self.terms.variable(0, w), self.terms.variable(1, w)];
        out.extend((0..1 << w).map(|v| self.terms.number(v, w)));
        out
    }

    /// Every operation on two of some terms of one width.
    fn all_of(&mut self, xs: &[Id], ys: &[Id]) -> Vec<Id> {
        let w = self.terms.width(xs[0]);
        let mut out = Vec::new();
        for op in BINARY {
            for &x in xs {
                out.extend(ys.iter().map(|&y| self.check(op, width_of(op, w), [x, y, 0])));
            }
        }
        out.extend(xs.iter().map(|&x| self.check(Op::Not, w, [x, 0, 0])));
        out.sort_unstable();
        out.dedup();
        out
    }

    fn of_width(&self, of: &[Id], w: u8) -> Vec<Id> {
        of.iter().copied().filter(|&x| self.terms.width(x) == w).collect()
    }
}

#[test]
fn two_operations_mean_what_they_say() {
    for w in 1..=2 {
        let mut k = Known::new(w);
        let leaves = k.leaves();
        let mut once = k.all_of(&leaves, &leaves);
        once.extend(&leaves);
        let words = k.of_width(&once, w);
        k.all_of(&words, &words);
        let truths = k.of_width(&once, 1);
        k.all_of(&truths, &truths);
    }
    // At three bits the bounds of a signed and an unsigned number are apart from the
    // values next to them.
    let mut k = Known::new(3);
    let leaves = k.leaves();
    let once = k.all_of(&leaves, &leaves);
    let words = k.of_width(&once, 3);
    k.all_of(&words, &leaves);
    k.all_of(&leaves, &words);
}

#[test]
fn a_choice_means_what_it_says() {
    for w in 1..=2 {
        let mut k = Known::new(w);
        let leaves = k.leaves();
        let mut once = k.all_of(&leaves, &leaves);
        once.extend(&leaves);
        let truths: Vec<Id> = k.of_width(&once, 1).into_iter().step_by(3).collect();
        let words: Vec<Id> = k.of_width(&once, w).into_iter().step_by(3).collect();
        let mut chosen = Vec::new();
        for &p in &truths {
            for (i, &t) in words.iter().enumerate() {
                for &e in words.iter().skip(i % 3).step_by(3).chain(&leaves) {
                    chosen.push(k.check(Op::Ite, w, [p, t, e]));
                }
            }
        }
        // And what is done with one: a comparison of a choice between numbers is a choice
        // between truths.
        chosen.sort_unstable();
        chosen.dedup();
        let some: Vec<Id> = chosen.iter().copied().step_by(7).collect();
        k.all_of(&some, &leaves);
        k.all_of(&leaves, &some);
        for &p in &truths {
            for &t in some.iter().step_by(5) {
                k.check(Op::Ite, w, [p, t, leaves[0]]);
                k.check(Op::Ite, w, [p, leaves[1], t]);
            }
        }
    }
}

#[test]
fn a_change_of_width_means_what_it_says() {
    for w in 1..=2 {
        let mut k = Known::new(w);
        let leaves = k.leaves();
        let resized = |k: &mut Known, of: &[Id]| {
            let mut out = Vec::new();
            for &x in of {
                for to in 1..=5 {
                    let from = k.terms.width(x);
                    out.push(k.check(Op::Resize, to, [x, 0, 0]));
                    if to >= from {
                        out.push(k.check(Op::Extend, to, [x, 0, 0]));
                    }
                }
            }
            out.sort_unstable();
            out.dedup();
            out
        };
        let once = resized(&mut k, &leaves);
        let twice = resized(&mut k, &once);
        resized(&mut k, &twice);
        // Compared and computed with at each width: with each other, and with numbers that
        // the narrower one can and cannot be.
        for to in 1..=5 {
            let mut some = k.of_width(&twice, to);
            some.extend((0..1 << to).map(|v| k.terms.number(v, to)));
            some.dedup();
            k.all_of(&some, &some);
        }
    }
}

/// What a constant and the operand of a wide operator are is computed in 64 bits.
#[test]
fn the_widest_words_fold_as_rust_computes() {
    let mut t = Box::new(Terms::new());
    t.reset(1);
    let edge = [0, 1, 2, 3, 63, 64, 65, u64::MAX, u64::MAX - 1, 1 << 63, (1 << 63) - 1, 1 << 32];
    for x in edge {
        let a = t.number(x, 64);
        for (op, want) in [(Op::Not, !x), (Op::Resize, x), (Op::Extend, x)] {
            let made = t.operation(op, 64, a, 0, 0);
            assert_eq!(t.value(made), Some(want), "{op:?} {x}");
        }
        for y in edge {
            let (a, b) = (a, t.number(y, 64));
            let (i, j) = (x as i64, y as i64);
            let by = u32::try_from(y).unwrap_or(u32::MAX);
            let want = [
                (Op::Add, x.wrapping_add(y)),
                (Op::Sub, x.wrapping_sub(y)),
                (Op::Mul, x.wrapping_mul(y)),
                (Op::UDiv, x.checked_div(y).unwrap_or(u64::MAX)),
                (Op::URem, x.checked_rem(y).unwrap_or(x)),
                (Op::Shl, x.checked_shl(by).unwrap_or(0)),
                (Op::LShr, x.checked_shr(by).unwrap_or(0)),
                (Op::AShr, i.checked_shr(by).unwrap_or(i >> 63) as u64),
                (Op::Ult, u64::from(x < y)),
                (Op::Slt, u64::from(i < j)),
            ];
            for (op, want) in want {
                let made = t.binary(op, a, b);
                assert_eq!(t.value(made), Some(want), "{x} {op:?} {y}");
            }
        }
    }
}
