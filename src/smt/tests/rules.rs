//! Every way to put two operations together, for every input.
//!
//! A rule looks at an operation and at what its operands are made of, so what it gets
//! wrong it gets wrong here.

use super::{BINARY, width_of};
use crate::smt::arena::Terms;
use crate::smt::build::LOOK;
use crate::smt::semantics::apply;
use crate::smt::term::{FIRST, Id, Op};

/// An arena, with what each of its terms is for every input `x`, `y`.
struct Known {
    terms: Box<Terms>,
    w: u8,
    of: Vec<Vec<u128>>,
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
    fn table(&mut self, id: Id) -> &[u128] {
        assert!(id >= FIRST, "no term");
        while self.of.len() <= id as usize {
            let n = self.terms.node(self.of.len() as Id);
            let of = |x: u32, i: usize| self.of.get(x as usize).map_or(0, |t| t[i]);
            let row = |i: usize| match n.op {
                Op::Var => (i >> (n.a * u32::from(self.w))) as u128 & ((1 << self.w) - 1),
                Op::Const => u128::from(n.a),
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
        let want: Vec<u128> = (0..self.inputs())
            .map(|i| apply(op, at(0, i), at(1, i), at(2, i), w, width).unwrap())
            .collect();
        let parts = [a, b, c].map(|x| self.terms.node(x));
        assert_eq!(self.table(made), want, "{op:?} of {parts:?}");
        let longest = want.iter().map(|v| 128 - v.leading_zeros()).max().unwrap_or(0);
        let length = u32::from(self.terms.length(made, LOOK));
        assert!(longest <= length, "{op:?} of {parts:?} has {longest} bits, and not {length}");
        #[cfg(feature = "std")]
        {
            let (least, most) = self.terms.room(made);
            let is_in = |v: &u128| (least..=most).contains(v);
            assert!(want.iter().all(is_in), "{op:?} of {parts:?} is not in {least}..={most}");
        }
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

/// `if p { 0 } else if q { 1 } else { 2 } == 1`, with the numbers on either side, and more of
/// them than are looked through.
#[test]
fn a_question_about_one_of_a_few_numbers_means_what_it_says() {
    let mut k = Known::new(2);
    let leaves = k.leaves();
    let (x, y) = (leaves[0], leaves[1]);
    let numbers = &leaves[2..];
    let mut conditions = Vec::new();
    for (op, a, b) in [(Op::Eq, x, numbers[0]), (Op::Ult, x, y), (Op::Eq, y, numbers[1])] {
        let p = k.check(op, 1, [a, b, 0]);
        conditions.extend([p, k.check(Op::Not, 1, [p, 0, 0])]);
    }
    let mut chains: Vec<Id> = numbers.to_vec();
    for depth in 1..=6 {
        let mut next = Vec::new();
        for (i, &rest) in chains.iter().enumerate() {
            for (j, &p) in conditions.iter().enumerate() {
                let number = numbers[(i + j) % numbers.len()];
                let of = if (i + j / 2) % 2 == 0 { [p, number, rest] } else { [p, rest, number] };
                next.push(k.check(Op::Ite, 2, of));
            }
        }
        next.sort_unstable();
        next.dedup();
        for &chain in &next {
            for &number in numbers {
                let is = k.check(Op::Eq, 1, [chain, number, 0]);
                k.check(Op::Ult, 1, [chain, number, 0]);
                // The numbers are gone from the question. Where the chain is short, it is one
                // about the conditions.
                if depth <= 3 {
                    let n = k.terms.node(is);
                    assert!(n.op != Op::Eq || n.a != chain && n.b != chain, "{n:?}");
                }
            }
        }
        chains = next.into_iter().step_by(1 + 4 * usize::from(depth > 1)).collect();
    }
}

/// What a chain of conditions says about one more: `p && q && (!p || r)`.
#[test]
fn chains_of_conditions_mean_what_they_say() {
    let mut k = Known::new(2);
    let leaves = k.leaves();
    let (x, y) = (leaves[0], leaves[1]);
    let mut some = Vec::new();
    for (op, a, b) in [(Op::Eq, x, leaves[3]), (Op::Ult, x, y), (Op::Eq, y, leaves[2])] {
        let p = k.check(op, 1, [a, b, 0]);
        some.extend([p, k.check(Op::Not, 1, [p, 0, 0])]);
    }
    for (op, other) in [(Op::And, Op::Or), (Op::Or, Op::And)] {
        let (mut chains, mut parts) = (Vec::new(), Vec::new());
        for &p in &some {
            for &q in &some {
                chains.push(k.check(op, 1, [p, q, 0]));
                parts.push(k.check(other, 1, [p, q, 0]));
            }
        }
        for &part in &parts.clone() {
            parts.extend(some.iter().map(|&p| k.check(other, 1, [part, p, 0])));
        }
        parts.sort_unstable();
        parts.dedup();
        for &chain in chains.iter().chain(&some) {
            for &part in &parts {
                k.check(op, 1, [chain, part, 0]);
                k.check(op, 1, [part, chain, 0]);
            }
        }
        // And it is used.
        let [p, not_p, q, ..] = some[..] else { unreachable!() };
        let known = k.check(op, 1, [p, q, 0]);
        let part = k.check(other, 1, [not_p, some[4], 0]);
        let told = k.check(op, 1, [known, some[4], 0]);
        assert_eq!(k.check(op, 1, [known, part, 0]), told);
        let part = k.check(other, 1, [p, some[4], 0]);
        assert_eq!(k.check(op, 1, [known, part, 0]), known);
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

/// What a constant is, and an operator of two, where the numbers are the largest there are.
#[test]
fn the_widest_words_fold_as_rust_computes() {
    let mut t = Box::new(Terms::new());
    t.reset(1);
    for w in [63, 64, 65, 100, 127, 128] {
        let (all, half) = (u128::MAX >> (128 - w), 1u128 << (w - 1));
        let edge = [0, 1, 2, 3, 63, 64, 65, 127, 128, all, all - 1, half, half - 1, 1 << 32];
        let other = [u64::MAX.into(), 1 << 62, 1 << 64, 0x1234_5678_9abc_def0 << (w - 62)];
        let half_words = other.map(|x: u128| x & all);
        let numbers = edge.into_iter().chain(half_words);
        let signed = |x: u128| (x << (128 - w)) as i128 >> (128 - w);
        for x in numbers.clone() {
            let a = t.number(x, w);
            let as_wide = [(Op::Not, w, !x & all), (Op::Resize, w, x), (Op::Extend, w, x)];
            let half = [(Op::Resize, 32, x & 0xffff_ffff), (Op::Extend, 32, x & 0xffff_ffff)];
            let wider = [(Op::Resize, 128, x), (Op::Extend, 128, signed(x) as u128)];
            for (op, out, want) in as_wide.into_iter().chain(half).chain(wider) {
                let made = t.operation(op, out, a, 0, 0);
                assert_eq!(t.value(made), Some(want), "{op:?} {x} from {w} to {out} bits");
            }
            for y in numbers.clone() {
                let b = t.number(y, w);
                assert_eq!((t.value(a), t.value(b)), (Some(x), Some(y)));
                assert_eq!(a == b, x == y);
                let (i, j) = (signed(x), signed(y));
                let by = y.min(127) as u32;
                let far = y >= u128::from(w);
                let want = [
                    (Op::Add, x.wrapping_add(y)),
                    (Op::Sub, x.wrapping_sub(y)),
                    (Op::Mul, x.wrapping_mul(y)),
                    (Op::UDiv, x.checked_div(y).unwrap_or(all)),
                    (Op::URem, x.checked_rem(y).unwrap_or(x)),
                    (Op::Shl, if far { 0 } else { x << by }),
                    (Op::LShr, if far { 0 } else { x >> by }),
                    (Op::AShr, (if far { i >> 127 } else { i >> by }) as u128),
                    (Op::Xor, x ^ y),
                    (Op::Ult, u128::from(x < y)),
                    (Op::Slt, u128::from(i < j)),
                ];
                for (op, want) in want {
                    let out = width_of(op, w);
                    let made = t.binary(op, a, b);
                    let want = want & u128::MAX >> (128 - out);
                    assert_eq!(t.value(made), Some(want), "{x} {op:?} {y} at {w} bits");
                }
            }
        }
    }
}
