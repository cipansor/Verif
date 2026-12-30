//! Formulas at random.

use crate::smt::*;

pub(in crate::smt) struct Random(pub(in crate::smt) u64);

impl Random {
    pub(in crate::smt) fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) % n
    }

    pub(super) fn word(&mut self, vars: &[Var], depth: u32) -> Var {
        let w = bits(vars[0]);
        if depth == 0 || self.below(4) == 0 {
            return match self.below(4) {
                0 => word(self.below(1 << w).into(), w),
                _ => vars[self.below(vars.len() as u64) as usize],
            };
        }
        let mut of = || self.word(vars, depth - 1);
        let (a, b) = (of(), of());
        match self.below(8) {
            0 | 1 => add(a, b),
            2 | 3 => sub(a, b),
            4 => mul(a, b),
            5 => shl(a, self.below(3) as u32),
            6 => ite(self.fact(vars, depth - 1), a, b),
            _ => bxor(a, all_ones(w)),
        }
    }

    pub(super) fn fact(&mut self, vars: &[Var], depth: u32) -> Pred {
        if depth > 0 && self.below(3) == 0 {
            let (p, q) = (self.fact(vars, depth - 1), self.fact(vars, depth - 1));
            return match self.below(4) {
                0 => and(p, q),
                1 => or(p, q),
                2 => not(iff(p, q)),
                _ => iff(p, q),
            };
        }
        let (a, b) = (self.word(vars, depth), self.word(vars, depth));
        match self.below(6) {
            0 | 1 => eq(a, b),
            2 => ult(a, b),
            3 => ule(a, b),
            4 => eq(truncate(a, 7), truncate(b, 7)),
            _ => slt(a, b),
        }
    }
}
