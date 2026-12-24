//! Gates as clauses.

use crate::sat::solver::Solver;
use crate::sat::{GATES, Lit};
use crate::smt::gates::{Bit, FALSE, Gates, TRUE};

#[derive(Clone, Copy)]
enum Kind {
    And,
    Xor,
    Ite,
    Sum,
    Majority,
}

impl Solver {
    /// The output of a gate, made once for each kind and inputs.
    fn gate(&mut self, kind: Kind, [a, b, c]: [Lit; 3], clauses: fn(&mut Solver, [Lit; 4])) -> Lit {
        // A literal is less than 2^20.
        let key = u64::from(a) | u64::from(b) << 20 | u64::from(c) << 40 | (kind as u64) << 60;
        let hash = (key ^ key >> 31).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let slot = (hash >> 32) as usize % GATES;
        if self.gate[slot] == key && (self.output[slot] >> 32) as u32 == self.stamp {
            return self.output[slot] as Lit;
        }
        let out = self.fresh();
        // The first try is what the gates give for the input that is tried first.
        let [p, t, e] = [a, b, c].map(|l| self.is_likely(l));
        self.prefer(
            out,
            match kind {
                Kind::And => p && t,
                Kind::Xor => p ^ t,
                Kind::Ite => (p && t) || (!p && e),
                Kind::Sum => p ^ t ^ e,
                Kind::Majority => (p && t) || (p && e) || (t && e),
            },
        );
        clauses(self, [a, b, c, out]);
        self.gate[slot] = key;
        self.output[slot] = u64::from(self.stamp) << 32 | u64::from(out);
        out
    }
}

impl Gates for Solver {
    fn guess(&mut self) -> Option<Bit> {
        Some(self.fresh())
    }

    fn require(&mut self, any: &[Bit]) {
        self.add(any);
    }

    fn and(&mut self, a: Bit, b: Bit) -> Bit {
        let (a, b) = (a.min(b), a.max(b));
        if a == TRUE || a == b {
            return b;
        }
        if a == FALSE || a == b ^ 1 {
            return FALSE;
        }
        self.gate(Kind::And, [a, b, 0], |s, [a, b, _, x]| {
            s.add(&[a, x ^ 1]);
            s.add(&[b, x ^ 1]);
            s.add(&[a ^ 1, b ^ 1, x]);
        })
    }

    fn xor(&mut self, a: Bit, b: Bit) -> Bit {
        let negated = (a ^ b) & 1;
        let (a, b) = (a & !1, b & !1);
        let (a, b) = (a.min(b), a.max(b));
        if a == b {
            return FALSE ^ negated;
        }
        if a == TRUE {
            return b ^ 1 ^ negated;
        }
        let out = self.gate(Kind::Xor, [a, b, 0], |s, [a, b, _, x]| {
            s.add(&[a, b, x ^ 1]);
            s.add(&[a ^ 1, b ^ 1, x ^ 1]);
            s.add(&[a, b ^ 1, x]);
            s.add(&[a ^ 1, b, x]);
        });
        out ^ negated
    }

    fn ite(&mut self, p: Bit, t: Bit, e: Bit) -> Bit {
        let (p, t, e) = if p & 1 == 1 { (p ^ 1, e, t) } else { (p, t, e) };
        if p == TRUE || t == e {
            return t;
        }
        // In a branch `p` is known.
        let t = if t >> 1 == p >> 1 { t ^ p } else { t };
        let e = if e >> 1 == p >> 1 { e ^ p ^ 1 } else { e };
        if t == e ^ 1 {
            return self.xor(p, e);
        }
        match (t, e) {
            (TRUE, _) => return self.or(p, e),
            (FALSE, _) => return self.and(p ^ 1, e),
            (_, TRUE) => return self.or(p ^ 1, t),
            (_, FALSE) => return self.and(p, t),
            _ => {}
        }
        let negated = e & 1;
        let out = self.gate(Kind::Ite, [p, t ^ negated, e ^ negated], |s, [p, t, e, x]| {
            s.add(&[p ^ 1, t ^ 1, x]);
            s.add(&[p ^ 1, t, x ^ 1]);
            s.add(&[p, e ^ 1, x]);
            s.add(&[p, e, x ^ 1]);
            // Implied, and it says at once what follows from the branches alone.
            s.add(&[t ^ 1, e ^ 1, x]);
            s.add(&[t, e, x ^ 1]);
        });
        out ^ negated
    }

    fn sum(&mut self, a: Bit, b: Bit, c: Bit) -> Bit {
        let negated = (a ^ b ^ c) & 1;
        let mut of = [a & !1, b & !1, c & !1];
        of.sort_unstable();
        let [a, b, c] = of;
        // `TRUE` sorts first.
        if a == TRUE || a == b || b == c {
            let ab = self.xor(a, b);
            return self.xor(ab, c) ^ negated;
        }
        let out = self.gate(Kind::Sum, of, |s, [a, b, c, x]| {
            for m in 0..8u32 {
                // The value the three have in this row, and the sum they then have.
                let bit = |l: Lit, i: u32| l ^ (m >> i & 1);
                let odd = m.count_ones() & 1;
                s.add(&[bit(a, 0), bit(b, 1), bit(c, 2), x ^ odd ^ 1]);
            }
        });
        out ^ negated
    }

    fn majority(&mut self, a: Bit, b: Bit, c: Bit) -> Bit {
        let mut of = [a, b, c];
        of.sort_unstable();
        let [a, b, c] = of;
        if a == b || a == c ^ 1 {
            return b;
        }
        if b == c || a == b ^ 1 {
            return c;
        }
        if b == c ^ 1 {
            return a;
        }
        match a {
            TRUE => return self.or(b, c),
            FALSE => return self.and(b, c),
            _ => {}
        }
        let negated = a & 1;
        let out = self.gate(Kind::Majority, of.map(|l| l ^ negated), |s, [a, b, c, x]| {
            for [p, q] in [[a, b], [a, c], [b, c]] {
                s.add(&[p ^ 1, q ^ 1, x]);
                s.add(&[p, q, x ^ 1]);
            }
        });
        out ^ negated
    }
}
