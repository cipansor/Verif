//! Questions with a product of two unknown numbers, asked of arithmetic once more.
//!
//! What a product is made of matters more than how large it is. Arithmetic sees that `k <= n + 1`
//! and `n < k` leave one number for `k`, and not that `k * k` is `(n + 1) * (n + 1)` then. Once
//! the question is made smaller there is no `k`. And `(if p { a } else { b }) * c` is one number
//! to it, of which it is not known that it is `a * c` where `p` holds. A loop over `1..=n` has
//! such numbers: the range is as it was behind the last number, and one further behind each of
//! the others. So the question is asked with `p` as a fact and with its negation, and what was
//! chosen is gone from both.

use crate::smt::blast::Bits;
use crate::smt::engine::Engine;
use crate::smt::term::{Id, Op};
use std::vec::Vec;

/// How many choices are made at most, one inside of the other.
const DEEPEST: u32 = 4;

impl Engine {
    /// Whether an input makes `q` true, which was made smaller. The input is the one at hand
    /// then. `None` where this does not tell, or there is no product.
    pub(super) fn by_cases(&mut self, q: Id) -> Option<bool> {
        self.cone.collect(&self.terms, [q].into_iter());
        if !Bits::sets_apart(&self.terms, &self.cone) {
            return None;
        }
        self.case_by_case(q, DEEPEST)
    }

    fn case_by_case(&mut self, q: Id, deeper: u32) -> Option<bool> {
        if let Some(v) = self.terms.value(q) {
            return Some(v == 1);
        }
        let mut system = self.arithmetic(q, true);
        self.cone.collect(&self.terms, [q].into_iter());
        if let Some(found) = self.by_arithmetic(q, true, &mut system, true) {
            return Some(found);
        }
        let p = self.choice(q).filter(|_| deeper > 0)?;
        for case in [p, self.terms.not(p)] {
            let both = self.terms.binary(Op::And, q, case);
            let (smaller, gone) = self.simplify(both);
            if self.case_by_case(smaller, deeper - 1)? {
                self.recover(&gone);
                return Some(true);
            }
        }
        Some(false)
    }

    /// The condition of a choice in a product, a quotient or a remainder of two numbers that
    /// are not known. Of those in each other it is the innermost.
    fn choice(&mut self, q: Id) -> Option<Id> {
        self.cone.collect(&self.terms, [q].into_iter());
        let hard = |id: &&Id| {
            let n = self.terms.node(**id);
            let known = |x| self.terms.value(x).is_some();
            matches!(n.op, Op::Mul | Op::UDiv | Op::URem) && !known(n.a) && !known(n.b)
        };
        let products = self.cone.ids().iter().filter(hard).map(|id| self.terms.node(*id));
        let of: Vec<Id> = products.flat_map(|n| [n.a, n.b]).collect();
        self.cone.collect(&self.terms, of.into_iter());
        let choice = |id: &Id| Some(self.terms.node(*id)).filter(|n| n.op == Op::Ite);
        self.cone.ids().iter().find_map(choice).map(|n| n.a)
    }
}
