//! The part of the arena a query is about.

use crate::smt::arena::Terms;
use crate::smt::limits::CAP;
use crate::smt::term::{FIRST, Id};
use crate::table::{Table, constructor};

const WORDS: usize = CAP.div_ceil(32);

/// Everything a term is made of, each once, operands before what uses them.
pub(crate) struct Cone {
    marked: Table<u32, WORDS>,
    ids: Table<u32, CAP>,
    len: usize,
    /// Changes whenever another cone is collected.
    pub(crate) version: u64,
}

impl Cone {
    constructor! {
        pub(crate) fn new() -> Cone {
            Cone { marked: Table::new(0), ids: Table::new(0), len: 0, version: 0 }
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// Whether a term is part of what was collected.
    pub(crate) fn has(&self, id: Id) -> bool {
        self.ids().binary_search(&id).is_ok()
    }

    pub(crate) fn get(&self, i: usize) -> Id {
        self.ids[i]
    }

    pub(crate) fn ids(&self) -> &[Id] {
        &self.ids[..self.len]
    }

    /// Find the parts of some terms.
    ///
    /// An operand has a lower id than what it is an operand of, so one pass down marks
    /// everything and one pass up lists it in order.
    pub(crate) fn collect(&mut self, terms: &Terms, roots: impl Iterator<Item = Id> + Clone) {
        self.len = 0;
        self.version += 1;
        let Some(top) = roots.clone().max() else { return };
        let words = top as usize / 32 + 1;
        self.marked[..words].fill(0);
        for r in roots {
            self.marked[r as usize / 32] |= 1 << (r % 32);
        }
        for w in (0..words).rev() {
            let mut seen = 0;
            loop {
                let left = self.marked[w] & !seen;
                if left == 0 {
                    break;
                }
                let bit = 31 - left.leading_zeros();
                seen |= 1 << bit;
                let node = terms.node(w as u32 * 32 + bit);
                for x in node.operands() {
                    self.marked[x as usize / 32] |= 1 << (x % 32);
                }
            }
        }
        for w in 0..words {
            let mut left = self.marked[w];
            while left != 0 {
                let id = w as u32 * 32 + left.trailing_zeros();
                left &= left - 1;
                if id >= FIRST {
                    self.ids[self.len] = id;
                    self.len += 1;
                }
            }
        }
    }
}
