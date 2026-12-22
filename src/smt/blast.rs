//! From terms to bits.

use crate::smt::arena::Terms;
use crate::smt::cone::Cone;
use crate::smt::gates::{Bit, FALSE, Gates, WIDEST, circuit, constant};
use crate::smt::limits::{CAP, MAX_BITS};
use crate::smt::term::{Id, Op};
use crate::table::{Table, constructor};

/// The bits of every term of a cone.
pub(crate) struct Bits {
    /// Where the bits of a term start.
    first: Table<u32, CAP>,
    bit: Table<Bit, MAX_BITS>,
}

impl Bits {
    constructor! {
        pub(crate) fn new() -> Bits {
            Bits { first: Table::new(0), bit: Table::new(0) }
        }
    }

    /// Give every term in the cone its bits. False when there is no room for them.
    ///
    /// `input` makes the bit of a variable, `stop` says when to leave it.
    pub(crate) fn build<G: Gates>(
        &mut self,
        terms: &Terms,
        cone: &Cone,
        g: &mut G,
        mut input: impl FnMut(&mut G, u32, u32) -> Bit,
        stop: impl Fn(&G) -> bool,
    ) -> bool {
        let mut used = 0;
        for &id in cone.ids() {
            let n = terms.node(id);
            let w = n.width as usize;
            if used + w > MAX_BITS || stop(g) {
                return false;
            }
            let mut out = [FALSE; WIDEST];
            match n.op {
                Op::Var => (0..w).for_each(|i| out[i] = input(g, n.a, i as u32)),
                Op::Const => {
                    let v = terms.value(id).unwrap_or(0);
                    (0..w).for_each(|i| out[i] = constant(v >> i & 1 == 1));
                }
                _ => {
                    let mut parts: [&[Bit]; 3] = [&[]; 3];
                    for (part, x) in parts.iter_mut().zip(n.operands()) {
                        *part = self.of(terms, x);
                    }
                    circuit(g, n.op, parts, &mut out[..w]);
                }
            }
            self.first[id as usize] = used as u32;
            self.bit[used..used + w].copy_from_slice(&out[..w]);
            used += w;
        }
        !stop(g)
    }

    /// The bits of a term, lowest first.
    pub(crate) fn of(&self, terms: &Terms, id: Id) -> &[Bit] {
        let first = self.first[id as usize] as usize;
        &self.bit[first..first + terms.width(id) as usize]
    }
}
