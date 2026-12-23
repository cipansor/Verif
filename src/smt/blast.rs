//! From terms to bits.

use crate::smt::arena::Terms;
use crate::smt::cone::Cone;
use crate::smt::facts::{Apart, MOST_APART, MOST_LESSONS, MOST_STEPS, NARROW};
use crate::smt::gates::{Bit, FALSE, Gates, WIDEST, circuit, constant, divide};
use crate::smt::limits::{CAP, MAX_BITS};
use crate::smt::semantics::apply;
use crate::smt::term::{Id, Node, Op};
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

    /// Whether there is a product or quotient that [`build`](Bits::build) would set apart.
    pub(crate) fn sets_apart(terms: &Terms, cone: &Cone) -> bool {
        cone.ids().iter().any(|&id| is_hard(terms, terms.node(id)))
    }

    /// Give every term in the cone its bits. False when there is no room for them.
    ///
    /// `input` makes the bit of a variable, `stop` says when to leave it. With `apart`, wide
    /// products and quotients are any numbers with a few of the properties of one. What that
    /// makes impossible is impossible.
    pub(crate) fn build<G: Gates>(
        &mut self,
        terms: &Terms,
        cone: &Cone,
        apart: Option<&Lessons>,
        g: &mut G,
        mut input: impl FnMut(&mut G, u32, u32) -> Bit,
        stop: impl Fn(&G) -> bool,
    ) -> bool {
        let mut used = 0;
        let mut set_apart = [0; MOST_APART];
        let mut many = 0;
        let mut divided = Divided::default();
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
                _ if apart.is_some() && many < MOST_APART && is_hard(terms, n) => {
                    set_apart[many] = id;
                    many += 1;
                    (0..w).for_each(|i| out[i] = g.guess().unwrap_or(FALSE));
                }
                Op::UDiv | Op::URem => {
                    let (a, b) = (self.of(terms, n.a), self.of(terms, n.b));
                    let mut rest = [FALSE; WIDEST];
                    match divided.find(n) {
                        Some(at) => out[..w].copy_from_slice(&self.bit[at..at + w]),
                        None if used + 2 * w > MAX_BITS => return false,
                        None => {
                            divide(g, a, b, &mut out[..w], &mut rest[..w]);
                            if n.op == Op::URem {
                                (out, rest) = (rest, out);
                            }
                            self.bit[used..used + w].copy_from_slice(&rest[..w]);
                            divided.add(n, used);
                            used += w;
                        }
                    }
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
        let of = |id: Id| {
            let n = terms.node(id);
            let [a, b, out] = [n.a, n.b, id].map(|t| self.of(terms, t));
            Apart { op: n.op, a, b, out }
        };
        for &(id, x, y) in apart.iter().flat_map(|l| &l.of[..l.len]) {
            of(id).near((x, y), g);
        }
        for (i, &x) in set_apart[..many].iter().enumerate() {
            let x = of(x);
            x.alone(g);
            for &y in &set_apart[..i] {
                let y = of(y);
                match (x.op, y.op) {
                    (Op::Mul, Op::UDiv) => x.of_quotient(&y, g),
                    (Op::UDiv, Op::Mul) => y.of_quotient(&x, g),
                    _ => {}
                }
                if y.op == x.op && y.a.len() == x.a.len() && !stop(g) {
                    x.with(&y, g);
                    if x.op == Op::Mul && many <= MOST_STEPS {
                        x.a_step_from(&y, g);
                    }
                }
            }
        }
        !stop(g)
    }

    /// The bits of a term, lowest first.
    pub(crate) fn of(&self, terms: &Terms, id: Id) -> &[Bit] {
        let first = self.first[id as usize] as usize;
        &self.bit[first..first + terms.width(id) as usize]
    }
}

/// Products and quotients, with operands for which a number that they are not was found.
pub(crate) struct Lessons {
    of: [(Id, u64, u64); MOST_LESSONS],
    len: usize,
}

impl Lessons {
    pub(crate) const NONE: Lessons = Lessons { of: [(0, 0, 0); MOST_LESSONS], len: 0 };

    /// Learn what a product is where its operands are these.
    pub(crate) fn push(&mut self, of: Id, x: u64, y: u64) {
        if let Some(slot) = self.of.get_mut(self.len) {
            *slot = (of, x, y);
            self.len += 1;
        }
    }

    /// Take the lessons of the values that `is_set` gives. False when there are none, or no
    /// room for them.
    pub(crate) fn learn(
        &mut self,
        bits: &Bits,
        terms: &Terms,
        cone: &Cone,
        is_set: impl Fn(Bit) -> bool,
    ) -> bool {
        let number = |id: Id| {
            let set = bits.of(terms, id).iter().rev();
            set.fold(0, |v, b| v << 1 | u64::from(is_set(*b)))
        };
        let before = self.len;
        for &id in cone.ids() {
            let n = terms.node(id);
            if self.len < MOST_LESSONS && self.len < before + 3 && is_hard(terms, n) {
                let (x, y) = (number(n.a), number(n.b));
                if apply(n.op, x, y, 0, n.width, n.width) != Some(number(id)) {
                    self.push(id, x, y);
                }
            }
        }
        self.len > before
    }
}

/// Whether an operator is a product or a quotient that is a lot to compute.
fn is_hard(terms: &Terms, n: Node) -> bool {
    let known = |id: Id| terms.value(id).is_some();
    n.width as usize > NARROW
        && match n.op {
            Op::Mul => !known(n.a) && !known(n.b),
            Op::UDiv | Op::URem => !known(n.b),
            _ => false,
        }
}

/// The last divisions, and where the half of each that was not asked for is.
#[derive(Default)]
struct Divided {
    of: [Option<(Op, Id, Id, usize)>; 8],
    next: usize,
}

impl Divided {
    fn find(&self, n: Node) -> Option<usize> {
        let of = self.of.iter().flatten();
        let mut found = of.filter(|(op, a, b, _)| *op != n.op && (*a, *b) == (n.a, n.b));
        found.next().map(|(.., at)| *at)
    }

    fn add(&mut self, n: Node, at: usize) {
        self.of[self.next % 8] = Some((n.op, n.a, n.b, at));
        self.next += 1;
    }
}
