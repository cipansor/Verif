//! Products and quotients that are not computed, and what is said of them instead.
//!
//! At first each is any number, but for a few properties. Where that leaves an input that is
//! none, it goes against something that is true of a product, and this looks for what that
//! is and says it. Most queries need a few of the many facts there are, and those that are
//! of no use would only lead the search astray.

use crate::sat::Solver;
use crate::smt::arena::{Terms, mask};
use crate::smt::blast::Bits;
use crate::smt::facts::{Apart, Fact, Wide};
use crate::smt::gates::{Bit, FALSE, Gates, TRUE, WIDEST, constant};
use crate::smt::semantics::apply;
use crate::smt::term::{Id, Op};

/// How many products and quotients of one query are set apart.
const MOST: usize = 32;
/// For how many of them the product of the magnitudes is looked at too.
const MOST_SIGNED: usize = 8;
/// How many facts of a kind are said at once.
const AT_ONCE: usize = 4;

/// The products and quotients of one query.
pub(crate) struct Products {
    id: [Id; MOST],
    len: usize,
    /// The products of magnitudes, each with the one that it is of.
    magnitudes: [[Wide; 3]; MOST_SIGNED],
    of: [usize; MOST_SIGNED],
    signed: usize,
    whole: [Bit; MOST + MOST_SIGNED],
}

/// The numbers one of them has in an input.
#[derive(Clone, Copy, Default)]
struct Numbers {
    a: u128,
    b: u128,
    out: u128,
    whole: bool,
    /// Whether it is what the operator gives.
    right: bool,
}

impl Products {
    pub(crate) const fn new() -> Products {
        Products {
            id: [0; MOST],
            len: 0,
            magnitudes: [[[FALSE; WIDEST]; 3]; MOST_SIGNED],
            of: [0; MOST_SIGNED],
            signed: 0,
            whole: [TRUE; MOST + MOST_SIGNED],
        }
    }

    /// Set one apart. False when there is no room.
    pub(crate) fn add(&mut self, id: Id) -> bool {
        let room = self.len < MOST;
        if room {
            self.id[self.len] = id;
            self.len += 1;
        }
        room
    }

    fn all(&self) -> usize {
        self.len + self.signed
    }

    fn get<'a>(&'a self, i: usize, terms: &Terms, bits: &'a Bits) -> Apart<'a> {
        let whole = self.whole[i];
        if let Some(m) = i.checked_sub(self.len) {
            let w = terms.width(self.id[self.of[m]]) as usize;
            let [a, b, out] = &self.magnitudes[m];
            return Apart { op: Op::Mul, a: &a[..w], b: &b[..w], out: &out[..w], whole };
        }
        let n = terms.node(self.id[i]);
        let [a, b, out] = [n.a, n.b, self.id[i]].map(|t| bits.of(terms, t));
        Apart { op: n.op, a, b, out, whole }
    }

    /// Say what is said of each from the start.
    pub(crate) fn begin(&mut self, terms: &Terms, bits: &Bits, g: &mut Solver) {
        for i in 0..self.len {
            let is_signed = {
                let quotients = (0..self.len).map(|j| self.get(j, terms, bits));
                self.get(i, terms, bits).is_signed(quotients)
            };
            if is_signed && self.signed < MOST_SIGNED {
                let mut room = [[FALSE; WIDEST]; 3];
                self.get(i, terms, bits).magnitudes(&mut room, g);
                self.magnitudes[self.signed] = room;
                self.of[self.signed] = i;
                self.signed += 1;
            }
        }
        for i in 0..self.all() {
            if self.get(i, terms, bits).op == Op::Mul {
                self.whole[i] = g.guess().unwrap_or(FALSE);
            }
            self.get(i, terms, bits).alone(g);
        }
    }

    /// Learn from an input that is none, which the solver has. False when it has nothing to
    /// teach.
    pub(crate) fn learn(&self, terms: &Terms, bits: &Bits, solver: &mut Solver) -> bool {
        let mut is = [Numbers::default(); MOST + MOST_SIGNED];
        for (i, is) in is[..self.all()].iter_mut().enumerate() {
            *is = Numbers::new(&self.get(i, terms, bits), solver);
        }
        solver.go_back();
        let is = &is[..self.all()];
        for (i, x) in is.iter().enumerate().filter(|(_, x)| !x.right) {
            let real = self.get(i, terms, bits);
            if x.of(&real, |x| Check::fails(|g| x.lengths(g))) {
                real.lengths(solver);
                return true;
            }
        }
        for fact in Fact::ALL {
            let mut said = 0;
            for (i, x) in is.iter().enumerate() {
                for (j, y) in is[..i].iter().enumerate().filter(|(_, y)| !(x.right && y.right)) {
                    let (rx, ry) = (self.get(i, terms, bits), self.get(j, terms, bits));
                    for way in 0..4 {
                        let fails =
                            |x: &Apart<'_>, y: &Apart<'_>| Check::fails(|g| fact.say(way, x, y, g));
                        if said < AT_ONCE && x.of(&rx, |x| y.of(&ry, |y| fails(x, y))) {
                            fact.say(way, &rx, &ry, solver);
                            said += 1;
                        }
                    }
                }
            }
            if said > 0 {
                return true;
            }
        }
        let mut said = 0;
        for (i, x) in is.iter().enumerate().filter(|(_, x)| !x.right).take(AT_ONCE) {
            self.get(i, terms, bits).near((x.a, x.b), solver);
            said += 1;
        }
        said > 0
    }

    /// Say everything there is to say, and what is near the low bits of some numbers.
    #[cfg(test)]
    pub(crate) fn say_all(
        &self,
        terms: &Terms,
        bits: &Bits,
        points: &[(u128, u128)],
        g: &mut Solver,
    ) {
        for i in 0..self.all() {
            let x = self.get(i, terms, bits);
            x.lengths(g);
            let all = u128::MAX >> (WIDEST - x.a.len());
            points.iter().for_each(|&(p, q)| x.near((p & all, q & all), g));
            for j in 0..i {
                let y = self.get(j, terms, bits);
                for fact in Fact::ALL {
                    (0..4).for_each(|way| fact.say(way, &x, &y, g));
                }
            }
        }
    }
}

impl Numbers {
    /// What one is in the input that the solver has.
    fn new(x: &Apart<'_>, solver: &Solver) -> Numbers {
        let number =
            |x: &[Bit]| x.iter().rev().fold(0, |v, &b| v << 1 | u128::from(solver.is_set(b)));
        let (a, b, out) = (number(x.a), number(x.b), number(x.out));
        let w = x.a.len() as u8;
        let whole = solver.is_set(x.whole);
        let fits = |p: u128| p <= mask(w);
        let is_whole = x.op != Op::Mul || a.checked_mul(b).is_some_and(fits);
        let right = apply(x.op, a, b, 0, w, w) == Some(out) && whole == is_whole;
        Numbers { a, b, out, whole, right }
    }

    /// The same one with these numbers in place of its bits.
    fn of<R>(&self, x: &Apart<'_>, f: impl FnOnce(&Apart<'_>) -> R) -> R {
        let bits = |v: u128| -> Wide { core::array::from_fn(|i| constant(v >> i & 1 == 1)) };
        let (a, b, out) = (bits(self.a), bits(self.b), bits(self.out));
        let w = x.a.len();
        let whole = constant(self.whole);
        f(&Apart { op: x.op, a: &a[..w], b: &b[..w], out: &out[..w], whole })
    }
}

/// Gates over bits that are known, which note when something is required that is not so.
struct Check {
    fails: bool,
}

impl Check {
    fn fails(say: impl FnOnce(&mut Check)) -> bool {
        let mut check = Check { fails: false };
        say(&mut check);
        check.fails
    }
}

impl Gates for Check {
    fn and(&mut self, a: Bit, b: Bit) -> Bit {
        constant(a == TRUE && b == TRUE)
    }

    fn xor(&mut self, a: Bit, b: Bit) -> Bit {
        constant(a != b)
    }

    fn ite(&mut self, p: Bit, t: Bit, e: Bit) -> Bit {
        if p == TRUE { t } else { e }
    }

    fn require(&mut self, any: &[Bit]) {
        self.fails |= !any.contains(&TRUE);
    }
}
