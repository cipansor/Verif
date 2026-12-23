//! A reduced ordered binary decision diagram.
//!
//! Each function of the inputs has one diagram, so a formula is valid exactly when its
//! diagram is the constant, whatever it looked like. Sums, comparisons and masks have
//! small ones. Products do not, and are left to the SAT solver.

use crate::smt::gates::{Bit, FALSE, Gates, TRUE};
use crate::smt::limits::{MAX_DEPTH, MAX_NODES, MAX_VARS};
use crate::table::{Table, constructor};

const BUCKETS: usize = 2 * MAX_NODES;
/// Results that are kept. One that is lost is computed again.
const RESULTS: usize = MAX_NODES;

/// A node is a test of one input bit. An edge is the number of a node, and in its lowest
/// bit whether the function is negated, so that a function and its negation share a
/// diagram. The edge a test takes when its bit is set is never negated.
pub(crate) struct Diagram {
    level: Table<u32, MAX_NODES>,
    low: Table<u32, MAX_NODES>,
    high: Table<u32, MAX_NODES>,
    len: usize,
    bucket: Table<u64, BUCKETS>,
    /// `if f { g } else { h }`, and what it is.
    f: Table<u32, RESULTS>,
    g: Table<u32, RESULTS>,
    h: Table<u32, RESULTS>,
    result: Table<u64, RESULTS>,
    /// What is in the hash tables counts only with this number beside it.
    stamp: u32,
    stack: Table<u32, { 6 * MAX_DEPTH }>,
    steps: u32,
    /// How many steps it may take.
    most: u32,
    /// True once something did not fit. Every result from then on is meaningless.
    pub(crate) full: bool,
}

/// The order of the input bits: all lowest bits first. Two numbers that are added or
/// compared are then next to each other bit by bit, which keeps the diagram narrow.
fn level_of(var: u32, bit: u32) -> u32 {
    bit * MAX_VARS as u32 + var
}

/// The level of a constant, below every input.
const BOTTOM: u32 = u32::MAX;

/// The words of one entry of the stack.
const FRAME: usize = 6;
const NOT_YET: u32 = u32::MAX;

impl Diagram {
    constructor! {
        pub(crate) fn new() -> Diagram {
            Diagram {
                level: Table::new(0),
                low: Table::new(0),
                high: Table::new(0),
                len: 0,
                bucket: Table::new(0),
                f: Table::new(0),
                g: Table::new(0),
                h: Table::new(0),
                result: Table::new(0),
                stamp: 0,
                stack: Table::new(0),
                steps: 0,
                most: 0,
                full: false,
            }
        }
    }

    pub(crate) fn reset(&mut self) {
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.bucket.fill(0);
            self.result.fill(0);
            self.stamp = 1;
        }
        self.level[0] = BOTTOM;
        self.len = 1;
        self.full = false;
    }

    /// Get ready for a query. What earlier ones built stays, unless it is too much.
    pub(crate) fn begin(&mut self, most: u32) {
        self.most = most;
        self.steps = 0;
        if self.full || self.len > MAX_NODES / 2 {
            self.reset();
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    pub(crate) fn input(&mut self, var: u32, bit: u32) -> Bit {
        self.node(level_of(var, bit), FALSE, TRUE)
    }

    fn node(&mut self, level: u32, low: Bit, high: Bit) -> Bit {
        if low == high {
            return low;
        }
        let negated = high & 1;
        let (low, high) = (low ^ negated, high ^ negated);
        let mut h = u64::from(level) << 32 | u64::from(low);
        h = (h ^ (h >> 33)).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ u64::from(high);
        h = (h ^ (h >> 29)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let mut i = (h >> 32) as usize % BUCKETS;
        loop {
            let entry = self.bucket[i];
            if (entry >> 32) as u32 != self.stamp {
                break;
            }
            let k = entry as u32 as usize;
            if (self.level[k], self.low[k], self.high[k]) == (level, low, high) {
                return (k as u32) << 1 | negated;
            }
            i = (i + 1) % BUCKETS;
        }
        if self.len == MAX_NODES {
            self.full = true;
            return TRUE;
        }
        let k = self.len;
        self.len += 1;
        self.level[k] = level;
        self.low[k] = low;
        self.high[k] = high;
        self.bucket[i] = u64::from(self.stamp) << 32 | k as u64;
        (k as u32) << 1 | negated
    }

    fn level(&self, e: Bit) -> u32 {
        self.level[(e >> 1) as usize]
    }

    /// What an edge becomes when the input at a level is known.
    fn cofactor(&self, e: Bit, level: u32, set: bool) -> Bit {
        let k = (e >> 1) as usize;
        if self.level[k] != level {
            return e;
        }
        (if set { self.high[k] } else { self.low[k] }) ^ (e & 1)
    }

    /// The slot a result is kept in.
    fn slot(f: Bit, g: Bit, h: Bit) -> usize {
        let x = u64::from(f) | u64::from(g) << 32;
        let x = (x ^ (x >> 31)).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ u64::from(h);
        ((x ^ (x >> 29)).wrapping_mul(0xbf58_476d_1ce4_e5b9) >> 32) as usize % RESULTS
    }

    /// `if f { g } else { h }`, without recursion: what is left to do is on a stack.
    fn choose(&mut self, f: Bit, g: Bit, h: Bit) -> Bit {
        let mut depth = 0;
        let (mut f, mut g, mut h) = (f, g, h);
        loop {
            // Down, until something is known.
            let mut done = loop {
                if self.full {
                    return TRUE;
                }
                let negated;
                match simple(f, g, h) {
                    Ok(known) => break known,
                    Err((x, y, z, n)) => (f, g, h, negated) = (x, y, z, n),
                }
                let slot = Self::slot(f, g, h);
                let kept = self.result[slot];
                if (kept >> 32) as u32 == self.stamp
                    && (self.f[slot], self.g[slot], self.h[slot]) == (f, g, h)
                {
                    break kept as u32 ^ negated;
                }
                self.steps += 1;
                if depth == MAX_DEPTH || self.steps > self.most {
                    self.full = true;
                    return TRUE;
                }
                let level = self.level(f).min(self.level(g)).min(self.level(h));
                let at = depth * FRAME;
                self.stack[at..at + FRAME].copy_from_slice(&[f, g, h, negated, level, NOT_YET]);
                depth += 1;
                f = self.cofactor(f, level, false);
                g = self.cofactor(g, level, false);
                h = self.cofactor(h, level, false);
            };
            // Up, until there is another half to do.
            loop {
                if depth == 0 {
                    return done;
                }
                let at = (depth - 1) * FRAME;
                let [x, y, z, negated, level, low] =
                    *self.stack[at..].first_chunk::<FRAME>().expect("a frame");
                if low == NOT_YET {
                    self.stack[at + 5] = done;
                    f = self.cofactor(x, level, true);
                    g = self.cofactor(y, level, true);
                    h = self.cofactor(z, level, true);
                    break;
                }
                depth -= 1;
                let r = self.node(level, low, done);
                if self.full {
                    return TRUE;
                }
                let slot = Self::slot(x, y, z);
                (self.f[slot], self.g[slot], self.h[slot]) = (x, y, z);
                self.result[slot] = u64::from(self.stamp) << 32 | u64::from(r);
                done = r ^ negated;
            }
        }
    }

    /// Call `set` for every input bit that has to be set to make `e` true, preferring
    /// zeros. `e` is not the constant [`FALSE`].
    pub(crate) fn satisfy(&self, mut e: Bit, mut tested: impl FnMut(u32, u32, bool)) {
        while e != TRUE {
            let level = self.level(e);
            let low = self.cofactor(e, level, false);
            let set = low == FALSE;
            tested(level % MAX_VARS as u32, level / MAX_VARS as u32, set);
            e = if set { self.cofactor(e, level, true) } else { low };
        }
    }
}

#[cfg(test)]
impl Diagram {
    /// The value of an edge for one input.
    pub(crate) fn at(&self, mut e: Bit, input: impl Fn(u32, u32) -> bool) -> bool {
        while e > FALSE {
            let level = self.level(e);
            let set = input(level % MAX_VARS as u32, level / MAX_VARS as u32);
            e = self.cofactor(e, level, set);
        }
        e == TRUE
    }
}

/// `if f { g } else { h }` where it is one of the three or a constant, or else in the form
/// that all its spellings share, and whether that is the negation of it.
fn simple(mut f: Bit, mut g: Bit, mut h: Bit) -> Result<Bit, (Bit, Bit, Bit, u32)> {
    if f & 1 == 1 {
        (f, g, h) = (f ^ 1, h, g);
    }
    if f == TRUE {
        return Ok(g);
    }
    if g >> 1 == f >> 1 {
        g ^= f;
    }
    if h >> 1 == f >> 1 {
        h ^= f ^ 1;
    }
    if g == h {
        return Ok(g);
    }
    if (g, h) == (TRUE, FALSE) {
        return Ok(f);
    }
    if (g, h) == (FALSE, TRUE) {
        return Ok(f ^ 1);
    }
    // `p && q`, `p || q` and `p ^ q` do not depend on which is asked about first.
    if h <= FALSE && g >> 1 < f >> 1 {
        // `f && g` is `if g { f } else { false }`, `f -> g` is `!g -> !f`.
        (f, g) = if h == FALSE { (g, f) } else { (g ^ 1, f ^ 1) };
    } else if g <= FALSE && h >> 1 < f >> 1 {
        (f, h) = if g == TRUE { (h, f) } else { (h ^ 1, f ^ 1) };
    } else if g == h ^ 1 && g >> 1 < f >> 1 {
        (f, g, h) = (g, f, f ^ 1);
    }
    if f & 1 == 1 {
        (f, g, h) = (f ^ 1, h, g);
    }
    let negated = g & 1;
    Err((f, g ^ negated, h ^ negated, negated))
}

impl Gates for Diagram {
    fn and(&mut self, a: Bit, b: Bit) -> Bit {
        self.choose(a, b, FALSE)
    }

    fn xor(&mut self, a: Bit, b: Bit) -> Bit {
        self.choose(a, b ^ 1, b)
    }

    fn ite(&mut self, p: Bit, t: Bit, e: Bit) -> Bit {
        self.choose(p, t, e)
    }
}
