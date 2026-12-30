//! Which clauses to look at when a literal becomes false.
//!
//! Each literal has a list of those that watch it, and beside each clause another literal of
//! it: where that one is true there is nothing to do, and the clause is not read. The lists are
//! side by side in one table. One that is full moves to the end with twice the room, and what it
//! leaves is used again after [`Watches::lay_out`].

use crate::sat::{Lit, PAIRS, VARS, WORDS};
use crate::table::{Table, constructor};

/// Where a clause starts, doubled, plus whether it has two literals, so that the one beside it
/// is all of the rest. Under it is that literal.
#[cfg(feature = "std")]
pub(super) type Pair = u64;
#[cfg(feature = "std")]
const UNDER: u32 = 32;
#[cfg(not(feature = "std"))]
pub(super) type Pair = u32;
#[cfg(not(feature = "std"))]
const UNDER: u32 = 15;
const _: () = assert!(2 * VARS <= 1 << UNDER && 2 * WORDS <= 1 << (Pair::BITS - UNDER));

/// A length is this many bits, and over them is how often one doubled gives the room.
const BITS: u32 = 27;

pub(super) struct Watches {
    pairs: Table<Pair, PAIRS>,
    used: usize,
    /// How much was used after they were laid out.
    packed: usize,
    from: Table<u32, { 2 * VARS }>,
    size: Table<u32, { 2 * VARS }>,
}

pub(super) fn pair(clause: usize, beside: Lit) -> Pair {
    (clause as Pair) << UNDER | Pair::from(beside)
}

impl Watches {
    constructor! {
        pub(super) fn new() -> Watches {
            Watches {
                pairs: Table::new(0),
                used: 0,
                packed: 0,
                from: Table::new(0),
                size: Table::new(0),
            }
        }
    }

    /// Empty the lists of the first `lits` literals, which are all that have one.
    pub(super) fn clear(&mut self, lits: usize) {
        self.size[..lits].fill(0);
        (self.used, self.packed) = (0, 0);
    }

    pub(super) fn len(&self, l: Lit) -> usize {
        (self.size[l as usize] & ((1 << BITS) - 1)) as usize
    }

    fn room(&self, l: Lit) -> usize {
        match self.size[l as usize] >> BITS {
            0 => 0,
            n => 1 << n,
        }
    }

    /// Where the list of a literal begins.
    pub(super) fn from(&self, l: Lit) -> usize {
        self.from[l as usize] as usize
    }

    pub(super) fn at(&self, i: usize) -> (usize, Lit) {
        let pair = self.pairs[i];
        ((pair >> UNDER) as usize, (pair & ((1 << UNDER) - 1)) as Lit)
    }

    pub(super) fn put(&mut self, i: usize, pair: Pair) {
        self.pairs[i] = pair;
    }

    /// Move a part of the table to a place before it.
    pub(super) fn shift(&mut self, from: usize, end: usize, to: usize) {
        self.pairs.copy_within(from..end, to);
    }

    /// Leave only the first `len` of a list.
    pub(super) fn cut(&mut self, l: Lit, len: usize) {
        let size = &mut self.size[l as usize];
        *size = *size >> BITS << BITS | len as u32;
    }

    /// Add to the list of a literal. False when there is no room.
    #[must_use]
    pub(super) fn push(&mut self, l: Lit, pair: Pair) -> bool {
        let len = self.len(l);
        if len == self.room(l) {
            let from = self.from(l);
            if !self.make_room(l, len + 1) {
                return false;
            }
            let to = self.from(l);
            self.pairs.copy_within(from..from + len, to);
        }
        let end = self.from(l) + len;
        self.pairs[end] = pair;
        self.size[l as usize] += 1;
        true
    }

    /// Give a literal the end of the table, with room for `len` and a few more. Its length
    /// stays.
    fn make_room(&mut self, l: Lit, len: usize) -> bool {
        let doubled = len.next_power_of_two().trailing_zeros().max(1);
        let end = self.used + (1 << doubled);
        if end > PAIRS {
            return false;
        }
        self.from[l as usize] = self.used as u32;
        self.size[l as usize] = doubled << BITS | self.len(l) as u32;
        self.used = end;
        true
    }

    /// Whether much of the table was left behind by lists that moved.
    pub(super) fn is_scattered(&self) -> bool {
        self.used > PAIRS / 4 * 3 && self.used - self.packed > PAIRS / 8
    }

    /// Put the lists side by side again: `each` calls what it is given with every literal that
    /// is watched, and then with those and their pairs. False when there is no room.
    #[must_use]
    pub(super) fn lay_out(
        &mut self,
        lits: usize,
        each: impl Fn(&mut dyn FnMut(Lit, Pair)),
    ) -> bool {
        self.clear(lits);
        each(&mut |l, _| self.size[l as usize] += 1);
        for l in 0..lits as Lit {
            let len = self.len(l);
            self.size[l as usize] = 0;
            if len > 0 && !self.make_room(l, len) {
                return false;
            }
        }
        self.packed = self.used;
        let mut fits = true;
        each(&mut |l, pair| fits &= self.push(l, pair));
        fits
    }
}
