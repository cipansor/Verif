//! The clauses, and what follows from an assignment.

use crate::sat::heap::Heap;
use crate::sat::watch::{Pair, Watches, pair};
use crate::sat::{GATES, Lit, VARS, WORDS, var};
use crate::table::{Table, constructor};

/// Where a clause starts in the arena. Zero is no clause.
pub(super) type Clause = usize;

/// A clause is these words and then its literals. The first two literals are watched: when
/// one becomes false the clause is looked at.
pub(super) const SIZE: usize = 0;
pub(super) const RANK: usize = 1;
pub(super) const LITS: usize = 2;

/// In the size of a clause: it was learnt, and it was used since the last clean-up.
pub(super) const LEARNT: u32 = 1 << 31;
pub(super) const USED: u32 = 1 << 30;
pub(super) const LENGTH: u32 = USED - 1;

/// What a literal is. Its negation is the other of the last two.
pub(super) const OPEN: u8 = 0;
pub(super) const YES: u8 = 1;
pub(super) const NO: u8 = 2;

pub(crate) struct Solver {
    pub(super) words: Table<u32, WORDS>,
    pub(super) used: usize,
    watches: Watches,
    pub(super) value: Table<u8, { 2 * VARS }>,
    pub(super) vars: usize,

    /// The assigned literals in order, and where each decision level starts.
    pub(super) trail: Table<u32, VARS>,
    pub(super) trail_len: usize,
    pub(super) level_at: Table<u32, VARS>,
    pub(super) levels: usize,
    /// The first literal whose consequences are not known yet.
    pub(super) head: usize,
    pub(super) level: Table<u32, VARS>,
    /// The clause that forced a variable.
    pub(super) reason: Table<u32, VARS>,
    /// The sign a variable had last, to try again.
    pub(super) phase: Table<u8, VARS>,
    pub(super) heap: Heap,

    pub(super) seen: Table<u8, VARS>,
    pub(super) learnt: Table<u32, VARS>,
    pub(super) stack: Table<u32, VARS>,
    pub(super) marked: Table<u32, VARS>,
    pub(super) level_seen: Table<u32, VARS>,
    pub(super) level_stamp: u32,

    /// Gates by kind and inputs, each with the query it is from.
    pub(super) gate: Table<u64, GATES>,
    pub(super) output: Table<u64, GATES>,
    pub(super) stamp: u32,

    /// Clauses looked at.
    pub(super) visits: u64,
    /// True when two clauses contradict each other without any decision.
    pub(super) contradiction: bool,
    full: bool,
}

/// What the search found.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Answer {
    Satisfiable,
    Unsatisfiable,
    GaveUp,
    #[cfg_attr(not(feature = "std"), allow(dead_code))]
    OutOfTime,
}

/// When to give up.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Budget {
    /// The clauses that may be looked at. A count, so an answer does not depend on the
    /// machine.
    pub(crate) visits: u64,
    #[cfg(feature = "std")]
    pub(crate) deadline: Option<std::time::Instant>,
}

impl Budget {
    /// The same with another limit on the clauses.
    pub(crate) fn with(mut self, visits: u64) -> Budget {
        self.visits = visits;
        self
    }
}

impl Default for Budget {
    fn default() -> Budget {
        Budget {
            visits: if cfg!(feature = "std") { 500_000_000 } else { 20_000_000 },
            #[cfg(feature = "std")]
            deadline: None,
        }
    }
}

impl Solver {
    constructor! {
        pub(crate) fn new() -> Solver {
            Solver {
                words: Table::new(0),
                used: 0,
                watches: Watches::new(),
                value: Table::new(OPEN),
                vars: 0,
                trail: Table::new(0),
                trail_len: 0,
                level_at: Table::new(0),
                levels: 0,
                head: 0,
                level: Table::new(0),
                reason: Table::new(0),
                phase: Table::new(0),
                heap: Heap::new(),
                seen: Table::new(0),
                learnt: Table::new(0),
                stack: Table::new(0),
                marked: Table::new(0),
                level_seen: Table::new(0),
                level_stamp: 0,
                gate: Table::new(0),
                output: Table::new(0),
                stamp: 0,
                visits: 0,
                contradiction: false,
                full: false,
            }
        }
    }

    /// Start over with no clauses, and only the constant.
    pub(crate) fn reset(&mut self) {
        let n = self.vars;
        self.watches.clear(2 * n);
        self.value[..2 * n].fill(OPEN);
        self.phase[..n].fill(0);
        self.reason[..n].fill(0);
        self.heap.reset(n);
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.output.fill(0);
            self.stamp = 1;
        }
        // A clause is never at zero.
        self.used = 1;
        self.trail_len = 0;
        self.levels = 0;
        self.head = 0;
        self.visits = 0;
        self.contradiction = false;
        self.full = false;
        self.vars = 1;
        self.value[0] = YES;
        self.value[1] = NO;
        self.level[0] = 0;
    }

    /// Whether the formula did not fit. Nothing the solver says counts then.
    pub(crate) fn is_full(&self) -> bool {
        self.full
    }

    /// A new variable, as its literal.
    pub(crate) fn fresh(&mut self) -> Lit {
        if self.vars == VARS {
            self.full = true;
            return 0;
        }
        let v = self.vars;
        self.vars += 1;
        // False is tried first: most bits of most inputs that matter are zero.
        self.phase[v] = 1;
        self.heap.insert(v as u32);
        (v as u32) << 1
    }

    /// Whether a literal is tried as true first.
    pub(super) fn is_likely(&self, l: Lit) -> bool {
        u32::from(self.phase[var(l)]) == l & 1
    }

    /// Try this value of a literal first.
    pub(crate) fn prefer(&mut self, l: Lit, value: bool) {
        self.phase[var(l)] = u8::from(!value) ^ (l & 1) as u8;
    }

    pub(crate) fn is_set(&self, l: Lit) -> bool {
        self.value[l as usize] == YES
    }

    /// Forget the values that were found, so that more can be required of them.
    pub(crate) fn go_back(&mut self) {
        self.backtrack(0);
    }

    /// Require one of some literals. Not while there are values that were decided.
    pub(crate) fn add(&mut self, lits: &[Lit]) {
        debug_assert_eq!(self.levels, 0);
        let mut n = 0;
        for &l in lits {
            let kept = &self.learnt[..n];
            if self.value[l as usize] == YES || kept.contains(&(l ^ 1)) {
                return;
            }
            if self.value[l as usize] == OPEN && !kept.contains(&l) {
                self.learnt[n] = l;
                n += 1;
            }
        }
        match n {
            0 => self.contradiction = true,
            1 => self.assign(self.learnt[0], 0),
            _ => self.full |= self.attach(n, 0, 0).is_none(),
        }
    }

    /// Store the first `len` literals of `learnt`, two or more, as a clause. `None` when
    /// there is no room.
    pub(super) fn attach(&mut self, len: usize, flags: u32, rank: u32) -> Option<Clause> {
        let c = self.used;
        let end = c + LITS + len;
        if end > WORDS {
            return None;
        }
        self.words[c + SIZE] = len as u32 | flags;
        self.words[c + RANK] = rank;
        self.words[c + LITS..end].copy_from_slice(&self.learnt[..len]);
        let [(a, x), (b, y)] = watched_by(&self.words[..], c);
        if !self.watches.push(a, x) {
            return None;
        }
        if !self.watches.push(b, y) {
            self.watches.cut(a, self.watches.len(a) - 1);
            return None;
        }
        self.used = end;
        Some(c)
    }

    /// Put the lists of all clauses side by side again.
    pub(super) fn lay_out(&mut self) {
        let (words, used) = (&self.words, self.used);
        self.full |= !self.watches.lay_out(2 * self.vars, |put| {
            let mut c = 1;
            while c < used {
                watched_by(&words[..], c).into_iter().for_each(|(l, pair)| put(l, pair));
                c += LITS + (words[c + SIZE] & LENGTH) as usize;
            }
        });
    }

    pub(super) fn is_scattered(&self) -> bool {
        self.watches.is_scattered()
    }

    pub(super) fn length(&self, c: Clause) -> usize {
        (self.words[c + SIZE] & LENGTH) as usize
    }

    pub(super) fn assign(&mut self, l: Lit, reason: Clause) {
        self.value[l as usize] = YES;
        self.value[(l ^ 1) as usize] = NO;
        let v = var(l);
        self.level[v] = self.levels as u32;
        self.reason[v] = reason as u32;
        self.trail[self.trail_len] = l;
        self.trail_len += 1;
    }

    /// Assign everything that follows from what is assigned. A clause that is false then
    /// is a conflict.
    pub(super) fn propagate(&mut self) -> Option<Clause> {
        while self.head < self.trail_len {
            let falsified = self.trail[self.head] ^ 1;
            self.head += 1;
            let from = self.watches.from(falsified);
            let end = from + self.watches.len(falsified);
            // Those that go on watching it move up to the first of those that do not.
            let mut kept = from;
            let mut conflict = None;
            let mut i = from;
            while i < end {
                self.visits += 1;
                let (clause, beside) = self.watches.at(i);
                i += 1;
                if self.value[beside as usize] == YES {
                    self.watches.put(kept, pair(clause, beside));
                    kept += 1;
                    continue;
                }
                let c = clause / 2;
                let mut other = beside;
                if clause & 1 == 0 {
                    let k = usize::from(self.words[c + LITS] != falsified);
                    other = self.words[c + LITS + 1 - k];
                    let last = c + LITS + self.length(c);
                    let is_free = |i: &usize| self.value[self.words[*i] as usize] != NO;
                    let free = match self.value[other as usize] {
                        YES => None,
                        _ => (c + LITS + 2..last).find(is_free),
                    };
                    if let Some(i) = free {
                        // Watch that one from now on.
                        let l = self.words[i];
                        self.words[i] = falsified;
                        self.words[c + LITS + k] = l;
                        // Without the room for it no answer counts but that there is none.
                        self.full |= !self.watches.push(l, pair(clause, other));
                        continue;
                    }
                }
                self.watches.put(kept, pair(clause, other));
                kept += 1;
                match self.value[other as usize] {
                    YES => {}
                    NO => {
                        conflict = Some(c);
                        break;
                    }
                    _ => self.assign(other, c),
                }
            }
            self.watches.shift(i, end, kept);
            self.watches.cut(falsified, kept + end - i - from);
            if conflict.is_some() {
                self.head = self.trail_len;
                return conflict;
            }
        }
        None
    }

    /// Undo every decision above a level.
    pub(super) fn backtrack(&mut self, level: usize) {
        if self.levels <= level {
            return;
        }
        let keep = self.level_at[level] as usize;
        for i in (keep..self.trail_len).rev() {
            let l = self.trail[i];
            self.value[l as usize] = OPEN;
            self.value[(l ^ 1) as usize] = OPEN;
            self.reason[var(l)] = 0;
            self.phase[var(l)] = (l & 1) as u8;
            self.heap.insert(l >> 1);
        }
        self.trail_len = keep;
        self.head = keep;
        self.levels = level;
    }
}

/// The two literals that watch a clause, each with what is on its list for it.
fn watched_by(words: &[u32], c: Clause) -> [(Lit, Pair); 2] {
    let [a, b] = [words[c + LITS], words[c + LITS + 1]];
    let clause = 2 * c + usize::from(words[c + SIZE] & LENGTH == 2);
    [(a, pair(clause, b)), (b, pair(clause, a))]
}
