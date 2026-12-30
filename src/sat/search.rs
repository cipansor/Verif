//! The search: decide, find what follows, learn from a conflict, go back.

use crate::sat::solver::{
    Answer, Budget, Clause, LEARNT, LENGTH, LITS, OPEN, RANK, SIZE, Solver, USED,
};
use crate::sat::{Lit, var};

/// Learnt clauses whose literals are from this few decisions are never dropped.
const PRECIOUS: u32 = 2;
/// Clauses are dropped after this many conflicts, and a little later each time.
const FIRST_CLEANING: u64 = 2000;
const LATER_BY: u64 = 500;
/// The search starts over no more often than this, and no less often than that.
const SHORTEST_RUN: u64 = 50;
const LONGEST_RUN: u64 = 1000;
/// After this many conflicts, and as many more each time, all variables are tried with the
/// other value first. A search that goes through one combination after another where there is
/// nothing to find gets out of there, and comes back later if it has to.
const TURN_ABOUT: u64 = 300;

/// How much worse than all learnt clauses the last ones have to be for it to start over.
/// Of the values tried on 140 queries of the frontend, this one needs the fewest conflicts.
const WORSE: f32 = 1.1;

/// What taking the next variable counts for, in clauses that are looked at in the same time.
/// Where most variables are in few clauses the search does little else after each new beginning.
const PER_CHOICE: u64 = 8;

impl Solver {
    /// Look for values that satisfy every clause.
    pub(crate) fn solve(&mut self, budget: &Budget) -> Answer {
        if self.contradiction {
            return Answer::Unsatisfiable;
        }
        if self.is_full() {
            return Answer::GaveUp;
        }
        #[cfg(feature = "std")]
        let mut checked = 0;
        let (mut conflicts, mut since) = (0u64, 0u64);
        let (mut cleaning, mut between) = (FIRST_CLEANING, FIRST_CLEANING);
        let (mut turning, mut before_turning) = (TURN_ABOUT, TURN_ABOUT);
        // How many decisions the learnt clauses are about, lately and all along. When the
        // recent ones are worse, the search is in a bad part.
        let (mut lately, mut overall) = (0f32, 0f32);
        loop {
            if let Some(conflict) = self.propagate() {
                if self.levels == 0 {
                    return Answer::Unsatisfiable;
                }
                conflicts += 1;
                since += 1;
                let (len, back, rank) = self.analyze(conflict);
                self.backtrack(back);
                let r = rank as f32;
                lately += (r - lately) / 32.0;
                overall += (r - overall) / (conflicts.min(8192) as f32);
                let first = self.learnt[0];
                if len == 1 {
                    self.assign(first, 0);
                } else if let Some(c) = self.attach_learnt(len, rank) {
                    self.assign(first, c);
                } else {
                    return Answer::GaveUp;
                }
                self.heap.decay();
                continue;
            }
            if self.visits > budget.visits || self.is_full() {
                return Answer::GaveUp;
            }
            #[cfg(feature = "std")]
            if let Some(deadline) = budget.deadline.filter(|_| self.visits >> 20 != checked) {
                checked = self.visits >> 20;
                if std::time::Instant::now() >= deadline {
                    return Answer::OutOfTime;
                }
            }
            // Where all of them are bad for long enough the last ones are no worse than the rest.
            let is_bad = since >= SHORTEST_RUN && lately > WORSE * overall;
            let is_turn = conflicts >= turning;
            if is_bad || since >= LONGEST_RUN || is_turn {
                since = 0;
                lately = overall;
                self.backtrack(0);
            }
            if is_turn {
                before_turning += TURN_ABOUT;
                turning = conflicts + before_turning;
                self.phase[..self.vars].iter_mut().for_each(|p| *p ^= 1);
            }
            if conflicts >= cleaning {
                between += LATER_BY;
                cleaning = conflicts + between;
                self.clean();
            } else if self.is_scattered() {
                self.lay_out();
            }
            let next = loop {
                self.visits += PER_CHOICE;
                match self.heap.pop() {
                    Some(v) if self.value[2 * v as usize] == OPEN => break v,
                    Some(_) => {}
                    None => return Answer::Satisfiable,
                }
            };
            self.level_at[self.levels] = self.trail_len as u32;
            self.levels += 1;
            self.assign(next << 1 | u32::from(self.phase[next as usize]), 0);
        }
    }

    /// The clause that explains a conflict: of all decisions, only what is needed, and one
    /// literal of the last. Gives its length, the level to go back to, and its rank.
    fn analyze(&mut self, conflict: Clause) -> (usize, usize, u32) {
        let mut len = 1;
        let mut open = 0;
        let mut at = self.trail_len;
        let mut clause = conflict;
        let mut resolved = None;
        let first = loop {
            if self.words[clause + SIZE] & LEARNT != 0 {
                self.words[clause + SIZE] |= USED;
            }
            for i in clause + LITS..clause + LITS + self.length(clause) {
                let l = self.words[i];
                let v = var(l);
                if Some(l) == resolved || self.seen[v] != 0 || self.level[v] == 0 {
                    continue;
                }
                self.seen[v] = 1;
                self.heap.bump(v, self.vars);
                if self.level[v] as usize == self.levels {
                    open += 1;
                } else {
                    self.learnt[len] = l;
                    len += 1;
                }
            }
            let l = loop {
                at -= 1;
                if self.seen[var(self.trail[at])] != 0 {
                    break self.trail[at];
                }
            };
            self.seen[var(l)] = 0;
            open -= 1;
            if open == 0 {
                break l;
            }
            resolved = Some(l);
            clause = self.reason[var(l)] as usize;
        };
        self.learnt[0] = first ^ 1;

        // Leave out what the rest implies.
        let mut marked = len - 1;
        let mut levels = 0;
        for i in 1..len {
            self.marked[i - 1] = self.learnt[i];
            levels |= self.level_bit(self.learnt[i]);
        }
        let mut kept = 1;
        for i in 1..len {
            let l = self.learnt[i];
            if self.reason[var(l)] == 0 || !self.implied(l, levels, &mut marked) {
                self.learnt[kept] = l;
                kept += 1;
            }
        }
        for i in 0..marked {
            self.seen[var(self.marked[i])] = 0;
        }
        let len = kept;

        // The second literal is the one that is undone last.
        let level = |s: &Solver, i: usize| s.level[var(s.learnt[i])];
        let mut back = 0;
        if len > 1 {
            let last = (1..len).max_by_key(|&i| level(self, i)).expect("a literal");
            self.learnt.swap(1, last);
            back = level(self, 1) as usize;
        }
        self.level_stamp = self.level_stamp.wrapping_add(1);
        if self.level_stamp == 0 {
            self.level_seen.fill(0);
            self.level_stamp = 1;
        }
        let mut rank = 0;
        for i in 0..len {
            let l = level(self, i) as usize;
            if self.level_seen[l] != self.level_stamp {
                self.level_seen[l] = self.level_stamp;
                rank += 1;
            }
        }
        (len, back, rank)
    }

    /// One of 32 sets the levels are divided into.
    fn level_bit(&self, l: Lit) -> u32 {
        1 << (self.level[var(l)] % 32)
    }

    /// Whether a literal follows from others that are seen, whose levels are in `levels`.
    fn implied(&mut self, l: Lit, levels: u32, marked: &mut usize) -> bool {
        let before = *marked;
        self.stack[0] = l;
        let mut n = 1;
        while n > 0 {
            n -= 1;
            let l = self.stack[n];
            let c = self.reason[var(l)] as usize;
            for i in c + LITS..c + LITS + self.length(c) {
                let q = self.words[i];
                let v = var(q);
                if v == var(l) || self.seen[v] != 0 || self.level[v] == 0 {
                    continue;
                }
                if self.reason[v] == 0 || self.level_bit(q) & levels == 0 {
                    for k in before..*marked {
                        self.seen[var(self.marked[k])] = 0;
                    }
                    *marked = before;
                    return false;
                }
                self.seen[v] = 1;
                self.marked[*marked] = q;
                *marked += 1;
                self.stack[n] = q;
                n += 1;
            }
        }
        true
    }

    fn attach_learnt(&mut self, len: usize, rank: u32) -> Option<Clause> {
        self.attach(len, LEARNT | USED, rank).or_else(|| {
            self.clean();
            self.attach(len, LEARNT | USED, rank)
        })
    }

    /// The variable a clause forced, if one is still assigned because of it.
    fn forced(&self, c: Clause) -> Option<usize> {
        let watched = [self.words[c + LITS], self.words[c + LITS + 1]];
        watched.into_iter().map(var).find(|&v| self.reason[v] as usize == c)
    }

    /// Drop the half of the learnt clauses that are about the most decisions.
    pub(super) fn clean(&mut self) {
        const RANKS: usize = 64;
        let candidate = |s: &Solver, c: Clause| {
            let size = s.words[c + SIZE];
            let old = size & LEARNT != 0 && size & USED == 0 && s.words[c + RANK] > PRECIOUS;
            old && s.forced(c).is_none()
        };
        let mut of_rank = [0u32; RANKS];
        let mut c = 1;
        while c < self.used {
            if candidate(self, c) {
                of_rank[(self.words[c + RANK] as usize).min(RANKS - 1)] += 1;
            }
            c += LITS + self.length(c);
        }
        let mut quota = of_rank.iter().sum::<u32>().div_ceil(2);
        for n in of_rank.iter_mut().rev() {
            *n = (*n).min(quota);
            quota -= *n;
        }
        // Move the rest together, and tell those that refer to them.
        let (mut c, mut to) = (1, 1);
        while c < self.used {
            let end = c + LITS + self.length(c);
            let rank = (self.words[c + RANK] as usize).min(RANKS - 1);
            if candidate(self, c) && of_rank[rank] > 0 {
                of_rank[rank] -= 1;
            } else {
                if let Some(v) = self.forced(c) {
                    self.reason[v] = to as u32;
                }
                self.words.copy_within(c..end, to);
                self.words[to + SIZE] &= LEARNT | LENGTH;
                to += end - c;
            }
            c = end;
        }
        self.used = to;
        self.lay_out();
    }
}
