//! The CDCL search: propagation, first-UIP learning, and clause-database reduction.

use crate::sat::cnf::Cnf;
use crate::sat::limits::{MAX_CLAUSES, MAX_CONFLICTS, MAX_LITS, MAX_OCC, MAX_VARS};
use crate::sat::lit::{Lit, Sat, Var};

pub(super) const NO_CLAUSE: u32 = u32::MAX;

/// A CDCL SAT solver.
pub struct Solver {
    pub(super) lits: [u32; MAX_LITS],
    pub(super) c_start: [u32; MAX_CLAUSES],
    pub(super) c_len: [u32; MAX_CLAUSES],
    pub(super) c_act: [f32; MAX_CLAUSES],
    c_learnt: [bool; MAX_CLAUSES],
    pub(super) n_clauses: usize,
    pub(super) n_lits: usize,

    pub(super) n_vars: usize,
    /// 0 unassigned, 1 true, 2 false.
    pub(super) assign: [u8; MAX_VARS],
    level: [u32; MAX_VARS],
    pub(super) reason: [u32; MAX_VARS],
    phase: [bool; MAX_VARS],
    activity: [f32; MAX_VARS],

    /// Occurrence lists over the non-learnt clauses, indexed by literal.
    ///
    /// A flat `occ` array plus per-literal `(start, len)` spans, so literal `l`'s clauses
    /// are `occ[occ_start[l] .. occ_start[l] + occ_len[l]]`. The previous scheme kept one
    /// shared array with a per-literal *count* but no per-literal *offset*, so two literals'
    /// entries overlapped and overwrote each other; the solver then missed unit
    /// propagations and reported `Sat` for unsatisfiable queries. The differential tests
    /// caught it.
    occ: [u32; MAX_OCC],
    occ_start: [u32; 2 * MAX_VARS + 1],
    occ_len: [u32; 2 * MAX_VARS],
    /// Scratch cursor used only while filling `occ`.
    occ_cursor: [u32; 2 * MAX_VARS],
    /// Scratch for [`Solver::reduce_db`]. These are fields, not locals, so the arrays live
    /// in the `Solver`'s storage rather than on the caller's stack: two `MAX_CLAUSES`-sized
    /// arrays are ~290 KB, which was enough to overflow a 2 MB test-thread stack.
    red_cand: [(f32, u32); MAX_CLAUSES],
    /// Scratch for [`Solver::compact`]: which clauses survive, and their new ids.
    keep: [bool; MAX_CLAUSES],
    remap: [u32; MAX_CLAUSES],

    pub(super) trail: [u32; MAX_VARS],
    pub(super) trail_lim: [u32; MAX_VARS + 1],
    pub(super) trail_n: usize,
    pub(super) n_levels: usize,
    pub(super) qhead: usize,

    var_inc: f32,
    clause_inc: f32,
    budget_hit: bool,
    conflicts: u64,
    decisions: u64,
    propagations: u64,
}

impl Solver {
    // Built by the compiler into a static, so nothing this size is ever on a stack.
    #[allow(unknown_lints, clippy::large_unopt_stack_frames)]
    pub(super) const fn new() -> Solver {
        Solver {
            lits: [0; MAX_LITS],
            c_start: [0; MAX_CLAUSES],
            c_len: [0; MAX_CLAUSES],
            c_act: [0.0; MAX_CLAUSES],
            c_learnt: [false; MAX_CLAUSES],
            n_clauses: 0,
            n_lits: 0,
            n_vars: 0,
            assign: [0; MAX_VARS],
            level: [0; MAX_VARS],
            reason: [NO_CLAUSE; MAX_VARS],
            phase: [false; MAX_VARS],
            activity: [0.0; MAX_VARS],
            occ: [0; MAX_OCC],
            occ_start: [0; 2 * MAX_VARS + 1],
            occ_len: [0; 2 * MAX_VARS],
            occ_cursor: [0; 2 * MAX_VARS],
            red_cand: [(0.0, 0); MAX_CLAUSES],
            keep: [false; MAX_CLAUSES],
            remap: [0; MAX_CLAUSES],
            trail: [0; MAX_VARS],
            trail_lim: [0; MAX_VARS + 1],
            trail_n: 0,
            n_levels: 0,
            qhead: 0,
            var_inc: 1.0,
            clause_inc: 1.0,
            budget_hit: false,
            conflicts: 0,
            decisions: 0,
            propagations: 0,
        }
    }

    /// Conflicts seen by the last solve, for diagnostics.
    pub fn n_conflicts(&self) -> u64 {
        self.conflicts
    }
    /// Decisions made by the last solve.
    pub fn n_decisions(&self) -> u64 {
        self.decisions
    }
    /// Propagations performed by the last solve.
    pub fn n_propagations(&self) -> u64 {
        self.propagations
    }
    /// Number of variables the solver was given.
    pub fn n_vars(&self) -> usize {
        self.n_vars
    }

    /// The value of a variable in the last model, or `None` if unassigned.
    pub fn model_value(&self, v: Var) -> Option<bool> {
        match self.assign[v.0 as usize] {
            0 => None,
            1 => Some(true),
            _ => Some(false),
        }
    }

    /// Clear the solver for a new query, in place.
    ///
    /// Deliberately does not do `*self = Solver::new()`: that materialises a ~2 MB temporary
    /// on the stack, and a test thread's stack is 2 MB, so the first query overflowed the
    /// stack. This is the same reason `smt::Ctx::reset` avoids `*self = Ctx::new()`.
    ///
    /// Only the state that *persists between queries* is cleared. The clause arrays
    /// (`lits`, `c_start`, `c_len`, `c_act`, `c_learnt`, `watch0`, `watch1`) are written by
    /// index as clauses are added and are never read past `n_clauses`, so they need no
    /// clearing; the watch *list* is rebuilt from `watch_head` on attach.
    pub(super) fn reset(&mut self) {
        self.n_clauses = 0;
        self.n_lits = 0;
        self.n_vars = 0;
        self.trail_n = 0;
        self.n_levels = 0;
        self.qhead = 0;
        self.var_inc = 1.0;
        self.clause_inc = 1.0;
        self.budget_hit = false;
        self.conflicts = 0;
        self.decisions = 0;
        self.propagations = 0;
        // Per-variable state must be cleared: a variable index is reused from 0 each query,
        // so a stale assignment would be read as if it belonged to the new query.
        self.assign.fill(0);
        self.level.fill(0);
        self.reason.fill(NO_CLAUSE);
        self.phase.fill(false);
        self.activity.fill(0.0);
    }

    pub(super) fn add_clause(&mut self, lits: &[u32], learnt: bool) -> u32 {
        if self.n_clauses >= MAX_CLAUSES || self.n_lits + lits.len() > MAX_LITS {
            // A learnt clause that does not fit is not fatal: drop the low-value learnt
            // clauses and try again. Without this the literal arena fills with learnt
            // clauses that are never freed, and a query the solver could still decide is
            // reported `Unknown`. Original clauses are never dropped, so the retry cannot
            // make the formula weaker.
            if learnt && self.n_clauses < MAX_CLAUSES {
                self.reduce_db();
                if self.n_lits + lits.len() <= MAX_LITS {
                    // fall through and append
                } else {
                    self.budget_hit = true;
                    return NO_CLAUSE;
                }
            } else {
                self.budget_hit = true;
                return NO_CLAUSE;
            }
        }
        let id = self.n_clauses as u32;
        let start = self.n_lits as u32;
        for &l in lits {
            self.lits[self.n_lits] = l;
            self.n_lits += 1;
        }
        let ci = id as usize;
        self.c_start[ci] = start;
        self.c_len[ci] = lits.len() as u32;
        self.c_act[ci] = if learnt { self.clause_inc } else { 0.0 };
        self.c_learnt[ci] = learnt;
        self.n_clauses += 1;
        id
    }

    /// Build the occurrence lists from the clauses loaded so far.
    ///
    /// Learnt clauses are excluded: they are asserted at a level and are never a unit
    /// propagation source for a *later* assignment, so including them only costs work.
    /// Every literal is walked once to count, once to prefix-sum, once to place.
    pub(super) fn build_occ(&mut self) {
        self.occ_len.fill(0);
        self.occ_cursor.fill(0);
        for id in 0..self.n_clauses {
            let len = self.c_len[id];
            if len < 2 {
                continue;
            }
            let start = self.c_start[id] as usize;
            for j in 0..len as usize {
                let l = self.lits[start + j] as usize;
                self.occ_len[l] += 1;
            }
        }
        let mut acc = 0u32;
        for l in 0..2 * MAX_VARS {
            self.occ_start[l] = acc;
            acc += self.occ_len[l];
        }
        self.occ_start[2 * MAX_VARS] = acc;
        if acc as usize > MAX_OCC {
            // Clamping would silently drop occurrences and make the solver unsound, so
            // record the overflow instead and let `solve` report `Unknown`.
            self.budget_hit = true;
            return;
        }
        for l in 0..2 * MAX_VARS {
            self.occ_cursor[l] = self.occ_start[l];
        }
        for id in 0..self.n_clauses {
            let len = self.c_len[id];
            if len < 2 {
                continue;
            }
            let start = self.c_start[id] as usize;
            for j in 0..len as usize {
                let l = self.lits[start + j] as usize;
                let c = self.occ_cursor[l] as usize;
                self.occ[c] = id as u32;
                self.occ_cursor[l] += 1;
            }
        }
    }

    /// 1 true, 0 false, -1 unassigned.
    fn value_lit(&self, l: Lit) -> i8 {
        match self.assign[l.var().0 as usize] {
            0 => -1,
            1 => {
                if l.sign() {
                    0
                } else {
                    1
                }
            }
            _ => {
                if l.sign() {
                    1
                } else {
                    0
                }
            }
        }
    }

    pub(super) fn enqueue(&mut self, l: Lit, reason: u32) -> bool {
        let v = l.var().0 as usize;
        if self.trail_n >= MAX_VARS {
            self.budget_hit = true;
            return false;
        }
        self.assign[v] = if l.sign() { 2 } else { 1 };
        self.level[v] = self.n_levels as u32;
        self.reason[v] = reason;
        self.phase[v] = !l.sign();
        self.trail[self.trail_n] = l.0;
        self.trail_n += 1;
        true
    }

    fn bump_var(&mut self, v: usize) {
        self.activity[v] += self.var_inc;
        if self.activity[v] > 1e30 {
            for a in self.activity.iter_mut() {
                *a *= 1e-30;
            }
            self.var_inc *= 1e-30;
        }
    }

    /// Propagate pending assignments. Returns the conflicting clause id, or [`NO_CLAUSE`].
    ///
    /// For each clause containing the falsified literal, rescan it. If it is satisfied, do
    /// nothing; if it has exactly one unassigned literal, assign it; if it has none, that
    /// clause is the conflict. Rescanning is O(clause length) per occurrence rather than
    /// O(1) like two-watched-literal propagation, but it has no per-literal bookkeeping to
    /// corrupt and the bit-blasted clauses are short.
    fn propagate(&mut self) -> u32 {
        while self.qhead < self.trail_n {
            let l = Lit(self.trail[self.qhead]);
            self.qhead += 1;
            self.propagations += 1;
            let li = l.not().idx();
            let s = self.occ_start[li] as usize;
            let n = self.occ_len[li] as usize;
            for k in 0..n {
                let id = self.occ[s + k];
                let ci = id as usize;
                let len = self.c_len[ci] as usize;
                let start = self.c_start[ci] as usize;
                let mut unassigned = 0u32;
                let mut nun = 0u32;
                let mut satisfied = false;
                for j in 0..len {
                    let q = Lit(self.lits[start + j]);
                    match self.value_lit(q) {
                        1 => {
                            satisfied = true;
                            break;
                        }
                        -1 => {
                            nun += 1;
                            unassigned = q.0;
                        }
                        _ => {}
                    }
                }
                if satisfied {
                    continue;
                }
                if nun == 0 {
                    return id;
                }
                if nun == 1 && !self.enqueue(Lit(unassigned), id) {
                    return NO_CLAUSE;
                }
            }
        }
        NO_CLAUSE
    }

    fn pick_branch(&self) -> Option<Var> {
        let mut best: Option<usize> = None;
        let mut best_act = -1.0f32;
        for v in 0..self.n_vars {
            if self.assign[v] != 0 {
                continue;
            }
            if self.activity[v] > best_act {
                best_act = self.activity[v];
                best = Some(v);
            }
        }
        best.map(|v| Var(v as u32))
    }

    /// Analyze a conflict into a 1UIP learnt clause.
    ///
    /// Returns `(len, backjump_level)`, with the asserting literal in `out[0]` and the
    /// highest-level literal of the rest in `out[1]`, so the clause is unit after the
    /// backjump and the solver can enqueue `out[0]`.
    ///
    /// `out[0]` is the *negation* of the 1UIP literal on the trail. The conflict proves the
    /// 1UIP cannot hold, so the learnt clause asserts its opposite; taking the trail literal
    /// un-negated produces a clause that re-asserts the assignment that just conflicted, and
    /// the solver then reports `Unsat` for satisfiable formulas. `tests/sat_engine.rs` is the
    /// check that catches that.
    fn analyze(
        &mut self,
        conflict: u32,
        out: &mut [u32; MAX_VARS],
        seen: &mut [bool; MAX_VARS],
        touched: &mut [u32; MAX_VARS],
    ) -> (usize, u32) {
        // `out[0]` is reserved for the 1UIP, so the other literals start at 1.
        let mut n = 1usize;
        let mut ntouch = 0usize;
        let mut path_c = 0usize;
        let mut resolved = u32::MAX;
        let mut clause = conflict;
        let mut idx = self.trail_n;
        let mut uip = 0u32;

        loop {
            let start = self.c_start[clause as usize] as usize;
            let len = self.c_len[clause as usize] as usize;
            for j in 0..len {
                let l = Lit(self.lits[start + j]);
                if l.0 == resolved {
                    // The literal this clause propagated; it was already accounted for.
                    continue;
                }
                let v = l.var().0 as usize;
                if !seen[v] && self.level[v] > 0 {
                    seen[v] = true;
                    if ntouch < MAX_VARS {
                        touched[ntouch] = v as u32;
                        ntouch += 1;
                    }
                    self.bump_var(v);
                    if self.level[v] == self.n_levels as u32 {
                        path_c += 1;
                    } else {
                        out[n] = l.0;
                        n += 1;
                    }
                }
            }
            // Walk the trail newest-first to the next literal still on the conflict path.
            while idx > 0 && !seen[Lit(self.trail[idx - 1]).var().0 as usize] {
                idx -= 1;
            }
            if idx == 0 {
                // Unreachable for a genuine conflict: the conflict clause's own literal is
                // always on the trail. Stop rather than index out of bounds.
                break;
            }
            idx -= 1;
            let p = Lit(self.trail[idx]);
            let v = p.var().0 as usize;
            seen[v] = false;
            resolved = p.0;
            uip = p.0;
            path_c -= 1;
            if path_c == 0 {
                break;
            }
            clause = self.reason[v];
            if clause == NO_CLAUSE {
                // A decision literal is the end of the path.
                break;
            }
        }

        // Clear every flag this call set, so the next `analyze` starts clean.
        for i in 0..ntouch {
            seen[touched[i] as usize] = false;
        }

        // The learnt clause asserts the opposite of the 1UIP.
        out[0] = uip ^ 1;
        if n == 1 {
            return (1, 0);
        }
        // Backjump to the highest level among the rest, and make it the second literal so
        // the clause is watched/asserting there.
        let mut best = 1usize;
        let mut best_lv = self.level[Lit(out[1]).var().0 as usize];
        for (i, &lit) in out.iter().enumerate().take(n).skip(2) {
            let lv = self.level[Lit(lit).var().0 as usize];
            if lv > best_lv {
                best_lv = lv;
                best = i;
            }
        }
        out.swap(1, best);
        (n, best_lv)
    }

    fn backtrack(&mut self, level: u32) {
        if self.n_levels <= level as usize {
            return;
        }
        let bound = self.trail_lim[level as usize + 1] as usize;
        let mut i = self.trail_n;
        while i > bound {
            i -= 1;
            let v = Lit(self.trail[i]).var().0 as usize;
            self.assign[v] = 0;
            self.reason[v] = NO_CLAUSE;
        }
        self.trail_n = bound;
        self.qhead = bound;
        self.n_levels = level as usize;
    }

    /// Drop low-activity learnt clauses, then compact the clause arena.
    ///
    /// A clause is kept if it is an original clause, is currently a propagation reason, or
    /// is among the higher-activity half of the learnt clauses. Everything else is removed
    /// and the surviving literals are moved down, so the space is actually reclaimed.
    ///
    /// Tombstoning alone is not enough: a tombstoned clause keeps its literals in the
    /// arena, so a search that learns many clauses exhausts `MAX_LITS` and reports
    /// `Unknown` even though most of those clauses are worthless.
    pub(super) fn reduce_db(&mut self) {
        self.keep.fill(false);
        for id in 0..self.n_clauses {
            if !self.c_learnt[id] {
                self.keep[id] = true;
            }
        }
        // Anything currently justifying a trail assignment must survive, or the trail would
        // no longer be justified and `analyze` would follow a reason to a removed clause.
        for t in 0..self.trail_n {
            let v = Lit(self.trail[t]).var().0 as usize;
            let r = self.reason[v];
            if r != NO_CLAUSE {
                self.keep[r as usize] = true;
            }
        }
        let mut m = 0usize;
        for id in 0..self.n_clauses {
            if self.c_learnt[id] && !self.keep[id] {
                self.red_cand[m] = (self.c_act[id], id as u32);
                m += 1;
            }
        }
        if m < 4 {
            return;
        }
        for i in 1..m {
            let key = self.red_cand[i];
            let mut j = i;
            while j > 0 && self.red_cand[j - 1].0 < key.0 {
                self.red_cand[j] = self.red_cand[j - 1];
                j -= 1;
            }
            self.red_cand[j] = key;
        }
        // Keep the more active half of the removable clauses.
        for k in 0..(m / 2) {
            let id = self.red_cand[k].1;
            self.keep[id as usize] = true;
        }
        self.compact();
    }

    /// Re-layout the clause arena, keeping only the clauses `self.keep` marks.
    ///
    /// Ids change, so `reason` is remapped and the occurrence lists are rebuilt. Literals
    /// are copied forward (destination never past source, because ids only shrink), so this
    /// works in place.
    fn compact(&mut self) {
        let mut new_n = 0u32;
        for id in 0..self.n_clauses {
            if self.keep[id] {
                self.remap[id] = new_n;
                new_n += 1;
            } else {
                self.remap[id] = NO_CLAUSE;
            }
        }
        let mut new_lits = 0u32;
        for id in 0..self.n_clauses {
            if !self.keep[id] {
                continue;
            }
            let ni = self.remap[id] as usize;
            let start = self.c_start[id] as usize;
            let len = self.c_len[id] as usize;
            let dst = new_lits as usize;
            if dst != start {
                for j in 0..len {
                    self.lits[dst + j] = self.lits[start + j];
                }
            }
            self.c_start[ni] = new_lits;
            self.c_len[ni] = len as u32;
            self.c_act[ni] = self.c_act[id];
            self.c_learnt[ni] = self.c_learnt[id];
            new_lits += len as u32;
        }
        self.n_clauses = new_n as usize;
        self.n_lits = new_lits as usize;
        for v in 0..self.n_vars {
            let r = self.reason[v];
            if r != NO_CLAUSE {
                self.reason[v] = self.remap[r as usize];
            }
        }
        self.build_occ();
    }

    pub(super) fn load(&mut self, cnf: &Cnf) {
        self.n_vars = cnf.n_vars;
        for id in 0..cnf.n_clauses {
            let (start, len) = cnf.spans[id];
            let lits = &cnf.clauses[start as usize..(start + len) as usize];
            self.add_clause(lits, false);
        }
    }

    /// Solve. The clauses must already be loaded via `Solver::load`.
    pub fn solve(&mut self) -> Sat {
        self.build_occ();
        if self.budget_hit {
            return Sat::Unknown;
        }
        // Seed unit clauses onto the trail before searching.
        //
        // Without this the search starts with nothing assigned, so a formula whose only
        // force is a unit clause -- including the trivial `[l] ∧ [¬l]` that an asserted
        // constant produces -- looks satisfiable and the solver returns `Sat` for an
        // unsatisfiable query. That is a *wrong verdict*, not a missed optimisation, so it
        // is done here rather than left to propagation: watched literals only fire when a
        // literal is falsified, and a unit clause has no second literal to watch.
        for id in 0..self.n_clauses {
            match self.c_len[id] {
                0 => return Sat::Unsat,
                1 => {
                    let l = Lit(self.lits[self.c_start[id] as usize]);
                    match self.value_lit(l) {
                        0 => return Sat::Unsat,
                        -1 if !self.enqueue(l, id as u32) => return Sat::Unknown,
                        _ => {}
                    }
                }
                _ => {}
            }
        }
        self.trail_lim[0] = 0;
        let mut seen = [false; MAX_VARS];
        let mut touched = [0u32; MAX_VARS];
        let mut learnt = [0u32; MAX_VARS];
        const RESTART_BUDGET: u64 = 1024;
        let mut next_restart: u64 = RESTART_BUDGET;

        loop {
            if self.budget_hit || self.conflicts >= MAX_CONFLICTS {
                return Sat::Unknown;
            }
            let conflict = self.propagate();
            if conflict != NO_CLAUSE {
                self.conflicts += 1;
                if self.n_levels == 0 {
                    return Sat::Unsat;
                }
                let (n, bt) = self.analyze(conflict, &mut learnt, &mut seen, &mut touched);
                if n == 0 {
                    return Sat::Unknown;
                }
                self.backtrack(bt);
                let id = self.add_clause(&learnt[..n], true);
                if id == NO_CLAUSE {
                    return Sat::Unknown;
                }
                let asserting = Lit(learnt[0]);
                match self.value_lit(asserting) {
                    0 => return Sat::Unsat,
                    -1 if !self.enqueue(asserting, id) => return Sat::Unknown,
                    _ => {}
                }
                self.var_inc /= 0.95;
                self.clause_inc /= 0.999;
                if self.conflicts % 2000 == 0 {
                    self.reduce_db();
                }
                if self.conflicts >= next_restart {
                    next_restart = self.conflicts + RESTART_BUDGET;
                    self.backtrack(0);
                }
                continue;
            }
            match self.pick_branch() {
                None => return Sat::Sat,
                Some(v) => {
                    self.decisions += 1;
                    self.n_levels += 1;
                    if self.n_levels >= MAX_VARS {
                        return Sat::Unknown;
                    }
                    self.trail_lim[self.n_levels] = self.trail_n as u32;
                    let lit = if self.phase[v.0 as usize] { Lit::pos(v) } else { Lit::neg(v) };
                    if !self.enqueue(lit, NO_CLAUSE) {
                        return Sat::Unknown;
                    }
                }
            }
        }
    }
}
