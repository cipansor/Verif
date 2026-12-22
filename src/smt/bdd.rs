//! The reduced ordered BDD: unique table, apply, and if-then-else.

use crate::smt::arena::Ctx;
use crate::smt::limits::{CAP, MAX_APPLY_STEPS, MAX_VARS, MAX_WALK_DEPTH};
use crate::smt::term::{Op, Term};

pub(super) const FALSE: u32 = 0;
pub(super) const TRUE: u32 = 1;

/// BDD variable id for (word variable `idx`, bit `b`).
pub(super) const fn bdd_var(idx: u32, b: u32) -> u32 {
    idx * 64 + b
}

/// Ordering level of a BDD variable. Interleaving bit-planes by significance
/// keeps ripple-carry adders and comparators linear in BDD size.
const fn level_of(v: u32) -> u32 {
    (v & 63) * (MAX_VARS as u32) + (v >> 6)
}
impl Ctx {
    // ------------------------- ROBDD core -------------------------

    pub(super) fn mk_node(&mut self, var: u32, lo: u32, hi: u32) -> u32 {
        if lo == hi {
            return lo;
        }
        let key = ((var as u64) << 32) | ((lo as u64) << 16) | (hi as u64);
        let mut i = (key as u32) & self.uniq_mask;
        // Open addressing over a table that cannot grow. If every slot is taken
        // no probe sequence can ever find `u64::MAX`, so the capacity check
        // below -- which lives *inside* that branch -- would never run and the
        // loop would spin forever. Bounding the probe makes a full table report
        // the budget instead.
        let mut probes = 0usize;
        loop {
            let k = self.uniq_key[i as usize];
            if k == u64::MAX {
                if self.n_nodes >= CAP {
                    self.overflow = true;
                    return FALSE;
                }
                let id = self.n_nodes as u32;
                self.n_nodes += 1;
                self.var[id as usize] = var;
                self.lo[id as usize] = lo;
                self.hi[id as usize] = hi;
                self.uniq_key[i as usize] = key;
                self.uniq_val[i as usize] = id;
                return id;
            }
            if k == key {
                return self.uniq_val[i as usize];
            }
            probes += 1;
            if probes > self.uniq_mask as usize {
                self.overflow = true;
                return FALSE;
            }
            i = (i + 1) & self.uniq_mask;
        }
    }

    fn top_var(&self, a: u32, b: u32) -> u32 {
        let va = self.var[a as usize];
        let vb = self.var[b as usize];
        if va == u32::MAX {
            return vb;
        }
        if vb == u32::MAX {
            return va;
        }
        if level_of(va) <= level_of(vb) { va } else { vb }
    }

    fn cofactors(&self, a: u32, v: u32) -> (u32, u32) {
        if a <= TRUE {
            return (a, a);
        }
        if self.var[a as usize] == v { (self.lo[a as usize], self.hi[a as usize]) } else { (a, a) }
    }

    /// Logical complement of a BDD node.
    ///
    /// This *must* be memoised. Without a cache, `neg` walks the shared subgraph
    /// once per path, which is exponential in the number of shared nodes; a
    /// formula with a few thousand nodes then takes minutes instead of
    /// microseconds. The cache is a plain node-id keyed array.
    pub(super) fn neg(&mut self, a: u32) -> u32 {
        match a {
            FALSE => TRUE,
            TRUE => FALSE,
            _ => {
                let key = (a as u64) << 1;
                let mut i = (key as u32) & self.uniq_mask;
                // Bounded like the other probes: a full cache is a miss, and the
                // complement is recomputed and re-stored below.
                let mut probes = 0usize;
                loop {
                    let k = self.not_key[i as usize];
                    if k == u64::MAX {
                        break;
                    }
                    if k == key {
                        return self.not_val[i as usize];
                    }
                    probes += 1;
                    if probes > self.uniq_mask as usize {
                        break;
                    }
                    i = (i + 1) & self.uniq_mask;
                }
                let v = self.var[a as usize];
                let lo = self.neg(self.lo[a as usize]);
                let hi = self.neg(self.hi[a as usize]);
                let r = self.mk_node(v, lo, hi);
                let mut j = (key as u32) & self.uniq_mask;
                let mut probes = 0usize;
                loop {
                    if self.not_key[j as usize] == u64::MAX || self.not_key[j as usize] == key {
                        self.not_key[j as usize] = key;
                        self.not_val[j as usize] = r;
                        break;
                    }
                    probes += 1;
                    if probes > self.uniq_mask as usize {
                        break;
                    }
                    j = (j + 1) & self.uniq_mask;
                }
                r
            }
        }
    }

    fn apply2(&mut self, op: u8, a: u32, b: u32) -> u32 {
        // The diagram recursion is bounded by `MAX_APPLY_STEPS` below, but that is a step
        // count and a deep diagram can be narrow. Guard the depth too; see `MAX_WALK_DEPTH`.
        self.walk_depth += 1;
        if self.walk_depth > MAX_WALK_DEPTH {
            self.overflow = true;
            self.walk_depth -= 1;
            return FALSE;
        }
        let r = self.apply2_bounded(op, a, b);
        self.walk_depth -= 1;
        r
    }

    /// [`Self::apply2`] with the depth already charged.
    fn apply2_bounded(&mut self, op: u8, a: u32, b: u32) -> u32 {
        // Charge the *diagram* recursion, not just the term-DAG walk `blast` charges. A
        // function whose BDD is exponentially larger than its formula (a wide division by a
        // non-power-of-two constant) blows up here, where `blast`'s counter never sees it;
        // without this the query never returns. Tripping sets `overflow`, which routes the
        // query to the SAT engine and from there to `Unknown`, exactly as the DAG budget and
        // the arena cap do -- so the answer stays sound and the call always returns.
        self.apply_steps = self.apply_steps.saturating_add(1);
        if self.apply_steps > MAX_APPLY_STEPS {
            self.overflow = true;
            return FALSE;
        }
        if op == 0 {
            if a == FALSE || b == FALSE {
                return FALSE;
            }
            if a == TRUE {
                return b;
            }
            if b == TRUE || a == b {
                return a;
            }
        } else if op == 1 {
            if a == TRUE || b == TRUE {
                return TRUE;
            }
            if a == FALSE {
                return b;
            }
            if b == FALSE || a == b {
                return a;
            }
        } else {
            if a == FALSE {
                return b;
            }
            if b == FALSE {
                return a;
            }
            if a == b {
                return FALSE;
            }
            if a == TRUE {
                return self.neg(b);
            }
            if b == TRUE {
                return self.neg(a);
            }
        }
        let (ka, kb) = if a < b { (a, b) } else { (b, a) };
        let key = ((ka as u64) << 32) | (kb as u64);
        if let Some(r) = self.cache_lookup(op, key) {
            return r;
        }

        let v = self.top_var(a, b);
        let (a_lo, a_hi) = self.cofactors(a, v);
        let (b_lo, b_hi) = self.cofactors(b, v);
        let lo = self.apply2(op, a_lo, b_lo);
        let hi = self.apply2(op, a_hi, b_hi);
        let r = self.mk_node(v, lo, hi);
        self.cache_store(op, key, r);
        r
    }

    fn cache_lookup(&self, op: u8, key: u64) -> Option<u32> {
        let (keys, vals): (&[u64], &[u32]) = match op {
            0 => (&self.and_key, &self.and_val),
            1 => (&self.or_key, &self.or_val),
            _ => (&self.xor_key, &self.xor_val),
        };
        let mut i = (key as u32) & self.uniq_mask;
        // These caches memoise `apply2`; they are not a source of truth, so a
        // full table is a *miss* and the answer is recomputed. Bounding the
        // probe keeps that true when no empty slot is left.
        let mut probes = 0usize;
        loop {
            let k = keys[i as usize];
            if k == u64::MAX {
                return None;
            }
            if k == key {
                return Some(vals[i as usize]);
            }
            probes += 1;
            if probes > self.uniq_mask as usize {
                return None;
            }
            i = (i + 1) & self.uniq_mask;
        }
    }

    fn cache_store(&mut self, op: u8, key: u64, val: u32) {
        let (keys, vals): (&mut [u64], &mut [u32]) = match op {
            0 => (&mut self.and_key, &mut self.and_val),
            1 => (&mut self.or_key, &mut self.or_val),
            _ => (&mut self.xor_key, &mut self.xor_val),
        };
        let mut i = (key as u32) & self.uniq_mask;
        // A full table drops the entry. Losing a memo costs time, never an
        // answer, and it must not become an unbounded probe.
        let mut probes = 0usize;
        loop {
            let k = keys[i as usize];
            if k == u64::MAX || k == key {
                keys[i as usize] = key;
                vals[i as usize] = val;
                return;
            }
            probes += 1;
            if probes > self.uniq_mask as usize {
                return;
            }
            i = (i + 1) & self.uniq_mask;
        }
    }

    pub(super) fn and(&mut self, a: u32, b: u32) -> u32 {
        self.apply2(0, a, b)
    }
    pub(super) fn or(&mut self, a: u32, b: u32) -> u32 {
        self.apply2(1, a, b)
    }
    pub(super) fn xor(&mut self, a: u32, b: u32) -> u32 {
        self.apply2(2, a, b)
    }

    pub(super) fn bit(&self, b: bool) -> u32 {
        if b { TRUE } else { FALSE }
    }

    pub(super) fn ite_node(&mut self, c: u32, t: u32, e: u32) -> u32 {
        if c == TRUE {
            return t;
        }
        if c == FALSE {
            return e;
        }
        if t == e {
            return t;
        }
        if t == TRUE && e == FALSE {
            return c;
        }
        if t == FALSE && e == TRUE {
            return self.neg(c);
        }
        let a = self.and(c, t);
        let nc = self.neg(c);
        let b = self.and(nc, e);
        self.or(a, b)
    }

    // ------------------------- bit-blasting -------------------------

    /// The constant operand of a binary term, if exactly one is a `Const`.
    ///
    /// Both constant is deliberately `None`: the product would be constant, and
    /// folding it here would need the `w`-bit truncation this function does not
    /// have. Falling through to the schoolbook path is correct and rare.
    pub(super) fn const_operand(&mut self, a: Term, b: Term) -> Option<u64> {
        let ca = self.node_of(a).op == Op::Const;
        let cb = self.node_of(b).op == Op::Const;
        if ca == cb {
            return None;
        }
        Some(self.const_value(if ca { a } else { b }))
    }

    /// The operand of a binary term that is *not* the constant one. The caller has
    /// established with [`Self::const_operand`] that exactly one is constant.
    pub(super) fn other_operand(&mut self, a: Term, b: Term) -> Term {
        if self.node_of(a).op == Op::Const { b } else { a }
    }
}
