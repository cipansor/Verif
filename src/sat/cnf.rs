//! Building a CNF gate by gate (Tseitin), with structural sharing.

use crate::sat::limits::{MAX_CLAUSES, MAX_INPUT_BITS, MAX_LITS, MAX_VARS};
use crate::sat::lit::{Lit, Var};

const GATE_CACHE: usize = 1 << 14;
const G_AND: u64 = 0x11;
const G_OR: u64 = 0x22;
const G_XOR: u64 = 0x44;
const G_MUX: u64 = 0x88;
const G_TRUE: u64 = 0x100;

/// A gate-level CNF builder.
///
/// Gates are added as definitions (`out <-> a & b`), not as bare clauses. That is what
/// makes the encoding *equisatisfiable*: a model of the CNF restricted to the input
/// variables is a model of the original formula, and vice versa. The differential oracles
/// depend on exactly that.
pub struct Cnf {
    pub(super) clauses: [u32; MAX_LITS],
    pub(super) spans: [(u32, u32); MAX_CLAUSES],
    pub(super) n_clauses: usize,
    pub(super) n_lits: usize,
    pub(super) n_vars: usize,
    gate_key: [u64; GATE_CACHE],
    gate_val: [u32; GATE_CACHE],
    gate_mask: u32,
    /// Bit-level input index -> SAT variable, or [`NO_VAR`] if not yet requested.
    ///
    /// Inputs are addressed by `word_index * 64 + bit`, the same key `smt` uses for its BDD
    /// variables, so the two blasters agree on what "input 5, bit 3" means without a
    /// translation table. Lazy allocation keeps the SAT variable count proportional to the
    /// inputs a query actually mentions.
    input_var: [u32; MAX_INPUT_BITS],
    overflow: bool,
}

const NO_VAR: u32 = u32::MAX;

impl Cnf {
    // Built by the compiler into a static, so nothing this size is ever on a stack.
    #[allow(unknown_lints, clippy::large_unopt_stack_frames)]
    pub(super) const fn new() -> Cnf {
        Cnf {
            clauses: [0; MAX_LITS],
            spans: [(0, 0); MAX_CLAUSES],
            n_clauses: 0,
            n_lits: 0,
            n_vars: 0,
            gate_key: [u64::MAX; GATE_CACHE],
            gate_val: [0; GATE_CACHE],
            gate_mask: (GATE_CACHE - 1) as u32,
            input_var: [NO_VAR; MAX_INPUT_BITS],
            overflow: false,
        }
    }

    pub(super) fn clear(&mut self) {
        self.n_clauses = 0;
        self.n_lits = 0;
        self.n_vars = 0;
        self.gate_key.fill(u64::MAX);
        self.input_var.fill(NO_VAR);
        self.overflow = false;
    }

    /// A fresh internal variable.
    pub fn new_var(&mut self) -> Var {
        if self.n_vars >= MAX_VARS {
            self.overflow = true;
            return Var((MAX_VARS - 1) as u32);
        }
        let v = Var(self.n_vars as u32);
        self.n_vars += 1;
        v
    }

    /// The SAT literal for input bit `input` (`word * 64 + bit`), created on first use.
    ///
    /// Returns a stable literal, so two references to the same input bit are the same
    /// variable and the solver sees them as equal.
    pub fn input_bit(&mut self, word: u32, bit: u32) -> Lit {
        let key = (word as usize) * 64 + bit as usize;
        if key >= MAX_INPUT_BITS {
            self.overflow = true;
            return Lit::pos(self.new_var());
        }
        if self.input_var[key] == NO_VAR {
            let v = self.new_var();
            self.input_var[key] = v.0;
            return Lit::pos(v);
        }
        Lit::pos(Var(self.input_var[key]))
    }

    /// The SAT variable for input bit `input`, if the query mentioned it.
    pub fn input_var_of(&self, input: u32) -> Option<Var> {
        let key = input as usize;
        if key >= MAX_INPUT_BITS || self.input_var[key] == NO_VAR {
            None
        } else {
            Some(Var(self.input_var[key]))
        }
    }

    /// Number of variables allocated so far.
    pub fn n_vars(&self) -> usize {
        self.n_vars
    }
    /// Number of clauses added so far.
    pub fn n_clauses(&self) -> usize {
        self.n_clauses
    }
    /// Whether a capacity was exceeded while building. An overflowing encoding must be
    /// read as `Unknown`, never as a proof.
    pub fn overflowed(&self) -> bool {
        self.overflow
    }

    /// Mark the encoding as truncated. The bit-blaster calls this when its *step* budget is
    /// spent: the CNF is then only a partial encoding of the query, and `overflowed` routes
    /// it to `Unknown` exactly as a capacity overflow does. Without it a step-limited
    /// encoding could be solved as if it were complete and yield a counterexample for the
    /// wrong reason.
    pub fn mark_overflow(&mut self) {
        self.overflow = true;
    }

    fn push_clause(&mut self, lits: &[Lit]) {
        if self.n_clauses >= MAX_CLAUSES || self.n_lits + lits.len() > MAX_LITS {
            self.overflow = true;
            return;
        }
        let start = self.n_lits as u32;
        for l in lits {
            self.clauses[self.n_lits] = l.0;
            self.n_lits += 1;
        }
        self.spans[self.n_clauses] = (start, lits.len() as u32);
        self.n_clauses += 1;
    }

    /// Assert a clause of literals. An empty slice is the empty clause, i.e. a conflict.
    pub fn add_clause(&mut self, lits: &[Lit]) {
        self.push_clause(lits);
    }

    fn hash_key(kind: u64, a: u32, b: u32, c: u32) -> u64 {
        (a as u64)
            .wrapping_mul(0x9e37_79b9_7f4a_7c15)
            .wrapping_add((b as u64).wrapping_mul(0xc2b2_ae3d_27d4_eb4f))
            .wrapping_add((c as u64).wrapping_mul(0x1656_67b1_9e37_79f9))
            .wrapping_add(kind.wrapping_mul(0xd6e8_feb8_6659_fd93))
    }

    fn gate_lookup(&self, key: u64) -> Option<u32> {
        let mut i = (key as u32) & self.gate_mask;
        loop {
            let k = self.gate_key[i as usize];
            if k == u64::MAX {
                return None;
            }
            if k == key {
                return Some(self.gate_val[i as usize]);
            }
            i = (i + 1) & self.gate_mask;
        }
    }

    fn gate_insert(&mut self, key: u64, out: u32) {
        let mut i = (key as u32) & self.gate_mask;
        loop {
            let k = self.gate_key[i as usize];
            if k == u64::MAX {
                self.gate_key[i as usize] = key;
                self.gate_val[i as usize] = out;
                return;
            }
            if k == key {
                return;
            }
            i = (i + 1) & self.gate_mask;
        }
    }

    /// A literal forced true, created once and cached.
    pub fn true_lit(&mut self) -> Lit {
        let key = Self::hash_key(G_TRUE, 0, 0, 0);
        if let Some(o) = self.gate_lookup(key) {
            return Lit(o);
        }
        let l = Lit::pos(self.new_var());
        self.push_clause(&[l]);
        self.gate_insert(key, l.0);
        l
    }

    /// A literal forced false.
    pub fn false_lit(&mut self) -> Lit {
        self.true_lit().not()
    }

    /// Define `out <-> a & b`.
    pub fn and(&mut self, a: Lit, b: Lit) -> Lit {
        if a == b {
            return a;
        }
        if a.0 == b.not().0 {
            return self.false_lit();
        }
        let key = Self::hash_key(G_AND, a.0, b.0, 0);
        if let Some(o) = self.gate_lookup(key) {
            return Lit(o);
        }
        let out = Lit::pos(self.new_var());
        self.push_clause(&[a.not(), b.not(), out]);
        self.push_clause(&[a, out.not()]);
        self.push_clause(&[b, out.not()]);
        self.gate_insert(key, out.0);
        out
    }

    /// Define `out <-> a | b`.
    pub fn or(&mut self, a: Lit, b: Lit) -> Lit {
        if a == b {
            return a;
        }
        if a.0 == b.not().0 {
            return self.true_lit();
        }
        let key = Self::hash_key(G_OR, a.0, b.0, 0);
        if let Some(o) = self.gate_lookup(key) {
            return Lit(o);
        }
        let out = Lit::pos(self.new_var());
        self.push_clause(&[a, b, out.not()]);
        self.push_clause(&[a.not(), out]);
        self.push_clause(&[b.not(), out]);
        self.gate_insert(key, out.0);
        out
    }

    /// Define `out <-> a ^ b`.
    pub fn xor(&mut self, a: Lit, b: Lit) -> Lit {
        if a == b {
            return self.false_lit();
        }
        if a.0 == b.not().0 {
            return self.true_lit();
        }
        let key = Self::hash_key(G_XOR, a.0, b.0, 0);
        if let Some(o) = self.gate_lookup(key) {
            return Lit(o);
        }
        let out = Lit::pos(self.new_var());
        self.push_clause(&[a.not(), b.not(), out.not()]);
        self.push_clause(&[a, b, out.not()]);
        self.push_clause(&[a.not(), b, out]);
        self.push_clause(&[a, b.not(), out]);
        self.gate_insert(key, out.0);
        out
    }

    /// Define `out <-> (c ? t : e)`.
    pub fn mux(&mut self, c: Lit, t: Lit, e: Lit) -> Lit {
        if t == e {
            return t;
        }
        if t == c {
            return self.or(c, e);
        }
        if e == c {
            return self.and(c, t);
        }
        let key = Self::hash_key(G_MUX, c.0, t.0, e.0);
        if let Some(o) = self.gate_lookup(key) {
            return Lit(o);
        }
        let out = Lit::pos(self.new_var());
        self.push_clause(&[c.not(), t.not(), out]);
        self.push_clause(&[c.not(), t, out.not()]);
        self.push_clause(&[c, e.not(), out]);
        self.push_clause(&[c, e, out.not()]);
        self.gate_insert(key, out.0);
        out
    }
}
