//! Building and folding terms, substitution, and the well-formedness marks.

use crate::smt::arena::{Ctx, NO_SUBST};
use crate::smt::bdd::{FALSE, TRUE};
use crate::smt::limits::{
    BLAST_MEMO_N, CAP, MAX_BLAST_STEPS, MAX_CEX, MAX_CONJ, MAX_VARS, MAX_WALK_DEPTH,
};
use crate::smt::term::{Node, Op, TERM_GEN_MAX, TERM_SENTINEL, TERM_SLOT_BITS, Term};
use crate::smt::verdict::Cex;

impl Ctx {
    // Built by the compiler into a static, so nothing this size is ever on a stack.
    #[allow(unknown_lints, clippy::large_unopt_stack_frames)]
    pub(super) const fn new() -> Self {
        Ctx {
            terms: [Node { op: Op::Const, a: 0, b: 0, c: 0, width: 0, hi: 0 }; CAP],
            // Starts at 1: id 0 is reserved for [`TERM_SENTINEL`]. See its docs.
            n_terms: TERM_SENTINEL as usize + 1,
            term_key: [u64::MAX; CAP],
            term_val: [0; CAP],
            term_mask: 0,
            var: [0; CAP],
            lo: [0; CAP],
            hi: [0; CAP],
            n_nodes: 2,
            uniq_key: [u64::MAX; CAP],
            uniq_val: [0; CAP],
            uniq_mask: 0,
            and_key: [u64::MAX; CAP],
            and_val: [0; CAP],
            or_key: [u64::MAX; CAP],
            or_val: [0; CAP],
            xor_key: [u64::MAX; CAP],
            xor_val: [0; CAP],
            not_key: [u64::MAX; CAP],
            not_val: [0; CAP],
            var_width: [0; MAX_VARS],
            n_vars: 0,
            overflow: false,
            blast_memo_key: [0; BLAST_MEMO_N],
            blast_memo_bits: [[FALSE; 64]; BLAST_MEMO_N],
            blast_steps: 0,
            apply_steps: 0,
            sat_blast_steps: 0,
            walk_depth: 0,
            var_overflow: false,
            ready: false,
            subst_val: [NO_SUBST; MAX_VARS],
            subst_memo: [0; CAP],
            subst_epoch: [0; CAP],
            epoch: 1,
            generation: 1,
            stale: false,
            ill_formed: false,
            _not_shared: core::marker::PhantomData,
        }
    }

    /// Clear the arena in place. Deliberately avoids `*self = Ctx::new()`, which
    /// would materialise a large temporary on the stack (bad on small firmware
    /// stacks) just to throw it away.
    pub(super) fn reset(&mut self) {
        // Id 0 stays reserved for [`TERM_SENTINEL`]; real terms start at 1.
        self.n_terms = TERM_SENTINEL as usize + 1;
        self.n_nodes = 2;
        self.n_vars = 0;
        self.overflow = false;
        // The memo is keyed by term id *including* its generation, and the generation is
        // bumped below, so the old keys can never match a term in the new arena. Nothing to
        // clear -- only the counters, which are per query, not per arena.
        self.blast_steps = 0;
        self.apply_steps = 0;
        self.sat_blast_steps = 0;
        self.walk_depth = 0;
        self.var_overflow = false;
        self.ready = false;
        for i in 0..CAP {
            self.term_key[i] = u64::MAX;
            self.term_val[i] = 0;
            self.uniq_key[i] = u64::MAX;
            self.uniq_val[i] = 0;
            self.and_key[i] = u64::MAX;
            self.and_val[i] = 0;
            self.or_key[i] = u64::MAX;
            self.or_val[i] = 0;
            self.xor_key[i] = u64::MAX;
            self.xor_val[i] = 0;
            self.not_key[i] = u64::MAX;
            self.not_val[i] = 0;
        }
        for i in 0..MAX_VARS {
            self.var_width[i] = 0;
            self.subst_val[i] = NO_SUBST;
        }
        // A fresh epoch invalidates every memo entry without touching the array.
        // It must be bumped, not reset: see `bump_epoch`.
        self.bump_epoch();
        // Term ids are packed from a slot and the generation, and the slot numbering
        // restarts here, so every handle from the previous arena carries a generation the
        // new arena will not hand out. Bumping is what makes a stale handle reject itself
        // -- the check compares the handle's own bits, which nothing here rewrites.
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 || self.generation > TERM_GEN_MAX {
            // Keep the generation inside the bits a handle can hold, and never let it be
            // zero: zero is the sentinel's generation, and a live term must never look
            // like the sentinel. Wrapping to 1 after the maximum is the only case where an
            // extremely old handle could match again, and holding one across 2^18 resets
            // is already outside the no-nesting contract.
            self.generation = 1;
        }
        self.stale = false;
        self.ill_formed = false;
        self.ensure_ready();
    }

    /// The generation as it appears in a handle's bits.
    pub(super) fn gen_masked(&self) -> u32 {
        self.generation << TERM_SLOT_BITS
    }

    /// Lazily compute the open-addressing masks. Must run before any arena use;
    /// `with_ctx` calls it, so callers never have to think about it.
    pub(super) fn ensure_ready(&mut self) {
        if self.ready {
            return;
        }
        let mut sz = 1usize;
        while sz < CAP {
            sz <<= 1;
        }
        let mask = (sz as u32) - 1;
        self.uniq_mask = mask;
        self.term_mask = mask;
        // The two terminal nodes must carry `var == u32::MAX`, because that is
        // how `top_var`/`cofactors` recognise "no variable here". Getting this
        // wrong silently produces a non-canonical (and exponentially larger)
        // diagram rather than an error, so it is set unconditionally.
        self.var[FALSE as usize] = u32::MAX;
        self.lo[FALSE as usize] = FALSE;
        self.hi[FALSE as usize] = FALSE;
        self.var[TRUE as usize] = u32::MAX;
        self.lo[TRUE as usize] = TRUE;
        self.hi[TRUE as usize] = TRUE;
        self.n_nodes = 2;
        self.ready = true;
    }

    // ------------------------- term arena -------------------------

    fn hash_node(n: &Node) -> u64 {
        let mut h = 0xcbf29ce484222325u64;
        let mut mix = |x: u64| {
            h ^= x;
            h = h.wrapping_mul(0x100000001b3);
        };
        mix(n.op as u64);
        mix(n.a as u64);
        mix(n.b as u64);
        mix(n.c as u64);
        mix(n.width as u64);
        mix(n.hi as u64);
        h | 1
    }

    pub(super) fn mk_term(&mut self, n: Node) -> Term {
        let key = Self::hash_node(&n);
        let mut i = (key as u32) & self.term_mask;
        // See `mk_node`: a table with no empty slot left must be detected by the
        // probe count, because the capacity test sits inside the empty-slot
        // branch and would otherwise never be reached.
        let mut probes = 0usize;
        loop {
            let k = self.term_key[i as usize];
            if k == u64::MAX {
                if self.n_terms >= CAP {
                    self.overflow = true;
                    return Term(0);
                }
                let id = self.n_terms as u32;
                self.n_terms += 1;
                self.terms[id as usize] = n;
                self.term_key[i as usize] = key;
                self.term_val[i as usize] = id;
                return Term::pack(id, self.generation);
            }
            if k == key {
                let e = self.terms[self.term_val[i as usize] as usize];
                if e.op == n.op
                    && e.a == n.a
                    && e.b == n.b
                    && e.c == n.c
                    && e.width == n.width
                    && e.hi == n.hi
                {
                    return Term::pack(self.term_val[i as usize], self.generation);
                }
            }
            probes += 1;
            if probes > self.term_mask as usize {
                self.overflow = true;
                return Term(0);
            }
            i = (i + 1) & self.term_mask;
        }
    }

    /// Note a stale handle. Every accessor funnels through here, so one check covers
    /// `Var`, `Pred`, and anything else that carries a term id — the caller does not have
    /// to remember to look.
    pub(crate) fn is_current_term(&mut self, t: Term) -> bool {
        if t.gen_bits() != self.gen_masked() {
            self.stale = true;
            false
        } else {
            true
        }
    }

    fn note_if_stale(&mut self, t: Term) {
        if t.gen_bits() != self.gen_masked() {
            self.stale = true;
        }
    }

    pub(super) fn node_of(&mut self, t: Term) -> Node {
        self.note_if_stale(t);
        self.terms[t.slot()]
    }

    /// The variable index a binding target names, refusing anything that is not a variable.
    ///
    /// A binding is `(from, to)`, and `from` has to be a *variable*. It was previously read
    /// as `node_of(from).a` without a check, and `a` means different things per operation:
    /// for a `Var` it is the index, but for a `Const` it is the *value*. So binding the
    /// constant `word(7, 8)` -- whose `a` is 7 -- silently substituted variable index 7, and
    /// `x := 7` written with a constant target proved `v7 == 0`. For a `Trunc` or an `Ite`,
    /// `a` is a *term id*, which as an index is either out of range (silently dropped by
    /// `set_subst`) or an unrelated variable. All of those are silent mis-substitutions
    /// rather than refusals, which is exactly the failure mode this crate exists to avoid.
    fn subst_target(&mut self, from: Term) -> u32 {
        let n = self.node_of(from);
        assert!(
            n.op == Op::Var,
            "substitution target must be a variable, not {:?}; `word`/`truncate`/`ite` \
             terms carry a value or a term id in that field, so binding one would rewrite \
             an unrelated variable",
            n.op
        );
        n.a
    }

    pub(crate) fn width_of(&mut self, t: Term) -> u8 {
        self.note_if_stale(t);
        self.terms[t.slot()].width
    }

    /// The declared width of variable `idx`, or 0 when it was never declared.
    pub(crate) fn var_width_at(&self, idx: u32) -> u8 {
        if (idx as usize) < MAX_VARS { self.var_width[idx as usize] } else { 0 }
    }

    /// Read a term's node. Exposed to the crate so the SMT-LIB exporter can walk
    /// the same IR the solver reasons about, instead of re-deriving it.
    pub(crate) fn node_pub(&mut self, t: Term) -> Node {
        self.note_if_stale(t);
        self.terms[t.slot()]
    }

    // ------------------------- substitution -------------------------

    /// Record that variable `idx` is replaced by term `with` for subsequent
    /// [`Ctx::subst`] calls. Calling this again with the same `idx` replaces the
    /// previous binding, which is exactly what a sequence of assignments needs.
    fn set_subst(&mut self, idx: u32, with: Term) {
        if (idx as usize) < MAX_VARS {
            // A second binding for the same target is ambiguous: "keep the last" silently
            // picks one meaning for `x := 1, x := 2`, and which one it picks is the order
            // of the list rather than anything the specification says. Mark the query
            // ill-formed instead, so it answers `Unknown`.
            if self.subst_val[idx as usize] != NO_SUBST {
                self.ill_formed = true;
            }
            self.subst_val[idx as usize] = with.0;
        }
    }

    /// Record one substitution binding, refusing a width mismatch.
    ///
    /// A binding replaces a variable with a term, and the two must agree on
    /// width. `subst_target` already refuses a non-variable *target*; without the
    /// matching check on the replacement, an 8-bit variable could be bound to a
    /// 16-bit word, and the rebuilt expression would read only the low bits. The
    /// blaster then uses the *comparison's* width and silently discards the high
    /// bits, so `x == 1` with `x := 257u16` would be proved `Valid` even though
    /// `257` does not fit in `x`. That is an assignment the source language
    /// rejects, so accepting it can only produce a wrong answer; the query is
    /// marked ill-formed instead.
    pub(super) fn bind_subst(&mut self, from: Term, to: Term) {
        let idx = self.subst_target(from);
        let w_from = self.width_of(from);
        let w_to = self.width_of(to);
        if w_from != w_to {
            self.ill_formed = true;
        }
        self.set_subst(idx, to);
    }

    /// Forget every binding and start a new substitution epoch.
    pub(super) fn clear_subst(&mut self) {
        for v in self.subst_val.iter_mut() {
            *v = NO_SUBST;
        }
        self.bump_epoch();
    }

    /// Advance the substitution epoch, invalidating every memo entry.
    ///
    /// This must be a *bump*, never a reset to a fixed value. Restoring a
    /// previous epoch would make stamps from that epoch look current again, and
    /// the memo would hand back node ids that `reset` has since recycled. The
    /// result is a cycle in the term graph and unbounded recursion.
    fn bump_epoch(&mut self) {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            // The counter wrapped, so the stamps are meaningless: clear them.
            for e in self.subst_epoch.iter_mut() {
                *e = 0;
            }
            self.epoch = 1;
        }
    }

    /// Substitute the currently registered variables throughout `t`, rebuilding
    /// the term bottom-up.
    ///
    /// Substitution must go bottom-up because a replacement may itself mention a
    /// variable that is also being replaced (the classic `x, y := y, x` case).
    /// Doing it top-down would capture those variables and prove the wrong thing.
    pub(super) fn subst(&mut self, t: Term) -> Term {
        if self.stale || t.gen_bits() != self.gen_masked() {
            self.stale = true;
            return Term(0);
        }
        let n = self.node_of(t);
        match n.op {
            Op::Var => {
                let r = self.subst_val[n.a as usize];
                if r == NO_SUBST { t } else { Term(r) }
            }
            Op::Const => t,
            _ => {
                // Memo keyed by term id, valid only within the current epoch.
                let key = t.slot();
                if self.subst_epoch[key] == self.epoch {
                    return Term(self.subst_memo[key]);
                }
                let a = self.subst(Term(n.a));
                // `b` is a term id for most operations, but it is a *payload* for the
                // unary and shift forms: the source width for `Trunc`, and the shift
                // amount for `Shl`/`LShr`/`Shr`. Recursing into it as if it were a term
                // id substitutes an unrelated term -- and when that id names a term that
                // contains this very shift, the recursion never bottoms out. The rebuild
                // below already carries the payload across, so it must not be traversed.
                let b = if matches!(n.op, Op::Not | Op::Trunc | Op::Shl | Op::LShr | Op::Shr) {
                    Term(0)
                } else {
                    self.subst(Term(n.b))
                };
                let c = if n.op == Op::Ite { self.subst(Term(n.c)) } else { Term(0) };
                let rebuilt = match n.op {
                    Op::Not => {
                        self.mk_term(Node { op: n.op, a: a.0, b: 0, c: 0, width: n.width, hi: 0 })
                    }
                    Op::Shl | Op::LShr | Op::Shr | Op::Trunc => {
                        self.mk_term(Node { op: n.op, a: a.0, b: n.b, c: 0, width: n.width, hi: 0 })
                    }
                    Op::Ite => self.mk_term(Node {
                        op: n.op,
                        a: a.0,
                        b: b.0,
                        c: c.0,
                        width: n.width,
                        hi: 0,
                    }),
                    _ => {
                        self.mk_term(Node { op: n.op, a: a.0, b: b.0, c: 0, width: n.width, hi: 0 })
                    }
                };
                // Do not memoise after an arena overflow: the rebuilt term is
                // meaningless then, and caching it would corrupt later queries.
                if !self.overflow {
                    self.subst_memo[key] = rebuilt.0;
                    self.subst_epoch[key] = self.epoch;
                }
                rebuilt
            }
        }
    }

    pub(super) fn konst(&mut self, v: u64, width: u8) -> Term {
        let masked = if width >= 64 { v } else { v & ((1u64 << width) - 1) };
        self.mk_term(Node {
            op: Op::Const,
            a: masked as u32,
            hi: (masked >> 32) as u32,
            b: 0,
            c: 0,
            width,
        })
    }

    pub(super) fn const_value(&mut self, t: Term) -> u64 {
        let n = self.node_of(t);
        (n.a as u64) | ((n.hi as u64) << 32)
    }

    // ---- read-only accessors, for the SAT bit-blaster --------------------
    //
    // The SAT blaster lives in `crate::bitblast` and walks the same term arena. It is a
    // separate module rather than a method because it needs `&mut Cnf` at the same time,
    // and these accessors are what let it read terms without a second `&mut self`.
    // `note_if_stale`/`mark_stale` are called explicitly by the blaster so the stale
    // bookkeeping stays identical to the BDD path.

    /// Whether `t` carries a stale generation stamp.
    pub(crate) fn is_stale(&self, t: Term) -> bool {
        self.stale || t.gen_bits() != self.gen_masked()
    }

    /// Poison the traversal, exactly as `blast` does on a stale touch.
    pub(crate) fn mark_stale(&mut self) {
        self.stale = true;
    }

    /// Charge one step to the SAT blaster, returning `true` once [`MAX_BLAST_STEPS`] is
    /// spent. The SAT blaster runs after the BDD pass has given up, so it gets its own
    /// counter; both are reset per query.
    pub(crate) fn charge_sat_step(&mut self) -> bool {
        self.sat_blast_steps = self.sat_blast_steps.saturating_add(1);
        self.sat_blast_steps > MAX_BLAST_STEPS
    }

    /// Charge one level of recursion to the term walk, returning `true` once
    /// [`MAX_WALK_DEPTH`] is spent.
    ///
    /// The SAT blaster walks the same terms as the BDD one, so it shares the counter. A
    /// trip is reported the way the step budgets are: the query falls through to the
    /// engine that can still answer it, and `Unknown` if none can.
    pub(crate) fn charge_walk_depth(&mut self) -> bool {
        self.walk_depth = self.walk_depth.saturating_add(1);
        self.walk_depth > MAX_WALK_DEPTH
    }

    /// Release a level charged by [`Self::charge_walk_depth`].
    pub(crate) fn release_walk_depth(&mut self) {
        self.walk_depth = self.walk_depth.saturating_sub(1);
    }

    /// Mark the query ill-formed, so it answers `Unknown`. Used by the SAT blaster for the
    /// same reason the BDD one sets the flag directly: a width the blaster cannot represent
    /// must refuse the query rather than index past its buffer.
    pub(crate) fn mark_ill_formed(&mut self) {
        self.ill_formed = true;
    }

    /// Read a term node without the stale check; the caller has already done it.
    pub(crate) fn peek(&self, t: Term) -> Node {
        self.terms[t.slot()]
    }

    /// The constant payload of a `Const` term, without the stale check.
    pub(crate) fn const_of(&self, t: Term) -> u64 {
        let n = self.terms[t.slot()];
        (n.a as u64) | ((n.hi as u64) << 32)
    }

    /// Build a counterexample from a SAT model. Mirrors `model`'s truncation accounting so
    /// `Cex::is_complete` means the same thing on both paths.
    pub(crate) fn cex_from_sat(&self, val: impl Fn(u32) -> Option<bool>) -> Cex {
        let mut cex = Cex { assignments: [(0, 0, 0); MAX_CEX], n: 0, total: 0 };
        for (idx, &w) in self.var_width[..self.n_vars].iter().enumerate() {
            let mut bits = 0u64;
            let mut touched = false;
            for bit in 0..w as u32 {
                if let Some(b) = val(idx as u32 * 64 + bit) {
                    touched = true;
                    if b {
                        bits |= 1u64 << bit;
                    }
                }
            }
            if touched {
                cex.total += 1;
                if (cex.n as usize) < MAX_CEX {
                    cex.assignments[cex.n as usize] = (idx as u32, w, bits);
                    cex.n += 1;
                }
            }
        }
        cex
    }

    pub(super) fn var_term(&mut self, idx: u32, width: u8) -> Term {
        if idx as usize >= MAX_VARS {
            self.overflow = true;
            self.var_overflow = true;
            return Term(0);
        }
        // A variable is identified by its *index*, and the blaster keys its BDD variables
        // by `(index, bit)`. Declaring the same index at two widths therefore aliases the
        // low bits: `var_named(0, 8)` and `var_named(0, 16)` share bits 0..7, so
        // `a == 3 => truncate(b, 8) == 3` was proved -- a theorem about one variable
        // silently constraining another. Same index at the same width is the intended
        // "fetch the same variable again" case and stays allowed; a width change is a
        // modelling mistake, and the honest answer is to refuse the query.
        let prev = self.var_width[idx as usize];
        if prev != 0 && prev != width {
            self.ill_formed = true;
        }
        self.var_width[idx as usize] = width;
        if idx as usize + 1 > self.n_vars {
            self.n_vars = idx as usize + 1;
        }
        self.mk_term(Node { op: Op::Var, a: idx, b: 0, c: 0, width, hi: 0 })
    }

    /// Word-shaped binary op (result width = operand width).
    /// Both operands must be the same width.
    ///
    /// A bit-vector operation has no natural width if its operands disagree, and the
    /// silent choice -- take the *left* operand's width and truncate the right -- is
    /// unsound. `trunc2(b) + (a + 115)` was computed in 2 bits, so the right-hand sum was
    /// masked to `y & 3`; a predicate that is false for most inputs came out `Valid`. The
    /// crate has no widening operation, so the honest answer is to refuse the mixed-width
    /// term rather than guess: use an explicit [`truncate`] to make the intent visible.
    /// This matches the convention already used by `mem::Mem::check_addr` and
    /// `mem::Mem::store_binds`.
    pub(super) fn require_same_width(&mut self, a: Term, b: Term, _who: &str) {
        if self.width_of(a) != self.width_of(b) {
            self.ill_formed = true;
        }
    }

    /// Constant-fold a word operation, so a term whose operands are both literals
    /// collapses to the literal it denotes.
    ///
    /// This is a capability fix, not a speed one. A frontend reads real code, and a
    /// constant operand there is the rule rather than the exception: a scaled index
    /// (`i * 4`), a masked flag (`x & 0xff`), a remainder by a literal (`n % 10`).
    /// Without the fold every one of those builds its full circuit -- `n % 10` at 64
    /// bits is a restoring divider, ~262 terms deep -- and the query is refused for
    /// being *too big to pose* even when both operands are known. The `-7 / 3` case
    /// that motivated this is the extreme: every input is a literal and the answer
    /// was still `Unknown`, because the divider was blasted and then walked.
    ///
    /// Folding is what keeps a query *small* when it is not *interesting*: a
    /// division whose dividend is pinned to a literal by a precondition becomes a
    /// single constant, and the obligation that mentions it collapses with it.
    ///
    /// Sound because the fold is the operator's own definition -- the same
    /// `wrapping_*` on the same masked values `eval_term_body` uses -- applied to a
    /// pair that has one value each. `None` when either operand is not a literal,
    /// or when the widths disagree (`require_same_width` reports that, as it does
    /// for the unfolded path).
    ///
    /// `0 - x` is the one subtraction deliberately left unfolded. There is no unary
    /// negation in the term language, so a negation is *spelled* `0 - x`, and the
    /// frontend keys its literal-range bookkeeping on that node being distinct from
    /// the literal it negates: `-128` for an `i8` is legal while the bare literal
    /// `128` is not, and both are the same eight bits, so the only thing that tells
    /// them apart is that one is a `Sub` node and the other a `Const`. Folding the
    /// negation to the literal merges the two and refuses `-128`. Every other
    /// subtraction still folds, including the `x - y` the restoring divider is
    /// built from.
    fn const_fold_word(&mut self, op: Op, a: Term, b: Term) -> Option<Term> {
        let na = self.node_of(a);
        if na.op != Op::Const {
            return None;
        }
        let nb = self.node_of(b);
        if nb.op != Op::Const {
            return None;
        }
        if na.width != nb.width {
            return None;
        }
        let w = na.width;
        let x = self.const_of(a);
        let y = self.const_of(b);
        if op == Op::Sub && x == 0 {
            return None;
        }
        let v = match op {
            Op::Add => x.wrapping_add(y),
            Op::Sub => x.wrapping_sub(y),
            Op::Mul => x.wrapping_mul(y),
            Op::And => x & y,
            Op::Or => x | y,
            Op::Xor => x ^ y,
            _ => return None,
        };
        Some(self.konst(v, w))
    }

    pub(super) fn bin_word(&mut self, op: Op, a: Term, b: Term) -> Term {
        self.require_same_width(a, b, "binary word operation");
        if let Some(t) = self.const_fold_word(op, a, b) {
            return t;
        }
        let w = self.width_of(a);
        self.mk_term(Node { op, a: a.0, b: b.0, c: 0, width: w, hi: 0 })
    }

    /// The leaves of an associative `op` tree, iteratively and with a cap.
    ///
    /// A leaf is `t` itself when its root is not `op`; otherwise the union of its operands'
    /// leaves. The walk is iterative because a path condition is as deep as the path is
    /// long, and a recursive walk over it would be the same stack risk that
    /// [`MAX_WALK_DEPTH`] exists to bound. Leaving an `op` node undecomposed at the cap is
    /// sound for the caller: the node is still entailed by the tree it came from, so a
    /// cancellation found through it is a real one.
    pub(super) fn op_leaves(&mut self, op: Op, t: Term, out: &mut [Term; MAX_CONJ]) -> usize {
        let mut n = 0usize;
        let mut stack = [Term(0); MAX_CONJ];
        let mut sp = 1usize;
        stack[0] = t;
        while sp > 0 && n < MAX_CONJ {
            sp -= 1;
            let cur = stack[sp];
            let node = self.node_of(cur);
            if node.op == op && node.width == 1 && sp + 2 <= MAX_CONJ {
                stack[sp] = Term(node.a);
                sp += 1;
                stack[sp] = Term(node.b);
                sp += 1;
            } else {
                out[n] = cur;
                n += 1;
            }
        }
        n
    }

    /// `Some(constant)` when `op(a, b)` is decided by a cancellation through the operands'
    /// spines: each side contributes a leaf `x` and `!x`, which makes `And` false and `Or`
    /// true. `None` when no such pair exists.
    ///
    /// This is what a path condition needs and a top-level identity check cannot give. The
    /// `sat_mul` shape is the example: the path into the multiply is `b == 0 && a <= MAX / b`
    /// and the overflow test is `b != 0 && a > MAX / b`, so the conjuncts cancel pairwise --
    /// but they cancel *across* two spines, not at either root. Without the fold the
    /// bit-blaster expands the divider inside both terms before any solver sees the
    /// contradiction, and the query has no verdict.
    ///
    /// `!x` is a `Not` node whose child is `x`, so a cancellation is a `Not` leaf on one side
    /// whose child is a leaf on the other. Reading it that way avoids building a `Not` per
    /// leaf just to test for one.
    fn cancel_through_spine(&mut self, op: Op, a: Term, b: Term) -> Option<Term> {
        let mut left = [Term(0); MAX_CONJ];
        let mut right = [Term(0); MAX_CONJ];
        let ln = self.op_leaves(op, a, &mut left);
        let rn = self.op_leaves(op, b, &mut right);
        let child_of_not = |me: &mut Self, t: Term| -> Option<u32> {
            let n = me.node_of(t);
            if n.op == Op::Not && n.width == 1 { Some(n.a) } else { None }
        };
        for l in left.iter().take(ln) {
            if let Some(child) = child_of_not(self, *l) {
                if right[..rn].iter().any(|r| r.0 == child) {
                    return Some(self.konst((op == Op::Or) as u64, 1));
                }
            }
        }
        for r in right.iter().take(rn) {
            if let Some(child) = child_of_not(self, *r) {
                if left[..ln].iter().any(|l| l.0 == child) {
                    return Some(self.konst((op == Op::Or) as u64, 1));
                }
            }
        }
        None
    }

    /// Boolean op (result width = 1).
    pub(super) fn bin_bool(&mut self, op: Op, a: Term, b: Term) -> Term {
        // Structural simplification, before any node is created. These are the
        // boolean-algebra identities, and they are not a micro-optimisation: a
        // contradiction such as `p && !p` *is* a literal false, but without the
        // fold the bit-blaster expands both copies of `p` first, and when `p`
        // contains a wide divider the diagram blows up before the SAT engine ever
        // sees the false literal. The `udiv`-guarded saturation idiom
        // (`if b != 0 && a > MAX / b`) is exactly that shape -- its guard is the
        // unsigned multiply-overflow predicate -- so the missing fold cost a whole
        // class of queries a verdict.
        let na = self.node_of(a);
        let nb = self.node_of(b);
        let konst = |n: Node| -> Option<u64> {
            if n.op == Op::Const && n.width == 1 { Some(n.a as u64) } else { None }
        };
        let is_not_of = |n: Node, t: Term| n.op == Op::Not && n.width == 1 && n.a == t.0;
        match op {
            Op::And => {
                if konst(na) == Some(0) || konst(nb) == Some(0) {
                    return self.konst(0, 1);
                }
                if konst(na) == Some(1) {
                    return b;
                }
                if konst(nb) == Some(1) {
                    return a;
                }
                if a.0 == b.0 {
                    return a;
                }
                if is_not_of(nb, a) || is_not_of(na, b) {
                    return self.konst(0, 1);
                }
            }
            Op::Or => {
                if konst(na) == Some(1) || konst(nb) == Some(1) {
                    return self.konst(1, 1);
                }
                if konst(na) == Some(0) {
                    return b;
                }
                if konst(nb) == Some(0) {
                    return a;
                }
                if a.0 == b.0 {
                    return a;
                }
                if is_not_of(nb, a) || is_not_of(na, b) {
                    return self.konst(1, 1);
                }
            }
            Op::Xor => {
                if konst(na) == Some(0) {
                    return b;
                }
                if konst(nb) == Some(0) {
                    return a;
                }
                if a.0 == b.0 {
                    return self.konst(0, 1);
                }
                if is_not_of(nb, a) || is_not_of(na, b) {
                    return self.konst(1, 1);
                }
                // `p ^ 1` is `!p`.
                if konst(na) == Some(1) {
                    return self.un_bool(Op::Not, b);
                }
                if konst(nb) == Some(1) {
                    return self.un_bool(Op::Not, a);
                }
            }
            _ => {}
        }
        if matches!(op, Op::And | Op::Or) {
            if let Some(k) = self.cancel_through_spine(op, a, b) {
                return k;
            }
        }
        self.mk_term(Node { op, a: a.0, b: b.0, c: 0, width: 1, hi: 0 })
    }

    /// Comparison op. The node keeps the *operand* width (the result is a
    /// single bit), so bit-blasting walks every operand bit but writes `out[0]`.
    pub(super) fn max_of(&self, w: u8) -> u64 {
        if w >= 64 { u64::MAX } else { (1u64 << w) - 1 }
    }

    pub(super) fn cmp(&mut self, op: Op, a: Term, b: Term) -> Term {
        self.require_same_width(a, b, "comparison");
        // Two literals compare to a literal, and the result is a *predicate*: a
        // one-bit constant, not one carrying the operand width. That distinction is
        // the whole point of the fold -- a comparison node stores its operands'
        // width (`Op::Eq` on two `u32` has width 32) even though it denotes one bit,
        // so leaving the folded node wide would hand a later width check a term of
        // the wrong shape. Returning the one-bit constant is what the blaster would
        // have computed, in one node instead of a chain of XOR/AND gates.
        //
        // This is what lets a *constant* dividend fold all the way through the
        // restoring divider: the loop's `ule(y, rem)` compares two literals at every
        // step, so with this fold the whole divider collapses to the quotient instead
        // of building `w` stages of adder and mux.
        let na = self.node_of(a);
        let nb = self.node_of(b);
        if na.op == Op::Const && nb.op == Op::Const && na.width == nb.width {
            let x = self.const_of(a);
            let y = self.const_of(b);
            let r = match op {
                Op::Eq => x == y,
                Op::Ult => x < y,
                Op::Ule => x <= y,
                _ => false,
            };
            return self.konst(u64::from(r), 1);
        }
        let w = self.width_of(a);
        self.mk_term(Node { op, a: a.0, b: b.0, c: 0, width: w, hi: 0 })
    }

    pub(super) fn un_bool(&mut self, op: Op, a: Term) -> Term {
        if op == Op::Not {
            let n = self.node_of(a);
            // `!!p == p`. Both widths have to be 1. The inner `Not` is 1-bit by
            // construction, but its *child* need not be: a comparison node carries the
            // operand width (`Op::Eq` on two `u32` has width 32) even though it denotes a
            // single bit. Returning that child would hand the caller a wide term where a
            // predicate belongs, and a later `require_same_width` then marks the arena
            // ill-formed -- which turns a decidable query into `Unknown`.
            if n.op == Op::Not && n.width == 1 && self.width_of(Term(n.a)) == 1 {
                return Term(n.a);
            }
            // `!0 == 1`, `!1 == 0`.
            if n.op == Op::Const && n.width == 1 {
                return self.konst((n.a as u64) ^ 1, 1);
            }
        }
        self.mk_term(Node { op, a: a.0, b: 0, c: 0, width: 1, hi: 0 })
    }

    /// Change a term's width, keeping the low bits and zero-filling any new ones.
    ///
    /// Deliberately *not* constant-folded, though the value is computable. The
    /// frontend spells a *named* bound (`i8::MIN`) as `truncate(word(k, 64), w)`
    /// precisely so that it does *not* hash-cons with the literal `word(k, w)`:
    /// `i8::MIN` and `128i8` are the same eight bits, and the literal-range
    /// bookkeeping keys on the term id to tell a legal bound from an illegal
    /// literal. Folding a literal through `Trunc` merges the two and makes
    /// `y == i8::MIN` inherit `128i8`'s out-of-range envelope, so a valid contract
    /// is refused. Nothing is lost by leaving it: the folds that carry the
    /// divider's constant path are in [`Self::cmp`] and [`Self::bin_word`].
    pub(super) fn trunc(&mut self, a: Term, width: u8) -> Term {
        let src = self.width_of(a);
        self.mk_term(Node { op: Op::Trunc, a: a.0, b: src as u32, c: 0, width, hi: 0 })
    }

    pub(super) fn shift(&mut self, op: Op, a: Term, k: u32) -> Term {
        let w = self.width_of(a);
        self.mk_term(Node { op, a: a.0, b: k, c: 0, width: w, hi: 0 })
    }
}
