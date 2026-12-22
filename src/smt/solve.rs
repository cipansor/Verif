//! Bit-blasting a term into the BDD, and answering a query from the diagram or the SAT fallback.

use crate::smt::arena::Ctx;
use crate::smt::bdd::{FALSE, TRUE, bdd_var};
use crate::smt::limits::{BLAST_MEMO_N, MAX_BLAST_STEPS, MAX_CEX, MAX_VARS, MAX_WALK_DEPTH};
use crate::smt::term::{Op, Term};
use crate::smt::verdict::{Cex, Verdict};

impl Ctx {
    fn blast(&mut self, t: Term, out: &mut [u32; 64]) {
        // Bound the *depth* before the step budget, because a step budget cannot see a
        // stack overflow: a 262-level walk is a few hundred steps. See `MAX_WALK_DEPTH`.
        self.walk_depth += 1;
        if self.walk_depth > MAX_WALK_DEPTH {
            self.overflow = true;
            out.fill(FALSE);
            self.walk_depth -= 1;
            return;
        }
        self.blast_bounded(t, out);
        self.walk_depth -= 1;
    }

    /// [`Self::blast`] with the depth already charged. Split so the guard has one place to
    /// unwind from, which is what keeps `walk_depth` correct on the early returns below.
    fn blast_bounded(&mut self, t: Term, out: &mut [u32; 64]) {
        // Bound the work before doing any of it. See `MAX_BLAST_STEPS`: the memo below
        // makes the fold walks cheap, but only this counter makes the pass *guaranteed* to
        // end. Tripping it sets `overflow`, which routes the query to the SAT engine and
        // from there to `Unknown` -- never to a verdict about a half-built diagram.
        self.blast_steps = self.blast_steps.saturating_add(1);
        if self.blast_steps > MAX_BLAST_STEPS {
            self.overflow = true;
            out.fill(FALSE);
            return;
        }
        // Check `stale` first, so once any stale handle has been touched the whole
        // traversal stops. Checking only the current node is not enough: a constructor can
        // read a stale node and then *build* a current node that refers back to the stale
        // id, so the graph contains a cycle whose every node is current. Stopping the
        // whole traversal on the first stale touch is what breaks it.
        //
        // `overflow` is checked here for the same reason and it is not optional: once the
        // node table is full every `mk_node` returns `FALSE` *without* setting `overflow`
        // again, so nothing below this point can notice, and the traversal keeps recursing.
        // A term built by a fold (`pow`, the divider) is a DAG with heavy sharing, and
        // walking it to completion visits a shared subterm once per path to it -- millions
        // of times for a 32-step fold. That is not a slow answer, it is a hang: the query
        // never returns to the caller that would have fallen back to the SAT engine. The
        // check turns "the arena is full" into "stop now", and the caller's `overflow` test
        // then routes the query to the fallback.
        if self.stale || t.gen_bits() != self.gen_masked() {
            self.stale = true;
            out.fill(FALSE);
            return;
        }
        // `overflow` stops the walk too, but it is *not* `stale`: an overflowed arena is a
        // full one, not a wrong one, and the caller routes it to the SAT fallback rather
        // than refusing. Setting `stale` here would turn a fallback into a refusal and
        // would hide the SAT engine behind a query that never reaches it.
        if self.overflow {
            out.fill(FALSE);
            return;
        }
        let n = self.node_of(t);
        let w = n.width as usize;
        // The output buffer is `[u32; 64]`, so a term wider than a word cannot be
        // represented. `var`/`word`/`truncate` all bound their width, but a term reached
        // through a path that did not (or a future constructor that forgets) must be
        // *refused*, not allowed to index past the buffer: an out-of-range slice here
        // panicked inside the solver, which turns a malformed specification into an
        // unwind rather than an `Unknown`. Marking the query ill-formed keeps the
        // failure an answer.
        if w == 0 || w > 64 {
            self.ill_formed = true;
            out.fill(FALSE);
            return;
        }
        // The memo turns the shared-DAG walk from exponential into linear. See
        // `BLAST_MEMO_N`. A hit is always sound: the key is the term id, and identical ids
        // mean identical terms, whose blasted bits are deterministic.
        let memo_i = (t.0 as usize) & (BLAST_MEMO_N - 1);
        if self.blast_memo_key[memo_i] == t.0 {
            out[..w].copy_from_slice(&self.blast_memo_bits[memo_i][..w]);
            return;
        }
        match n.op {
            Op::Var => {
                let idx = n.a;
                for (bit, slot) in out[..w].iter_mut().enumerate() {
                    *slot = self.mk_node(bdd_var(idx, bit as u32), FALSE, TRUE);
                }
            }
            Op::Const => {
                let v = self.const_value(t);
                for (bit, slot) in out[..w].iter_mut().enumerate() {
                    *slot = self.bit((v >> bit) & 1 == 1);
                }
            }
            Op::Not => {
                let mut a = [FALSE; 64];
                self.blast(Term(n.a), &mut a);
                for bit in 0..w {
                    out[bit] = self.neg(a[bit]);
                }
            }
            Op::And | Op::Or | Op::Xor => {
                let mut a = [FALSE; 64];
                let mut b = [FALSE; 64];
                self.blast(Term(n.a), &mut a);
                self.blast(Term(n.b), &mut b);
                for bit in 0..w {
                    out[bit] = match n.op {
                        Op::And => self.and(a[bit], b[bit]),
                        Op::Or => self.or(a[bit], b[bit]),
                        _ => self.xor(a[bit], b[bit]),
                    };
                }
            }
            Op::Shl | Op::LShr | Op::Shr => {
                let mut a = [FALSE; 64];
                self.blast(Term(n.a), &mut a);
                let sh = n.b as usize;
                let sign = a[w - 1];
                for (bit, slot) in out[..w].iter_mut().enumerate() {
                    *slot = match n.op {
                        // `bit >= sh` is checked first so `bit - sh` cannot wrap.
                        Op::Shl if bit >= sh => a[bit - sh],
                        Op::Shl => FALSE,
                        // `sh < w - bit`, not `bit + sh < w`. The shift amount is
                        // a `u32` the user can write as `u32::MAX`; on a 32-bit
                        // target `bit + sh` overflows there, and a release build
                        // would then select `a[bit + sh]` -- reading an input bit
                        // where the result is defined to be zero. Comparing
                        // against `w - bit` (always in `1..=w`, since `bit < w`)
                        // keeps both sides small.
                        Op::LShr if sh < w - bit => a[bit + sh],
                        Op::LShr => FALSE,
                        // Arithmetic right shift replicates the sign bit.
                        _ if sh < w - bit => a[bit + sh],
                        _ => sign,
                    };
                }
            }
            Op::Add => {
                let mut a = [FALSE; 64];
                let mut b = [FALSE; 64];
                self.blast(Term(n.a), &mut a);
                self.blast(Term(n.b), &mut b);
                let mut carry = FALSE;
                for bit in 0..w {
                    let axb = self.xor(a[bit], b[bit]);
                    out[bit] = self.xor(axb, carry);
                    let ab = self.and(a[bit], b[bit]);
                    let cx = self.and(carry, axb);
                    carry = self.or(ab, cx);
                }
            }
            Op::Sub => {
                let mut a = [FALSE; 64];
                let mut b = [FALSE; 64];
                self.blast(Term(n.a), &mut a);
                self.blast(Term(n.b), &mut b);
                let mut borrow = TRUE; // a + ~b + 1
                for bit in 0..w {
                    let nb = self.neg(b[bit]);
                    let axb = self.xor(a[bit], nb);
                    out[bit] = self.xor(axb, borrow);
                    let ab = self.and(a[bit], nb);
                    let cx = self.and(borrow, axb);
                    borrow = self.or(ab, cx);
                }
            }
            Op::Mul => {
                // One constant operand makes this a sum of shifts instead of a
                // schoolbook multiply. `x * c` is `sum over the set bits k of c of
                // (x << k)`, which is *exact* -- it is the distributive law, not an
                // approximation -- and it is `popcount(c)` shift-adds rather than
                // `w^2` AND/XOR rows, so `x * 4` is one shift and `x * 255` is eight
                // additions where the multiply was 64 rows.
                //
                // This is the same shape the frontend's overflow predicate needs:
                // `i * 4`, an index scaled by an element size. It also makes the
                // *signed* case cheap, because the identity holds for a two's
                // complement word regardless of sign -- no widening is needed to
                // build the product, only to decide whether it wrapped.
                //
                // `c == 0` yields zero and `c == 1` yields `x` with no shifts at all.
                if let Some(c) = self.const_operand(Term(n.a), Term(n.b)) {
                    let operand = self.other_operand(Term(n.a), Term(n.b));
                    let mut x = [FALSE; 64];
                    self.blast(operand, &mut x);
                    // `c == 0` is the product zero, which is also what an accumulator
                    // left untouched would be -- but the shifts below never run for it,
                    // so the fill is what makes that case right rather than whatever the
                    // buffer happened to hold.
                    out[..w].fill(FALSE);
                    for k in 0..w as u32 {
                        if (c >> k) & 1 == 0 {
                            continue;
                        }
                        // `x << k` at width `w`: bits below `k` are zero, and the bits
                        // at and above `k` come from `x` at `bit - k`.
                        // A full adder, matching the schoolbook arm below: the sum is
                        // `out ^ shifted ^ carry`, and the carry out is
                        // `(out & shifted) | (carry & (out ^ shifted))`. Dropping the
                        // `^ carry` from the sum is the one-line version of this that
                        // looks right and is not -- it agrees whenever the accumulator
                        // bit and the shift agree, which is most of the time.
                        let mut carry = FALSE;
                        for bit in 0..w {
                            let shifted =
                                if (bit as u32) < k { FALSE } else { x[bit - k as usize] };
                            let s1 = self.xor(out[bit], shifted);
                            let s2 = self.xor(s1, carry);
                            let c1 = self.and(out[bit], shifted);
                            let c2 = self.and(carry, s1);
                            carry = self.or(c1, c2);
                            out[bit] = s2;
                        }
                    }
                    // Only the low `w` bits of `c` can contribute: `x << k` for
                    // `k >= w` is zero at this width, which is the `0..w` bound above.
                } else {
                    let mut a = [FALSE; 64];
                    let mut b = [FALSE; 64];
                    self.blast(Term(n.a), &mut a);
                    self.blast(Term(n.b), &mut b);
                    out[..w].fill(FALSE);
                    for j in 0..w {
                        let mut carry = FALSE;
                        for i in j..w {
                            let partial = self.and(a[i - j], b[j]);
                            let s1 = self.xor(out[i], partial);
                            let s2 = self.xor(s1, carry);
                            let c1 = self.and(out[i], partial);
                            let c2 = self.and(carry, s1);
                            carry = self.or(c1, c2);
                            out[i] = s2;
                        }
                    }
                }
            }
            Op::Eq => {
                let mut a = [FALSE; 64];
                let mut b = [FALSE; 64];
                self.blast(Term(n.a), &mut a);
                self.blast(Term(n.b), &mut b);
                let mut acc = TRUE;
                for bit in 0..w {
                    let x = self.xor(a[bit], b[bit]);
                    let nx = self.neg(x);
                    acc = self.and(acc, nx);
                }
                out[0] = acc;
            }
            Op::Ult | Op::Ule => {
                let mut a = [FALSE; 64];
                let mut b = [FALSE; 64];
                self.blast(Term(n.a), &mut a);
                self.blast(Term(n.b), &mut b);
                let mut lt = FALSE;
                let mut eq = TRUE;
                for bit in (0..w).rev() {
                    let na = self.neg(a[bit]);
                    let nab = self.and(na, b[bit]);
                    let lt_here = self.and(eq, nab);
                    lt = self.or(lt, lt_here);
                    let x = self.xor(a[bit], b[bit]);
                    let e = self.neg(x);
                    eq = self.and(eq, e);
                }
                out[0] = if n.op == Op::Ule { self.or(lt, eq) } else { lt };
            }
            Op::Ite => {
                let mut c = [FALSE; 64];
                let mut t = [FALSE; 64];
                let mut e = [FALSE; 64];
                self.blast(Term(n.a), &mut c);
                self.blast(Term(n.b), &mut t);
                self.blast(Term(n.c), &mut e);
                for bit in 0..w {
                    out[bit] = self.ite_node(c[0], t[bit], e[bit]);
                }
            }
            Op::Trunc => {
                let mut a = [FALSE; 64];
                self.blast(Term(n.a), &mut a);
                let src = n.b as usize;
                for (bit, slot) in out[..w].iter_mut().enumerate() {
                    // Widening zero-fills; narrowing drops the high bits. One
                    // expression covers both because the source is only read
                    // where it exists.
                    *slot = if bit < src { a[bit] } else { FALSE };
                }
            }
        }
        // Memoise the result, but never after an overflow: an overflowed pass produced a
        // truncated diagram, and caching it would hand that truncation to a later query.
        if !self.overflow {
            self.blast_memo_key[memo_i] = t.0;
            self.blast_memo_bits[memo_i] = *out;
        }
    }

    fn blast_bool(&mut self, t: Term) -> u32 {
        let mut buf = [FALSE; 64];
        self.blast(t, &mut buf);
        buf[0]
    }

    // ------------------------- models -------------------------

    /// Walk from `root` to a terminal, collecting a bit assignment. When
    /// `want_false` is set we steer toward `FALSE` (a counterexample for a
    /// validity query); otherwise toward `TRUE` (a satisfying model).
    fn model(&self, root: u32, want_false: bool) -> Cex {
        let mut bits = [0u64; MAX_VARS];
        let mut touched = [false; MAX_VARS];
        let target = if want_false { FALSE } else { TRUE };
        let mut node = root;
        while node > TRUE {
            let v = self.var[node as usize];
            let idx = (v >> 6) as usize;
            let bit = v & 63;
            let lo = self.lo[node as usize];
            let hi = self.hi[node as usize];
            // Every variable on the path belongs in the model, including those
            // whose value is 0. Recording only the `hi` branches would silently
            // drop zero-valued variables and make `value_of` return `None`.
            touched[idx] = true;
            if lo == target {
                node = lo;
            } else if hi == target {
                bits[idx] |= 1u64 << bit;
                node = hi;
            } else if lo != TRUE && lo != FALSE {
                node = lo;
            } else {
                bits[idx] |= 1u64 << bit;
                node = hi;
            }
        }
        let mut cex = Cex { assignments: [(0, 0, 0); MAX_CEX], n: 0, total: 0 };
        for idx in 0..MAX_VARS {
            if touched[idx] {
                // Count every touched variable, whether or not it fits. The count is what
                // makes truncation visible: `n < total` means the witness has a hole, and
                // a caller that cannot see the hole will treat a partial model as a whole
                // one. The assignments that do fit are still recorded.
                cex.total += 1;
                if (cex.n as usize) < MAX_CEX {
                    let w = self.var_width[idx];
                    cex.assignments[cex.n as usize] = (idx as u32, w, bits[idx]);
                    cex.n += 1;
                }
            }
        }
        cex
    }

    pub(super) fn query_valid(&mut self, t: Term) -> Verdict {
        self.blast_steps = 0;
        self.apply_steps = 0;
        self.sat_blast_steps = 0;
        self.walk_depth = 0;
        let node = self.blast_bool(t);
        if self.stale || self.ill_formed || self.var_overflow {
            return Verdict::Unknown;
        }
        if !self.overflow {
            return match node {
                TRUE => Verdict::Valid,
                FALSE => Verdict::Unsat,
                _ => Verdict::Counterexample(self.model(node, true)),
            };
        }
        // The BDD arena filled, so the diagram is a truncated approximation and cannot be
        // trusted for *either* verdict. The term graph itself is intact, so hand the same
        // query to the SAT engine, which does not have a canonical-form wall.
        self.query_valid_sat(t)
    }

    pub(super) fn query_model(&mut self, t: Term) -> Verdict {
        self.blast_steps = 0;
        self.apply_steps = 0;
        self.sat_blast_steps = 0;
        self.walk_depth = 0;
        let node = self.blast_bool(t);
        if self.stale || self.ill_formed || self.var_overflow {
            return Verdict::Unknown;
        }
        if !self.overflow {
            return match node {
                TRUE => Verdict::Valid,
                FALSE => Verdict::Unsat,
                _ => Verdict::Counterexample(self.model(node, false)),
            };
        }
        self.query_model_sat(t)
    }

    /// `prove` via the SAT engine: the query is valid iff `!t` is unsatisfiable.
    ///
    /// Falls back to `Unknown` when the encoding itself overflows a capacity, because a
    /// truncated encoding proves nothing -- reporting `Valid` from one would be exactly the
    /// lie the BDD engine refuses to tell.
    fn query_valid_sat(&mut self, t: Term) -> Verdict {
        let mut enc_overflow = false;
        let (sat, model) = crate::sat::query(|cnf| {
            let mut bits = [cnf.false_lit(); crate::bitblast::MAX_BITS];
            crate::bitblast::blast(self, cnf, t, &mut bits);
            enc_overflow = cnf.overflowed();
            if enc_overflow {
                return cnf.true_lit();
            }
            bits[0].not()
        });
        // `ill_formed` is checked here too: the SAT blaster refuses an unrepresentable
        // width by marking the query, and a refusal has to outrank the verdict it produced.
        if enc_overflow || self.stale || self.ill_formed || self.var_overflow {
            return Verdict::Unknown;
        }
        match sat {
            crate::sat::Sat::Sat => Verdict::Counterexample(self.cex_from_sat(|i| model.bit(i))),
            crate::sat::Sat::Unsat => Verdict::Valid,
            crate::sat::Sat::Unknown => Verdict::Unknown,
        }
    }

    /// `find_model` via the SAT engine: satisfiable iff `t` is satisfiable.
    fn query_model_sat(&mut self, t: Term) -> Verdict {
        let mut enc_overflow = false;
        let (sat, model) = crate::sat::query(|cnf| {
            let mut bits = [cnf.false_lit(); crate::bitblast::MAX_BITS];
            crate::bitblast::blast(self, cnf, t, &mut bits);
            enc_overflow = cnf.overflowed();
            if enc_overflow {
                return cnf.true_lit();
            }
            bits[0]
        });
        if enc_overflow || self.stale || self.ill_formed || self.var_overflow {
            return Verdict::Unknown;
        }
        match sat {
            crate::sat::Sat::Sat => Verdict::Counterexample(self.cex_from_sat(|i| model.bit(i))),
            crate::sat::Sat::Unsat => Verdict::Unsat,
            crate::sat::Sat::Unknown => Verdict::Unknown,
        }
    }
}
