//! Comparison and the bitwise levels.

use crate::mir::parse::Ty;
use crate::mir::spec::contract::SpecError;
use crate::mir::spec::parser::Parser;
use crate::mir::spec::sign::Sign;
use crate::mir::spec::token::Tok;
use crate::smt;
use crate::smt::{Pred, Var};

impl<'a> Parser<'a> {
    pub(super) fn parse_cmp(&mut self) -> Result<Pred, SpecError> {
        // `true` / `false` as whole predicates, so a contract can say
        // `requires: true` when the function really has no precondition.
        if let Some(Tok::Ident(n)) = self.peek() {
            if n == "true" || n == "false" {
                let v = n == "true";
                self.pos += 1;
                return Ok(smt::truth(v));
            }
        }
        // `ret.is_ok()` / `ret.is_some()` / `ret.is_err()` / `ret.is_none()` as a
        // whole predicate. These are the *discriminant* predicates of an
        // enum-returning function, and they are total over the tag -- there is no
        // path on which they are unreadable -- so they are admitted here rather
        // than through the payload guard a bare `ret.Ok` needs. A contract that
        // writes them on a function whose return is *not* an enum is refused: the
        // tag it would test does not exist.
        if let Some(p) = self.try_ret_variant_method()? {
            return Ok(p);
        }
        if self.bang_is_predicate() && self.eat_op("!") {
            // A payload clause is *scoped* to its variant, and the scope wraps the
            // whole clause, including a negation. So the operand is parsed with the
            // inner guard suppressed (`in_negation`), and the discriminant guard is
            // applied to the *negated* predicate afterwards: `!(ret.Ok == 9)` reads
            // `tag == 0 => payload != 9` (true on an `Err` return, vacuously), not
            // `!(tag == 0 => payload == 9)` (false there -- a false refutation).
            let start = self.pos;
            let saved = self.in_negation;
            self.in_negation = true;
            let inner = self.parse_cmp();
            self.in_negation = saved;
            let inner = inner?;
            let negated = smt::not(inner);
            // The guard is read *before* the group's range is treated as handled, so
            // the scan sees the payload names the negation covers. The group path
            // already recorded the range in `guarded_groups`, so the enclosing
            // conjunct's scan will not apply a *second* guard on top of this one.
            let (guard, distinct) = self.ret_payload_guard_for(start, self.pos);
            // A negation that spans *two* variants (`!(ret.Ok == 9 && ret.Err == 8)`)
            // has no single scope: the conjunction is vacuous per variant, and its
            // negation would have to hold on both, which is not what the source
            // means. Refusing is the honest reading -- a skip, not a verdict against
            // a guard that cannot be stated.
            if distinct > 1 {
                return Err(self.err(
                    "a negated clause names payloads of more than one variant, which \
                     has no single scope",
                ));
            }
            return Ok(match guard {
                Some(g) => smt::implies(g, negated),
                None => negated,
            });
        }
        // A parenthesized *predicate*, as in `!(a == MIN && b == -1)`. Which
        // meaning a `(` has is decided by a lookahead to its matching `)`: if a
        // comparator appears at that level it is a predicate, otherwise it is
        // arithmetic and `parse_expr` below handles it.
        if matches!(self.peek(), Some(Tok::Op(o)) if o == "(") && self.paren_is_predicate() {
            let group_start = self.pos;
            self.pos += 1;
            let inner = self.parse_or()?;
            if !self.eat_op(")") {
                return Err(self.err("missing `)`"));
            }
            // The group's inner conjuncts are already guarded per variant by
            // `parse_and`. Record the group's token range so the enclosing
            // conjunct's scan does not guard the *same* payload names a second time
            // with a combined `tag == a && tag == b`, which is unsatisfiable and
            // makes the group vacuously true (see `guarded_groups`).
            self.guarded_groups.push((group_start, self.pos));
            return Ok(inner);
        }
        let (left, ls) = self.parse_expr()?;
        for op in ["==", "!=", "<=", ">=", "<", ">"] {
            if self.eat_op(op) {
                let (right, rs) = self.parse_expr()?;
                // Both sides of a Rust comparison have the same signedness (the
                // language will not compare an `i8` with a `u8`), so the typed
                // operand decides it and a literal on one side leaves the other to
                // say. With *no* typed operand the reading is a guess, and where
                // the two readings differ the shape is refused.
                //
                // The two readings differ whenever an operand is `Opaque` -- an
                // untyped constant that is not a bare literal (the complement of
                // one, or a fold of untyped operands). Such a constant has no type
                // of its own, and Rust defaults an untyped constant to `i32`, so
                // `!0` is `-1` and `!0 == 255` is `false`; the reader carries the
                // complement as a bit pattern at the scope's width, so it built
                // `255u8 == 255` and *verified* `ensures: !0 == 255` -- a false
                // proof, and one the maintainer's ordering-only refusal left open
                // because `==`/`!=` "compare bit patterns". They do not here: the
                // two readings are different *values* (`-1` vs `255`), not a
                // different ordering of one value. So an opaque operand with no
                // typed partner is refused at *every* comparison, not only the
                // ordering ones. Two bare literals stay unambiguous (`2 == 2`), and
                // any typed operand fixes the reading, so the common cases read.
                let signed = match Sign::resolve(ls, rs) {
                    Some(b) => b,
                    None => {
                        if ls.ambiguous() || rs.ambiguous() {
                            return Err(self.err(
                                "a comparison with no typed operand is sign-ambiguous: an untyped \
                                 constant reads differently as signed and as unsigned",
                            ));
                        }
                        false
                    }
                };
                // A *signed* constant cannot meet an *unsigned* typed operand.
                // Rust infers a literal's type from the operand it is compared
                // with, and `x == -1` for a `u8` does not compile ("cannot apply
                // unary operator `-` to type `u8`"). The reader carries the
                // negation as a bit pattern at the operand's width, so it would
                // read `x == -1` as `x == 255` -- a wrong *value*, and
                // `ensures: ret == 255` was verified for a body returning `x`,
                // which is a false proof. So the shape is refused.
                self.refuse_mixed_signedness(left, ls, right, rs)?;
                // A literal is written without a type, so its width comes from
                // the operand it meets. Sizing it from the widest name in scope
                // makes `ret <= 255` a 64-bit comparison whenever a slice or
                // array length is also in scope, and an 8-bit `ret` against a
                // 64-bit constant is ill-formed -- which poisons *every*
                // obligation in the run, not just this one.
                let (left, right) =
                    self.align_widths(left, ls, right, rs, Sign::from_bool(signed))?;
                return Ok(match op {
                    "==" => smt::eq(left, right),
                    "!=" => smt::not(smt::eq(left, right)),
                    "<=" if signed => smt::sle(left, right),
                    ">=" if signed => smt::sge(left, right),
                    "<" if signed => smt::slt(left, right),
                    ">" if signed => smt::sgt(left, right),
                    "<=" => smt::ule(left, right),
                    ">=" => smt::ule(right, left),
                    "<" => smt::ult(left, right),
                    ">" => smt::ult(right, left),
                    _ => unreachable!(),
                });
            }
        }
        // A bare one-bit value at the predicate position *is* a `bool`: a
        // `bool`-returning function's `ensures: ret`, a bare bool argument, or
        // `!ret` (a one-bit complement). Rust requires a `bool` here, and a
        // one-bit word is exactly what a `bool` is, so reading it as `v != 0` is
        // the value the type means. A word wider than one bit has no such reading
        // and is still refused -- a bare `u32` is not a predicate.
        if smt::bits(left) == 1 {
            return Ok(smt::not(smt::eq_const(left, 0)));
        }
        Err(self.err("expected a comparison operator"))
    }

    /// An arithmetic expression, plus whether it is *signed*.
    ///
    /// The flag is carried alongside the value because a comparison's meaning
    /// depends on it, and the grammar has no casts or type names to recover it
    /// later. An expression is signed when any name in it is, which is exact:
    /// Rust would reject a mixed-sign arithmetic expression.
    ///
    /// The ladder mirrors Rust's precedence, so the entry point is the *loosest*
    /// level and each level's operands are the next tighter one:
    /// `|` < `^` < `&` < `<< >>` < `+ -` < `* / %`. Getting this order wrong is
    /// not a cosmetic matter: `x & 1 + 1` is `x & (1 + 1)` in Rust, and reading it
    /// as `(x & 1) + 1` makes a contract pass or fail against a different number.
    pub(super) fn parse_expr(&mut self) -> Result<(Var, Sign), SpecError> {
        self.parse_bitor()
    }

    fn parse_bitor(&mut self) -> Result<(Var, Sign), SpecError> {
        let (mut left, mut sgn) = self.parse_bitxor()?;
        while self.eat_op("|") {
            let (r, rs) = self.parse_bitxor()?;
            self.refuse_mixed_signedness(left, sgn, r, rs)?;
            let (pl, pr) = (left, r);
            let (l, r) = self.align_widths(left, sgn, r, rs, Sign::combine(sgn, rs))?;
            left = smt::bor(l, r);
            self.record_range_union(left, pl, pr);
            sgn = Sign::combine(sgn, rs);
        }
        Ok((left, sgn))
    }

    fn parse_bitxor(&mut self) -> Result<(Var, Sign), SpecError> {
        let (mut left, mut sgn) = self.parse_bitand()?;
        while self.eat_op("^") {
            let (r, rs) = self.parse_bitand()?;
            self.refuse_mixed_signedness(left, sgn, r, rs)?;
            let (pl, pr) = (left, r);
            let (l, r) = self.align_widths(left, sgn, r, rs, Sign::combine(sgn, rs))?;
            left = smt::bxor(l, r);
            self.record_range_union(left, pl, pr);
            sgn = Sign::combine(sgn, rs);
        }
        Ok((left, sgn))
    }

    fn parse_bitand(&mut self) -> Result<(Var, Sign), SpecError> {
        let (mut left, mut sgn) = self.parse_shift()?;
        while self.eat_op("&") {
            let (r, rs) = self.parse_shift()?;
            self.refuse_mixed_signedness(left, sgn, r, rs)?;
            let (pl, pr) = (left, r);
            let (l, r) = self.align_widths(left, sgn, r, rs, Sign::combine(sgn, rs))?;
            left = smt::band(l, r);
            self.record_range_union(left, pl, pr);
            sgn = Sign::combine(sgn, rs);
            // `a & mask` is a width-independent *value* when the *whole* result
            // is constant and the mask is width-independent: `&` keeps only the
            // mask's low bits, which are the same at any width, so `(!0 & 1)` is
            // `1` at any width and may widen exactly like a literal. Only that
            // case is marked `Literal` -- carrying it as opaque refused the
            // widening, dropping `(x as u16) == (!0 & 1)`.
            //
            // A *symbolic* masked operand must keep its own sign. Marking it
            // `Literal` would erase a typed argument's type: `x & 128` for a `u8`
            // is still a `u8`, and `Literal` made `refuse_mixed_signedness` accept
            // `(x & 128) == y` for a signed `y`, a pairing rustc rejects (E0308).
            //
            // A *constant* result may be marked `Literal` (a width-independent
            // value that may widen) only when **neither operand carries a type**.
            // A typed operand -- signed *or* unsigned -- fixes the result's type,
            // and `&` cannot erase it: `-1i8 & 1` is an `i8` and `1u8 & 1` is a
            // `u8`, even though both compute the small positive `1`. Marking
            // either `Literal` hid the type, so `(...) == y` against a partner of
            // the *other* signedness -- `E0308` in Rust -- was read as `1 == y`
            // and decided. `(!0 & 1)` has no typed operand (`!0` is `Opaque`, `1`
            // a bare literal), so it still widens exactly.
            if self.const_value(left).is_some()
                && (sgn == Sign::Literal || rs == Sign::Literal)
                && Sign::combine(sgn, rs).typed().is_none()
            {
                // `&` keeps only the mask's low bits, so the *value* is
                // width-independent and may widen like a literal -- but the operand
                // literals are still range-checked by Rust (`!200 & 64` is rejected
                // for its `200`, `!128 & 255` for its `128`). Those literals travel
                // in the operands' `Opaque` envelopes, not the `range` map, so they
                // must be folded into the result *before* the sign is downgraded and
                // the envelopes are lost. The result term is a compound `&` node,
                // never hash-consed with a bare literal, so recording on it cannot
                // pollute an unrelated constant the way the complement's own value
                // term did.
                if let Some((lo, hi)) = Sign::union_env(sgn.opaque_operand(), rs.opaque_operand()) {
                    self.record_range(left, lo, hi);
                }
                sgn = Sign::Literal;
            }
        }
        Ok((left, sgn))
    }

    /// The width Rust infers for the shift amount at the cursor, so the amount's
    /// bare literals are floored at that width instead of a blind `i32`.
    ///
    /// An amount's type is not tied to the shifted operand's, so an unsuffixed
    /// amount defaults to `i32`. A *typed* operand at the amount's own level -- a
    /// suffixed literal (`1u8`), a cast (`n as u8`) -- instead fixes the amount's
    /// type to its width, and every bare literal in the amount takes that width.
    /// Reading `1u8 + (2 << 7)` as `i32` built the inner `2 << 7` as `256` and
    /// refused a shift rustc accepts (`2 << 7` is `0u8` there, so the amount is
    /// `1u8`).
    ///
    /// The scan mirrors the grammar rather than flattening it, because only an
    /// operand at the *amount's own level* fixes its type. In `2 << 7u8` the suffix
    /// is inside the nested shift's *amount*, not an operand of the outer shift, so
    /// it does not make the outer amount `u8`: the outer amount is the `i32`
    /// `2 << 7u8` = `256`, a rustc overflow. A flat scan that took any suffix would
    /// read the outer amount as `u8` and accept a program rustc rejects.
    pub(super) fn amount_width(&self) -> u8 {
        match self.scan_amount_add(self.pos).0 {
            0 => 32,
            w => w,
        }
    }

    /// Scan an add-level term (the amount's own level) for a typed operand,
    /// returning its width and the index just past the scanned span.
    fn scan_amount_add(&self, mut i: usize) -> (u8, usize) {
        loop {
            let (w, j) = self.scan_amount_mul(i);
            if w != 0 {
                return (w, j);
            }
            i = j;
            match self.toks.get(i) {
                Some(Tok::Op(o)) if o == "+" || o == "-" => i += 1,
                _ => return (0, i),
            }
        }
    }

    /// Scan a mul-level term for a typed operand.
    fn scan_amount_mul(&self, mut i: usize) -> (u8, usize) {
        loop {
            let (w, j) = self.scan_amount_atom(i);
            if w != 0 {
                return (w, j);
            }
            i = j;
            match self.toks.get(i) {
                Some(Tok::Op(o)) if o == "*" || o == "/" || o == "%" => i += 1,
                _ => return (0, i),
            }
        }
    }

    /// Scan one atom (any unary prefixes, and a trailing cast) for a typed width.
    ///
    /// A parenthesized group is scanned at the amount's own level, so a suffix
    /// inside a nested shift's amount is not mistaken for the amount's own type.
    /// A cast fixes the width and *overrides* what it casts -- `(1u8) as u16` is a
    /// `u16` amount, so the inner `1u8` must not win.
    fn scan_amount_atom(&self, i: usize) -> (u8, usize) {
        let mut i = i;
        while matches!(self.toks.get(i), Some(Tok::Op(o)) if o == "-" || o == "!") {
            i += 1;
        }
        let (mut w, mut j) = match self.toks.get(i) {
            Some(Tok::Num(_, Some((w, _)))) => (u8::min(*w, 64), i + 1),
            Some(Tok::Op(o)) if o == "(" => (self.scan_amount_add(i + 1).0, self.after_paren(i)),
            _ => (0, i + 1),
        };
        if matches!(self.toks.get(j), Some(Tok::Ident(n)) if n == "as") {
            if let Some(Tok::Ident(ty)) = self.toks.get(j + 1) {
                if let Some(cw) = Ty::parse(ty).width() {
                    w = cw.min(64);
                    j += 2;
                }
            }
        }
        (w, j)
    }

    /// The index just past the `)` matching the `(` at `i`.
    fn after_paren(&self, i: usize) -> usize {
        let mut depth = 0usize;
        let mut j = i;
        while let Some(t) = self.toks.get(j) {
            match t {
                Tok::Op(o) if o == "(" => depth += 1,
                Tok::Op(o) if o == ")" => {
                    depth -= 1;
                    if depth == 0 {
                        return j + 1;
                    }
                }
                _ => {}
            }
            j += 1;
        }
        j
    }
}
