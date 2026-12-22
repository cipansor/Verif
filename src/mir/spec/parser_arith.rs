//! Shift, additive, multiplicative and cast levels.

use crate::mir::spec::contract::SpecError;
use crate::mir::spec::parser::Parser;
use crate::mir::spec::sign::Sign;
use crate::mir::spec::token::Tok;
use crate::smt;
use crate::smt::Var;

impl<'a> Parser<'a> {
    /// The shift level: `<<` and `>>`, which bind tighter than `&` but looser
    /// than `+`.
    ///
    /// Two things make a shift unlike the other operators. Its result has the
    /// *left* operand's width, so the amount is a count rather than a value of
    /// that width and the two operands are deliberately *not* width-aligned. And
    /// `>>` means arithmetic or logical according to the left operand's sign, so
    /// a signed operand is the only thing that separates them -- which is why the
    /// signedness carried through decides it.
    ///
    /// The amount must be a *constant*. A symbolic amount is a barrel shifter
    /// (see `smt::shift_var`), and modelling one in a contract would mean
    /// agreeing with the body about what happens when the amount reaches the
    /// width -- a case rustc turns into a panic before the shift. Rather than
    /// guess at that interaction, a symbolic amount is refused, which leaves the
    /// function visibly undecided instead of silently mis-modelled. A constant at
    /// or above the width is a compile error in Rust and is refused here too.
    pub(super) fn parse_shift(&mut self) -> Result<(Var, Sign), SpecError> {
        let (mut left, sgn) = self.parse_add()?;
        while let Some(op) = self.eat_any(&["<<", ">>"]) {
            // The amount is a value of its *own* type, unconstrained by the
            // operand, so its bare literals are floored at the amount's inferred
            // width (`amount_width`): `i32` when nothing in the amount fixes a
            // type, or a typed operand's width when one does. The *operand* is not
            // floored: rustc reads `(2 << 7)` in an `i8` comparison at eight bits
            // (it accepts `y == (2 << 7)`, which is `y == 0` there).
            //
            // The floor is inherited, not recomputed, when the shift is itself
            // inside an amount: the enclosing type unifies inward through the
            // parentheses, so `x >> (1u8 + (2 << 7))` folds the inner `2 << 7` at
            // eight bits. Recomputing from the inner amount's own tokens would miss
            // the outer `1u8` and build `256`, refusing a shift rustc accepts.
            let saved = self.amount_floor;
            self.amount_floor = if saved == 0 { self.amount_width() } else { saved };
            let amount = self.parse_add();
            self.amount_floor = saved;
            let (r, rs) = amount?;
            // An *opaque* amount (a complement, or a fold that touched one) has no
            // width of its own: `!254` is `-255` at the `i32` Rust infers -- a
            // negative shift amount, and an overflow error -- but `1` at eight bits.
            // Its value, and whether the shift is in range at all, depends on the
            // width the result is read at, so the shape is refused rather than read
            // at the scope's width. A bare literal or a fold of bare literals has
            // one value at any width (`1 + 1` is `2`), and `!0 & 1` is masked to
            // `1` and marked `Literal`, so those still read.
            if rs.is_opaque() {
                return Err(self.err(
                    "a shift amount that is an untyped complement is not modelled: its value \
                     depends on the operand's width",
                ));
            }
            // The amount must be *constant*, but not necessarily a bare literal:
            // `x >> 1 + 1` is `x >> 2` in Rust, and the additive level above has
            // already folded it. `const_value` evaluates a variable-free term, so a
            // folded constant is accepted while a symbolic amount still falls
            // through to the refusal below. Using the raw-literal `const_of` here
            // instead made `x >> 1 + 1` unreadable -- a dropped obligation on a
            // shape rustc accepts, and one the README's own examples use.
            let Some(k) = self.const_value(r) else {
                return Err(self.err("a shift amount in a contract must be a constant"));
            };
            let base = left;
            let w = smt::bits(left);
            if k >= w as u64 {
                return Err(
                    self.err(format!("shift amount {k} is not below the operand width {w}"))
                );
            }
            // An *untyped* operand has no width of its own: Rust infers it from
            // where the shift result is read, and that is not known here. The width
            // can be as narrow as 8 bits, so a shift of an untyped constant is
            // refused unless it is valid at *every* width it could be read at: the
            // amount below 8, and a literal operand that fits an 8-bit signed
            // value. Without this, the amount was checked against the *scope's*
            // width (32, from the `u32` name in scope), so `255 >> 8` passed and
            // `255 >> 8 <= x` for a `u8` `x` *verified* -- for a program rustc
            // rejects as an overflow (`255` is a `u8`, and a shift by its own width
            // is a compile error). The operand's value was never range-checked
            // either, so `(255 >> 1) >= y` for an `i8` `y` verified although rustc
            // rejects `255` as `literal out of range for i8`.
            //
            // An `Opaque` operand (a complement, or a fitted fold) needs no value
            // check: its value at any width is `-1`/`2^W - 1`, which fits that
            // width by construction.
            if !sgn.fixes_type() {
                if k >= 8 {
                    return Err(self.err(format!(
                        "a shift of an untyped constant by {k} is refused: the operand's width is \
                         inferred from where the result is read, and {k} is not below the \
                         narrowest width"
                    )));
                }
                if matches!(sgn, Sign::Literal | Sign::NegLiteral) {
                    let sval = self.signed_value(left, sgn.eval());
                    if !(-128..=127).contains(&sval) {
                        return Err(self.err(format!(
                            "a shift of an untyped constant {sval} is refused: the operand's width \
                             is inferred from where the result is read, and {sval} does not fit \
                             the narrowest width"
                        )));
                    }
                }
            }
            left = if op == "<<" {
                // A left shift of an untyped constant is sign-insensitive (the bit
                // pattern is the same either way), so it keeps its `Untyped` state.
                smt::shl(left, k as u32)
            } else if k == 0 {
                // A shift by zero is the identity: it preserves the exact bit
                // pattern under *both* readings, so even an opaque constant is
                // unambiguous. `!0 >> 0` is `!0` -- `255` at 8 bits, `-1` at signed
                // -- and its sign stays `Opaque` until the surrounding expression
                // fixes a type. Refusing it before this check dropped a valid
                // postcondition (`ret == (!0 >> 0)`).
                left
            } else {
                match sgn {
                    Sign::Signed | Sign::NegLiteral => smt::ashr(left, k as u32),
                    // An untyped *bare literal* (a small non-negative value) shifts
                    // the same either way, so the unsigned reading is exact.
                    Sign::Unsigned | Sign::Literal => smt::lshr(left, k as u32),
                    // `>>` of an *opaque* untyped constant (the complement of a
                    // literal, or a fold of untyped operands) is the false proof's
                    // shape: with no typed operand the reader has no sign to pick,
                    // and the two readings differ (`!0 >> 1` is `-1` arithmetic,
                    // `127` logical). Refuse rather than guess.
                    Sign::Opaque(_) => {
                        return Err(self.err(
                            "a right shift with no typed operand is sign-ambiguous: it reads \
                             differently as an arithmetic and as a logical shift",
                        ));
                    }
                }
            };
            // The shift's operand literals are still checked by Rust
            // (`128 >> 0` is rejected for its `128`), so they carry through.
            self.record_range_union(left, base, base);
        }
        Ok((left, sgn))
    }

    /// The additive level: `+` and `-`, tighter than the bitwise operators.
    fn parse_add(&mut self) -> Result<(Var, Sign), SpecError> {
        let start = self.pos;
        let (mut left, mut sgn) = self.parse_mul()?;
        let mut left_is_name = self.span_has_name(start, self.pos);
        while let Some(op) = self.eat_any(&["+", "-"]) {
            let op_start = self.pos - 1;
            let (r, rs) = self.parse_mul()?;
            let r_is_name = self.span_has_name(op_start + 1, self.pos);
            // A signed constant added to an unsigned name (`x + -1` for a `u8`) is
            // a rustc error, and reading the negation as `255` would prove
            // `x + -1 >= 0` for every `x` -- a false proof, exactly as at the
            // comparison level. Refused before the operands are aligned.
            self.refuse_mixed_signedness(left, sgn, r, rs)?;
            // Capture the pre-align operands: `align_widths` rebuilds a constant
            // at the common width, and the rebuilt term carries no envelope, so the
            // union must be taken from the terms the literals were recorded on.
            let (pl, pr) = (left, r);
            let (l, r) = self.align_widths(left, sgn, r, rs, Sign::combine(sgn, rs))?;
            // A constant sum or difference is folded *exactly*, so a result that
            // overflows the operand width is refused (as rustc refuses the
            // constant expression) instead of wrapping to a wrong value. A result
            // that fits is left to the ordinary operator. A *name* operand is not a
            // written constant, so the fold's refusals do not apply to it.
            if let Some((v, s)) =
                self.fold_const_arith(op, l, sgn, r, rs, left_is_name, r_is_name)?
            {
                self.record_fold_result(v, pl, pr, s);
                left = v;
                sgn = s;
                left_is_name = left_is_name || r_is_name;
                continue;
            }
            left = if op == "+" { smt::add(l, r) } else { smt::sub(l, r) };
            self.record_fold_result(left, pl, pr, Sign::combine(sgn, rs));
            sgn = Sign::combine(sgn, rs);
            left_is_name = left_is_name || r_is_name;
        }
        Ok((left, sgn))
    }

    /// The multiplicative level: `*`, `/` and `%`, the tightest arithmetic.
    ///
    /// Division and remainder take the *signed* engine when either operand is
    /// signed, the same choice the body makes and for the same reason: the
    /// unsigned divider returns a huge positive quotient for `-7 / 2`, a wrong
    /// value rather than a weaker proof. A *constant* zero divisor is refused, in
    /// whatever form it is written -- `0`, `1 - 1`, `2 - 2` -- because Rust rejects
    /// it at compile time, so a contract carrying one is malformed, not merely
    /// imprecise. A *symbolic* divisor is modelled exactly (the engine's divider is
    /// total), which mirrors the body.
    fn parse_mul(&mut self) -> Result<(Var, Sign), SpecError> {
        let start = self.pos;
        let (mut left, mut sgn) = self.parse_cast()?;
        let mut left_is_name = self.span_has_name(start, self.pos);
        while let Some(op) = self.eat_any(&["*", "/", "%"]) {
            let op_start = self.pos - 1;
            let (r, rs) = self.parse_cast()?;
            let r_is_name = self.span_has_name(op_start + 1, self.pos);
            // The divisor must be checked for *zero*, not for "is a bare zero
            // literal". `x % (1 - 1)` folds to `x % 0` at the additive level, and
            // the raw-literal `const_of` missed it, so the reader built `srem(x, 0)`
            // -- an undefined operation the engine nevertheless evaluates -- and
            // produced a definite verdict from it. A *constant* zero is refused
            // however it is spelled; a symbolic divisor is still modelled exactly.
            if op != "*" && self.const_value(r) == Some(0) {
                return Err(self.err("a division or remainder by a constant zero"));
            }
            // A signed constant divisor with an unsigned name (`x % -1` for a
            // `u8`) is a rustc error, and the negation read as `255` would build
            // `urem(x, 255)` -- a value the author never wrote. Same refusal as the
            // additive and comparison levels.
            self.refuse_mixed_signedness(left, sgn, r, rs)?;
            // A `/` or `%` with no typed operand and an *opaque* constant (the
            // complement of a literal, or a fold) is sign-ambiguous: `!4 / 2` is
            // `125` unsigned and `-2` signed, and the reader would take the unsigned
            // engine. Refuse rather than guess. A bare literal is unambiguous, and a
            // typed operand fixes the reading.
            //
            // The test is `Sign::resolve`, not "does either side evaluate signed":
            // `eval()` is `false` for both `Unsigned` and `Opaque`, so an unsigned
            // name beside `!0` (`x / !0` for a `u8`) was mistaken for a pair with
            // no typed operand and refused, though `resolve` reads the unsigned
            // type off `x` and the division is well-modelled. Only a genuinely
            // untyped pair (`!0 / !1`) is refused.
            if op != "*" && Sign::resolve(sgn, rs).is_none() && (sgn.ambiguous() || rs.ambiguous())
            {
                return Err(self.err(
                    "a `/` or `%` with no typed operand is sign-ambiguous: it reads differently \
                     as signed and as unsigned",
                ));
            }
            // Same width rule as the other operators: a literal product, divisor
            // or mask is sized to the operand it meets.
            let (pl, pr) = (left, r);
            let (l, r) = self.align_widths(left, sgn, r, rs, Sign::combine(sgn, rs))?;
            // A constant `/` or `%` can overflow (`i8::MIN / -1`), which rustc
            // rejects; the fold refuses it rather than wrapping. `*` is folded
            // exactly, so a constant product too wide for the operand is refused
            // instead of wrapping to a wrong value. A *name* operand is not a
            // written constant, so the fold's refusals do not apply to it.
            if let Some((v, s)) =
                self.fold_const_arith(op, l, sgn, r, rs, left_is_name, r_is_name)?
            {
                self.record_fold_result(v, pl, pr, s);
                left = v;
                sgn = s;
                left_is_name = left_is_name || r_is_name;
                continue;
            }
            let signed = sgn.eval() || rs.eval();
            left = match op {
                "*" => smt::mul(l, r),
                "/" if signed => smt::sdiv(l, r),
                "/" => smt::udiv(l, r),
                "%" if signed => smt::srem(l, r),
                _ => smt::urem(l, r),
            };
            self.record_fold_result(left, pl, pr, Sign::combine(sgn, rs));
            sgn = Sign::combine(sgn, rs);
            left_is_name = left_is_name || r_is_name;
        }
        Ok((left, sgn))
    }

    /// Consume whichever of `ops` is at the cursor, returning the one matched.
    fn eat_any<'b>(&mut self, ops: &[&'b str]) -> Option<&'b str> {
        if let Some(Tok::Op(o)) = self.peek() {
            for op in ops {
                if o == op {
                    self.pos += 1;
                    return Some(op);
                }
            }
        }
        None
    }

    /// The cast level: a unary-negated primary, then any `as <type>` chain.
    ///
    /// Rust binds unary `-` *tighter* than `as`, so `-x as u8` is `(-x) as u8`,
    /// not `-(x as u8)`. The two readings agree on the *value* here (negation and
    /// truncation commute) but not on the *type*: Rust's is `u8`, and `-(...)` is
    /// signed. That difference is observable — `-x as u8 > 127` is satisfiable
    /// (`x == 1` gives `255`), where the signed reading is `i8 > 127`, which no
    /// input satisfies, so the function is reported *vacuous* instead of verified.
    /// Hence the negation is applied to the primary first, and the cast chain runs
    /// after it.
    fn parse_cast(&mut self) -> Result<(Var, Sign), SpecError> {
        let (v, sgn) = self.parse_neg()?;
        self.cast_chain(v, sgn)
    }
}
