//! Unary operators, method sugar and primaries.

use crate::mir::parse::Ty;
use crate::mir::spec::args::type_bound;
use crate::mir::spec::contract::SpecError;
use crate::mir::spec::parser::Parser;
use crate::mir::spec::sign::Sign;
use crate::mir::spec::token::Tok;
use crate::smt;
use crate::smt::Var;

impl<'a> Parser<'a> {
    /// A unary negation, applied to the primary below it and *before* any cast.
    ///
    /// The result is signed whatever the operand was. Negation is only defined on
    /// a signed type in Rust (`let x: u32 = -1;` does not compile), so a negation
    /// *is* the evidence that the expression is signed. The operand's own flag
    /// cannot be used: `-7` negates the literal `7`, which is unsigned, and
    /// reading the flag through would make `-7 % 3` take the unsigned remainder
    /// (`4294967289 % 3`, i.e. `0`) where Rust says `-1`. Only `% / >>` and the
    /// comparisons consult the flag, so the mistake is a *wrong value* rather than
    /// a refusal -- the one outcome a verifier must not produce silently.
    pub(super) fn parse_neg(&mut self) -> Result<(Var, Sign), SpecError> {
        // `*c` names the value a reference argument addresses, which is the same
        // word the bare `c` names (the referent *is* the value), so the two are
        // one binding. A contract is this crate's own language rather than a
        // compiled program, so `*NAME` is read as `NAME` for any bound name; the
        // value is the one the name already denotes, so no reading is invented.
        if self.eat_op("*") {
            let Some(Tok::Ident(inner)) = self.peek().cloned() else {
                return Err(self.err("`*` must be applied to a name"));
            };
            self.pos += 1;
            self.name_tokens.insert(self.pos - 1);
            let v = *self
                .args
                .get(&inner)
                .ok_or_else(|| self.err(format!("unknown name `{inner}`")))?;
            return Ok((v, Sign::from_bool(self.is_signed_name(&inner))));
        }
        if self.eat_op("-") {
            let (v, sgn) = self.parse_neg()?;
            // Rust rejects `-x` for an unsigned `x` (`E0600: cannot apply unary
            // operator `-` to type `u8``). The reader models the negation as
            // `0 - x` at the operand's width, which is a *value* Rust never
            // produces, so the shape is refused rather than decided -- the same
            // answer as the mixed-signedness pair. A bare literal is untyped (Rust
            // defaults it to a signed `i32`) and a signed operand is legal, so
            // `-5` and `-x` for an `i8` still read.
            if sgn == Sign::Unsigned {
                return Err(self.err("cannot apply unary `-` to an unsigned operand"));
            }
            let w = smt::bits(v);
            // The negation of a *bare* literal keeps the literal's adaptive width
            // (`-1 < (x as i16)` is well-typed), so it is `NegLiteral`; the
            // negation of a suffixed or bound constant (`-1i8`, `-i8::MIN`) keeps
            // that constant's fixed width, so it is `Signed`. Both are signed.
            let out = if sgn == Sign::Literal { Sign::NegLiteral } else { Sign::Signed };
            // A negated *constant* is widened by one bit when its magnitude does
            // not fit signed at its own width, so the true value survives for the
            // later range check. `-129` for an `i8` is a Rust error ("literal out
            // of range"), but at 8 bits the two's-complement `-129` *is* `127`, so
            // the negation alone would hand the check a value that fits and
            // `x >= -129` would silently mean `x >= 127` -- a false proof, the
            // mirror of the bare-literal wrap. One spare bit keeps `-129` as
            // `-129`, which the check then refuses. `-128` (i8::MIN) still fits at
            // 8 bits, so it is left alone.
            let bare = self.bare_literals.contains(&v.0.0);
            if let Some(mag) = self.const_value(v) {
                // `-mag` fits signed at `w` bits iff `mag <= 2^(w-1)`.
                let fits = w >= 64 || mag <= (1u64 << (w - 1));
                if !fits {
                    let nv = smt::sub(smt::word(0, w + 1), smt::word(mag, w + 1));
                    self.record_negation(nv, v, true);
                    return Ok((nv, out));
                }
                // A constant that denotes a *value* rather than a written
                // magnitude -- a named bound (`i8::MIN`), an inner negation, or a
                // fold that wrapped to the type's minimum (`3 << 7` at eight bits)
                // -- negates to `-sval`, and that is the value Rust checks.
                // `i8::MIN` is the bit pattern `128` and the value `-128`;
                // negating the *value* is `+128`, out of range, where negating the
                // literal `128i8` is `-128`, which is not. The magnitude check
                // above reads the bit pattern, which is the same `128` for both, so
                // it passed and the negation overflow went unrecorded: the reader
                // *decided* `y == -(i8::MIN)` and `y == -(3 << 7)` on programs
                // rustc rejects. Only a pristine literal (`-128`, `-(128i8)`,
                // `-(128)`) is exempt, because there the negation *is* what makes
                // the magnitude legal.
                if !bare {
                    let sval: i128 = if w >= 64 {
                        mag as i64 as i128
                    } else if mag & (1u64 << (w - 1)) != 0 {
                        mag as i128 - (1i128 << w)
                    } else {
                        mag as i128
                    };
                    // `-sval` fits a signed `w`-bit type iff it is at most
                    // `2^(w-1) - 1`, i.e. `sval > -2^(w-1)`. The negation is
                    // computed at the *operand's* type, so the overflow is a Rust
                    // error wherever the result is read -- `-(i8::MIN) as i16` does
                    // not compile either -- and the shape is refused here rather
                    // than recorded, which a wider target would re-accept.
                    let fits_neg =
                        if w >= 64 { sval != i64::MIN as i128 } else { sval > -(1i128 << (w - 1)) };
                    if !fits_neg {
                        return Err(self.err(
                            "negating a signed constant at its own type is out of range, so the \
                             shape is refused",
                        ));
                    }
                }
            }
            // A unary `-` is checked as Rust checks the *negated value*: `-(-128)`
            // is `128`, out of range for an `i8`, where `-128` is fine. The one
            // exception is a pristine bare literal (`-128`), whose magnitude is
            // *replaced* by the negation rather than checked, so the operand's own
            // value is not carried through -- but a literal inside a fold is
            // (`-(128 - 63)` is rejected for its `128`).
            let nv = smt::sub(smt::word(0, w), v);
            self.record_negation(nv, v, bare);
            // A negated complement carries the complement's operand envelope
            // forward: the negation is a *value*, so the envelope cannot ride in
            // the sign, and `-!128` for an `i8` is a rustc error for the same `128`
            // that `!128` is. The negation term is a compound `Sub` node, never
            // hash-consed with a bare literal, so recording on it cannot pollute an
            // unrelated constant.
            if let Some((lo, hi)) = sgn.opaque_operand() {
                self.record_range(nv, lo, hi);
            }
            return Ok((nv, out));
        }
        // `!` is a unary prefix on a *value* here, because `bang_is_predicate`
        // ruled out the predicate reading above. On an integer it is bitwise NOT,
        // which is `x ^ all_ones` -- the same term the body builds for `UnOp::Not`
        // in `mir/exec.rs`. Reading it at the predicate level instead made
        // `!x == 5` mean `!(x == 5)` (`x != 5`) where Rust means `(!x) == 5`
        // (`x == 250`): a different predicate, so a wrong verdict, not a refusal.
        if self.eat_op("!") {
            let (v, sgn) = self.parse_neg()?;
            // A *typed* operand keeps its sign and width: `!x` for a `u8` is
            // `x ^ 0xFF`, an 8-bit value.
            if sgn.typed().is_some() {
                let w = smt::bits(v);
                return Ok((smt::bxor(v, smt::all_ones(w)), sgn));
            }
            // The complement of an *untyped* constant (`!0`, `!128`) has no type of
            // its own -- it is `-1`/`255`/`65535` according to the operand it meets,
            // so it is carried as `Opaque` and refused at a sign-sensitive operator
            // rather than guessed. It is built as a *constant word* at the scope's
            // width, not as a `bxor` of `all_ones`: the engine folds a `truncate` of
            // a constant word to a constant, but leaves a `truncate` of a compound
            // term as an opaque node, so `ret == !0` was decided against a free
            // 8-bit variable and *refuted* -- a false refutation.
            if self.const_value(v).is_some() {
                let val = self.const_value(v).expect("checked above");
                let w = smt::bits(v);
                let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
                // The operand's literal envelope is carried so its fit can be
                // checked against the type the complement meets (`!128` is an `i8`
                // range error). A bare literal operand contributes its value; a
                // nested complement (`!!128`) propagates the innermost envelope,
                // because Rust checks those same literals against the type the
                // outermost complement meets. A fold's operand carries the union of
                // its literals (`!(128 - 63)` is `(63, 128)`). It travels in the
                // `Opaque` payload, *not* in the `range` map: the complement's value
                // is a plain constant (`!128` is `word(127, 8)`), so it is
                // hash-consed with an unrelated bare `127`, and recording the
                // operand's envelope on that shared id refused the innocent literal
                // (`x == !128 && y == 127` for a `u8` and an `i8` was skipped).
                let operand = match sgn {
                    Sign::Literal | Sign::NegLiteral => self.range_of(v),
                    // A nested complement's sign carries the envelope it inherited,
                    // but the operand term may *also* have recorded one of its own
                    // (a fold: `!(!1 - 200)` folds `!1` and `200`, and the fold term
                    // carries `200`). Both must survive, so they are unioned -- taking
                    // the inherited envelope alone dropped the fold's `200` and let the
                    // reader decide a contract rustc rejects.
                    Sign::Opaque(env) => Sign::union_env(env, self.range_of(v)),
                    _ => None,
                };
                let cv = smt::word(!val & mask, w);
                return Ok((cv, Sign::Opaque(operand)));
            }
            let w = smt::bits(v);
            let cv = smt::bxor(v, smt::all_ones(w));
            self.record_range_union(cv, v, v);
            return Ok((cv, sgn));
        }
        self.parse_atom()
    }

    fn parse_atom(&mut self) -> Result<(Var, Sign), SpecError> {
        let (v, s) = self.parse_primary()?;
        self.parse_wrapping_postfix(v, s)
    }

    /// A postfix `.wrapping_add(arg)` / `.wrapping_sub(arg)` / `.wrapping_mul(arg)`
    /// / `.wrapping_neg()` on a value -- the method-call spelling of the wrapping
    /// operators the contract language already models.
    ///
    /// The desugaring is exact, and that is the whole reason it can be read: `a + b`
    /// in a contract *is* a bit-vector add, which wraps at the operand width, so
    /// `a.wrapping_add(b)` and `a + b` denote the same term. The one deliberate
    /// difference is the constant-overflow refusal: `200 + 100` is refused because
    /// rustc rejects that constant expression, where `200u8.wrapping_add(100u8)` is
    /// a legal program whose value is `44`, so the sugar must *not* run the fold --
    /// the engine's own wrapping operator is the value Rust computes. The operands'
    /// literals are still range-checked against the type they meet (`x.wrapping_add(300)`
    /// is a rustc error for its `300`), which is what `align_widths` does.
    ///
    /// The receiver's type must be *fixed*. Rust refuses `1.wrapping_add(2)` with
    /// `E0689` (the receiver is an ambiguous `{integer}`), so a receiver that is
    /// only a bare literal is refused rather than silently given the scope's width.
    fn parse_wrapping_postfix(&mut self, v: Var, sgn: Sign) -> Result<(Var, Sign), SpecError> {
        let (mut v, mut sgn) = (v, sgn);
        loop {
            if !matches!(self.peek(), Some(Tok::Op(o)) if o == ".") {
                return Ok((v, sgn));
            }
            let Some(Tok::Ident(name)) = self.toks.get(self.pos + 1).cloned() else {
                return Ok((v, sgn));
            };
            let takes_arg = match name.as_str() {
                "wrapping_add" | "wrapping_sub" | "wrapping_mul" => true,
                "wrapping_neg" => false,
                // Any other method is left in place: the caller reports the
                // trailing token, exactly as before this sugar existed.
                _ => return Ok((v, sgn)),
            };
            if !sgn.fixes_type() {
                return Err(self.err(format!(
                    "`{name}` needs a receiver whose integer type is known; a bare literal is an \
                     ambiguous `{{integer}}` in Rust"
                )));
            }
            self.pos += 2;
            if !self.eat_op("(") {
                return Err(self.err(format!("`{name}` is a call: write `{name}(..)`")));
            }
            let (r, rs) = if takes_arg { self.parse_expr()? } else { (v, sgn) };
            if !self.eat_op(")") {
                return Err(self.err(format!("`{name}` is missing its closing `)`")));
            }
            let out = Sign::combine(sgn, rs);
            let (l, r) = self.align_widths(v, sgn, r, rs, out)?;
            v = match name.as_str() {
                "wrapping_add" => smt::add(l, r),
                "wrapping_sub" => smt::sub(l, r),
                "wrapping_mul" => smt::mul(l, r),
                // `wrapping_neg` is `0 - x` at the operand's width, and it is legal
                // for an *unsigned* receiver too -- `(1u8).wrapping_neg()` is `255`,
                // which the unary `-` (signed-only) deliberately refuses.
                _ => smt::sub(smt::word(0, smt::bits(l)), l),
            };
            self.record_fold_result(v, l, r, out);
            sgn = out;
        }
    }

    fn parse_primary(&mut self) -> Result<(Var, Sign), SpecError> {
        match self.peek().cloned() {
            Some(Tok::Num(n, suffix)) => {
                self.pos += 1;
                // A *suffixed* literal has a fixed Rust type: its width and sign
                // come from the suffix, not from the scope. Building it at the
                // scope's width instead lost the value's high bits -- `128i16`
                // became `0x80` in an 8-bit scope, which a later widening cast
                // sign-extended to `-128` and *verified* a false
                // `ensures: 128i16 as i32 == -128`. So it is built at its own
                // width, and the value is range-checked against the suffix.
                if let Some((w, signed)) = suffix {
                    // The engine's words are 1..=64 bits, and `smt::word` refuses a
                    // wider one by flagging the term ill-formed. A `u128`/`i128`
                    // suffix has to be refused *here*, before the range check: the
                    // check computes `1u128 << (w - 1)` and `1u128 << w`, and a
                    // shift of 128 panics in a debug build (it wraps to a wrong
                    // `max` in release). The reader cannot hold a 128-bit literal,
                    // so the contract is refused rather than decided -- the same
                    // answer `cast_chain` gives a cast to `u128`.
                    if w > 64 {
                        return Err(self.err(format!(
                            "a `{w}`-bit type suffix is wider than the engine's 64-bit words, so \
                             a literal of that type is not modelled"
                        )));
                    }
                    // A signed literal is allowed up to `2^(w-1)` because it may
                    // be negated: `-128i8` needs the literal `128i8` to exist
                    // first, and the negation is what makes the min magnitude
                    // legal. A positive use of that magnitude is a Rust error
                    // this check cannot see from here.
                    let max = if signed {
                        1u128 << (w - 1)
                    } else {
                        (1u128 << w) - 1
                    };
                    if u128::from(n) > max {
                        return Err(self.err(format!(
                            "literal `{n}` is out of range for its `{}` type suffix",
                            if signed { "i" } else { "u" }
                        )));
                    }
                    let sign = if signed { Sign::Signed } else { Sign::Unsigned };
                    let v = smt::word(n, w);
                    // Rust range-checks the *written magnitude* of a suffixed
                    // literal, not the two's-complement value it denotes: `128i8`
                    // alone is out of range, and only `-128i8` is legal, because the
                    // negation is what meets the type. Recording the signed value
                    // instead made the negation add `+128` to the envelope and refuse
                    // the valid `-128i8` (and, worse, made the positive `128i8` --
                    // which rustc rejects -- read as the in-range `-128`). Recording
                    // the magnitude, and marking the literal pristine so a direct `-`
                    // *replaces* it, keeps both right: `-128i8` reads, `128i8` is
                    // refused, and `-(-128i8)` (`128`, out of range) is refused too.
                    let mag = i128::from(n);
                    self.record_range(v, mag, mag);
                    self.bare_literals.insert(v.0 .0);
                    return Ok((v, sign));
                }
                // A literal is built wide enough to *hold* its own value, and at
                // least as wide as the widest name in scope. Both halves matter:
                //
                // * Holding the value keeps the number exact, so the width
                //   decision can be made later, per use, by `align_widths`.
                //   Building it at the scope's width instead would mask `300` to
                //   `44` for a `u8` and set the engine's ill-formed flag -- the
                //   term would then decide `Unknown`, with no hint that the
                //   contract, not the body, was at fault.
                // * The scope's width keeps the common case (`a <= 5` for a `u32`)
                //   from building a needlessly wide constant.
                let need = (u64::BITS - n.leading_zeros()).max(1) as u8;
                let scope = self
                    .args
                    .values()
                    .chain(self.ret.iter())
                    .map(|v| smt::bits(*v))
                    .max()
                    .unwrap_or(64);
                // A bare literal inside a shift *amount* is floored at the
                // amount's inferred width (see `amount_floor`): 32 bits when
                // nothing in the amount fixes a type, or a typed operand's width
                // when one does. Outside an amount there is no floor.
                let w = scope.max(need).max(self.amount_floor).min(64);
                // A *bare* literal is untyped and non-negative: its value is
                // unambiguous, but its signedness is not yet known.
                let v = smt::word(n, w);
                self.record_const(v, false);
                self.bare_literals.insert(v.0 .0);
                Ok((v, Sign::Literal))
            }
            Some(Tok::Char(c)) => {
                self.pos += 1;
                // A `char` is a 32-bit value, and it is *typed*: `'0' == 0u8` is
                // `E0308` in Rust, so `Sign::Unsigned` (which does not adapt) makes
                // `align_widths` refuse a mismatch rather than resizing the literal
                // to meet a narrower operand. The value is the Unicode scalar
                // value, exactly as `char as u32` would give it.
                let v = smt::word(u64::from(c), 32);
                self.record_const(v, false);
                Ok((v, Sign::Unsigned))
            }
            Some(Tok::Ident(name)) => {
                self.pos += 1;
                if name == "ret" || name == "result" {
                    self.name_tokens.insert(self.pos - 1);
                    let v = self.ret.ok_or_else(|| self.err(self.ret_absent))?;
                    // A trailing `.field` here means the field was not bound: the
                    // return has no such component or variant payload. `rewrite_fields`
                    // binds the ones that exist, so reaching this point with a `.`
                    // left over is a name that does not exist on the return type --
                    // report *that*, rather than the parser's "expected a comparison
                    // operator" for the stray dot.
                    if matches!(self.peek(), Some(Tok::Op(o)) if o == ".") {
                        let field = match self.toks.get(self.pos + 1) {
                            Some(Tok::Ident(f)) => f.clone(),
                            Some(Tok::Num(n, _)) => n.to_string(),
                            _ => String::new(),
                        };
                        return Err(self.err(format!(
                            "the return type has no component or variant `{field}` to read"
                        )));
                    }
                    return Ok((v, Sign::from_bool(self.ret_signed)));
                }
                if name == "true" || name == "false" {
                    // A boolean literal is a one-bit word, so a `bool`-returning
                    // function can write `ensures: ret == false`. It used to be
                    // an error here, which left such contracts unreadable; the
                    // width check then refuses a literal compared against a
                    // wider operand, which is the right refusal.
                    return Ok((smt::word(u64::from(name == "true"), 1), Sign::Literal));
                }
                // `old(name)` — the value a name held at *entry*. A reference
                // argument's name denotes the value it addresses, which the body
                // may write, so a bare `c` in an `ensures` is the value at
                // *return*; the entry value is reachable only through `old`.
                // Only a name the caller recorded an entry value for is admitted
                // (a reference-to-scalar argument); anything else is refused, so
                // `old` on a by-value argument -- whose entry value is just its
                // value, and which the body cannot change -- is not silently
                // accepted as a second spelling of the same thing.
                //
                // Gated on the `(` so an argument *named* `old` still resolves:
                // `old == 5` is the argument, `old(c)` is the operator.
                if name == "old" && matches!(self.peek(), Some(Tok::Op(o)) if o == "(") {
                    self.name_tokens.insert(self.pos - 1);
                    self.pos += 1;
                    // `old(*c)` and `old(c)` name the same entry value: the deref
                    // is the explicit spelling of the referent the bare name
                    // already denotes.
                    self.eat_op("*");
                    let Some(Tok::Ident(inner)) = self.peek().cloned() else {
                        return Err(self.err("`old(...)` must name a variable"));
                    };
                    self.pos += 1;
                    self.name_tokens.insert(self.pos - 1);
                    if !self.eat_op(")") {
                        return Err(self.err("`old(...)` takes a single name"));
                    }
                    let Some(v) = self.old_args.get(&inner).copied() else {
                        return Err(self.err(format!(
                            "`old({inner})` is not a reference argument, so its entry value \
                             is not tracked"
                        )));
                    };
                    return Ok((v, Sign::from_bool(self.is_signed_name(&inner))));
                }
                // `i16::MIN` and friends: the named bound of an integer type,
                // which is how a contract names the value it must exclude. The
                // tokenizer splits `::` into two single `:` operators, so both
                // spellings are recognized.
                let assoc = if let Some((ty, a)) = name.split_once("::") {
                    Some((ty.to_string(), a.to_string()))
                } else if matches!(self.peek(), Some(Tok::Op(o)) if o == ":") {
                    let mut it = self.toks[self.pos..].iter();
                    match (it.next(), it.next(), it.next()) {
                        (Some(Tok::Op(c1)), Some(Tok::Op(c2)), Some(Tok::Ident(a)))
                            if c1 == ":" && c2 == ":" =>
                        {
                            let a = a.clone();
                            self.pos += 3;
                            Some((name.clone(), a))
                        }
                        _ => None,
                    }
                } else {
                    None
                };
                if let Some((ty, a)) = assoc {
                    // `Mode::Idle` — an enum variant named in a contract, which is
                    // a constant of the tag's width. Checked before `type_bound`
                    // because a variant name is not an integer bound, and the two
                    // spellings (`i8::MIN`, `Mode::Idle`) are distinguished by
                    // which table has the name.
                    let key = format!("{ty}::{a}");
                    if let Some((k, w)) = self.variant_consts.get(&key).copied() {
                        return Ok((self.unshared_const(k, w), Sign::Literal));
                    }
                    if self.enum_args.contains(&ty) {
                        return Err(self.err(format!(
                            "`{ty}` has no variant `{a}` (or its layout was not readable)"
                        )));
                    }
                    // A module-qualified `const` item: `requires: x <= low::K`. The
                    // dump prints both the definition and the use with the same
                    // path (`const low::K`), so the table is keyed by it and this is
                    // an exact lookup -- the same key the executor folds the body's
                    // `low::K` with. A module-nested item is resolved only when the
                    // contract spells the path, which is what keeps it from
                    // colliding with a top-level constant of the same last segment.
                    if let Some(c) = self.consts.get(&format!("{ty}::{a}")) {
                        let key = format!("{ty}::{a}");
                        let c = c.clone();
                        return self.const_item(&key, &c);
                    }
                    if let Some((k, w)) = type_bound(&ty, &a) {
                        // The bound is built at the width of the type it *names*,
                        // not at the widest name in scope. `i8::MIN` is the bit
                        // pattern `0x80`, which is exactly 8 bits; widening it to
                        // a 64-bit `128` and then narrowing it back would test
                        // `128 <= i8::MAX` and refuse the constant as out of range
                        // for a signed 8-bit operand -- a refusal of a bound that
                        // is by definition in range.
                        //
                        // It is built as a term *of its own* rather than the shared
                        // `word(k, w)`: `i8::MIN` and a bare or suffixed `128` are
                        // the same bit pattern and hash-cons to one term, so an
                        // out-of-range envelope recorded for the literal (`128i8`
                        // records `128`) was read back as the bound's and refused a
                        // valid `y == -128i8 && y == i8::MIN`. The bound's fit is
                        // known by construction, so it must not inherit a literal's
                        // envelope. See `unshared_const`.
                        return Ok((self.unshared_const(k, w), Sign::from_bool(ty.starts_with('i'))));
                    }
                    return Err(self.err(format!("unknown constant `{ty}::{a}`")));
                }
                // An argument wins over a constant of the same name, so a contract
                // that names an argument keeps resolving to it and the constant
                // table only ever adds names the reader would otherwise refuse.
                // Rust lets a parameter shadow a `const` of the same name, and
                // reading the constant there would bind the wrong value -- a false
                // proof, not a refusal.
                if let Some(v) = self.args.get(&name).copied() {
                    self.name_tokens.insert(self.pos - 1);
                    let s = self.is_signed_name(&name);
                    return Ok((v, Sign::from_bool(s)));
                }
                // A named `const` item: `requires: x <= LIMIT`, where the body
                // reads `_0 = const LIMIT`. Resolved from the program's own table,
                // the same one the executor folds the use site from, so the
                // contract and the body name one value and cannot disagree. Built
                // at the *item's* own width and sign -- the dump prints the body
                // const-evaluated and typed (`const 10_u8`) -- and as a term of its
                // own, so an envelope recorded for a literal of the same bit pattern
                // is not read back as this constant's.
                //
                // Checked *after* the associated-constant forms (`i8::MIN`), which
                // are recognized above: a name like `i8::MIN` is not in the table,
                // and a table entry is always a plain identifier.
                if let Some(c) = self.consts.get(&name) {
                    let c = c.clone();
                    return self.const_item(&name, &c);
                }
                Err(self.err(format!("unknown name `{name}` (not an argument)")))
            }
            Some(Tok::Op(o)) if o == "(" => {
                // The lookahead must run with the cursor *on* the `(`, so it is
                // taken before the cursor advances.
                let is_pred = self.paren_is_predicate();
                self.pos += 1;
                // A group whose contents are a *predicate* (`(x == 1)`) is a
                // `bool`-typed operand, not arithmetic: `ret == (x == 1)` is the
                // natural way to write a `bool`-returning function's postcondition,
                // and reading the group with `parse_expr` (which cannot consume a
                // comparator) refused it with "missing `)`". The predicate is turned
                // into a one-bit value (`ite(p, 1, 0)`), the width a `bool` has, so
                // the surrounding `==` compares two `bool`s exactly as Rust does.
                // Which meaning a `(` has is decided by the same lookahead the
                // comparison level uses, so a parenthesized *arithmetic* expression
                // (`(x + 1)`) still parses as arithmetic.
                if is_pred {
                    let group_start = self.pos - 1;
                    let p = self.parse_or()?;
                    if !self.eat_op(")") {
                        return Err(self.err("missing `)`"));
                    }
                    // Record the group so an enclosing conjunct's payload-guard scan
                    // does not re-guard its inner payload names (see
                    // `guarded_groups`).
                    self.guarded_groups.push((group_start, self.pos));
                    return Ok((smt::ite(p, smt::word(1, 1), smt::word(0, 1)), Sign::Unsigned));
                }
                let (v, s) = self.parse_expr()?;
                if !self.eat_op(")") {
                    return Err(self.err("missing `)`"));
                }
                Ok((v, s))
            }
            Some(Tok::BadNum) => {
                Err(self.err("a numeric literal that is not an exact integer (bad digit for its radix, or past u64)"))
            }
            Some(Tok::BadChar) => {
                Err(self.err("a character literal that is not an exact Unicode scalar value (an unknown escape, a multi-character literal, or a missing quote)"))
            }
            Some(t) => Err(self.err(format!("unexpected token {t:?}"))),
            None => Err(self.err("unexpected end of contract")),
        }
    }

    /// Apply any `as <type>` casts that immediately follow an atom, returning the
    /// value and its signedness.
    ///
    /// The result of `x as T` has `T`'s width and `T`'s sign, and it *extends*
    /// rather than reinterprets: `-1i8 as i16` is `-1`, not `255`. A widening cast
    /// of a signed source sign-extends; an unsigned one zero-fills, which is
    /// `truncate`; a narrowing cast keeps the low bits, which `sign_extend` and
    /// `truncate` both do when the target is no wider.
    ///
    /// An unknown source sign is a refusal, not a guess, for the same reason the
    /// body refuses one: zero-filling a signed value would prove `-1i8 as i16 ==
    /// 255`, a reachable false proof, and sign-extending an unsigned one would
    /// turn `255u8 as u16` into `65535`. Guessing the sign is exactly the failure
    /// this crate exists to avoid.
    ///
    /// A cast *chain* (`x as u16 as u32`) applies left to right, and each step's
    /// source sign is the previous step's *target* sign -- which the cast just
    /// set, so it is always known. That is what makes the chain well-defined even
    /// when the first source's sign was not.
    pub(super) fn cast_chain(&mut self, v: Var, sgn: Sign) -> Result<(Var, Sign), SpecError> {
        let (mut v, mut sgn) = (v, sgn);
        while matches!(self.peek(), Some(Tok::Ident(n)) if n == "as") {
            let Some(Tok::Ident(ty_name)) = self.toks.get(self.pos + 1).cloned() else {
                // `as` with no type after it is not a cast; leave it for the
                // caller to report as a trailing token rather than consuming it.
                break;
            };
            let ty = Ty::parse(&ty_name);
            let Some(w) = ty.width() else {
                break;
            };
            // The engine's words are 1..=64 bits, so a cast to `u128`/`i128` has
            // no width to truncate or extend to. Refusing it here is what stops
            // the cast from reaching `truncate`, whose width assertion would take
            // the whole run down with a panic instead of reporting this function
            // as undecided. A `break` would be wrong: it would leave `as` as a
            // trailing token and blame the syntax, when the cast is well-formed
            // Rust and it is the *engine* that cannot hold the result.
            if w > 64 {
                return Err(self.err(format!(
                    "`{ty_name}` is wider than the engine's 64-bit words, so a cast to it is not \
                     modelled"
                )));
            }
            self.pos += 2;
            // A *widening* cast of an untyped operand would have to guess whether
            // to sign-extend or zero-fill, and the two disagree (`!0 as i16` is
            // `-1` or `255`), so an opaque untyped operand is refused. A narrowing
            // cast keeps the low bits either way, so it is exact. A bare literal is
            // non-negative and zero-extends exactly.
            let src_signed = if sgn.ambiguous() {
                if w > smt::bits(v) {
                    return Err(self.err(
                        "a widening cast of a sign-ambiguous constant is not modelled: it would \
                         have to guess whether to sign-extend or zero-fill",
                    ));
                }
                false
            } else {
                sgn.eval()
            };
            v = if src_signed { smt::sign_extend(v, w) } else { smt::truncate(v, w) };
            sgn = Sign::from_bool(ty.is_signed());
        }
        Ok((v, sgn))
    }
}
