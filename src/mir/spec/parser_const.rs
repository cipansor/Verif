//! Constant operands: range tracking, exact folds, and resizing to a partner.

use crate::mir::parse::{Const, Ty};
use crate::mir::spec::contract::SpecError;
use crate::mir::spec::parser::Parser;
use crate::mir::spec::sign::Sign;
use crate::smt;
use crate::smt::Var;

impl<'a> Parser<'a> {
    /// The value of a term that has no free variable, if it is constant.
    ///
    /// `Op::Const` is the common case, but a literal is not always a single node:
    /// `-10` is `0 - 10`, and `1 + 1` is an `Add`. Evaluating the term catches
    /// those too, so a negative or folded literal is resized like any other
    /// rather than treated as an opaque non-constant.
    pub(super) fn const_value(&self, v: Var) -> Option<u64> {
        smt::evaluate(v, |_| None)
    }

    /// Record the `(min, max)` of the *literals and folded intermediates* a
    /// constant term was built from. Rust range-checks every literal and every
    /// constant `+ - *` intermediate against the type the expression is read at,
    /// so `2 & 128` is an `i8` error although the fold's value is `0`; the engine
    /// folds the term, so this remembers what the value was built from. Terms are
    /// hash-consed, so the id is a faithful key, and the envelope is only ever
    /// widened (never narrowed), so a shared subterm keeps the union of its uses.
    pub(super) fn record_range(&mut self, v: Var, lo: i128, hi: i128) {
        let e = self.range.entry(v.0.0).or_insert((lo, hi));
        e.0 = e.0.min(lo);
        e.1 = e.1.max(hi);
    }

    /// The envelope [`record_range`](Self::record_range) recorded for `v`, if any.
    pub(super) fn range_of(&self, v: Var) -> Option<(i128, i128)> {
        self.range.get(&v.0.0).copied()
    }

    /// A constant of width `w` that is *not* hash-consed with a plain `word(k, w)`.
    ///
    /// A named bound (`i8::MIN`, `i8::MAX`) and an enum variant are the same bit
    /// pattern as a bare or suffixed literal of that value, so `smt::word` returns
    /// the *one* shared term: `i8::MIN` and `128i8` are both `word(128, 8)`. The
    /// `range` map is keyed by term, so an envelope recorded for the literal --
    /// `128i8` records the written magnitude `128`, which is out of range for an
    /// `i8` -- was read back as the *bound's* envelope and refused a valid
    /// `y == -128i8 && y == i8::MIN`. A bound's fit is known by construction (it is
    /// the type's own extreme), so it must not inherit a literal's envelope.
    ///
    /// The term is built as `truncate(word(k, 64), w)`, which the engine folds to
    /// the same value but which hash-conses separately from `word(k, w)`: no
    /// literal path ever builds a 64-bit word for a value that fits `w`, so this
    /// node is the bound's alone. It carries no `range` entry, so `check_range`
    /// passes it, exactly as the plain bound did before the envelope map existed.
    pub(super) fn unshared_const(&self, k: u64, w: u8) -> Var {
        smt::truncate(smt::word(k, 64), w)
    }

    /// The value a named `const` item denotes, at the item's own width and sign.
    ///
    /// The dump prints the item's body const-evaluated and typed (`const LIMIT:
    /// u8 = const 10_u8;`), so the width and the sign come from the type suffix
    /// rather than from the operand the constant meets -- a constant has a type of
    /// its own, unlike a bare literal. The term is built through
    /// [`Self::unshared_const`] so it does not hash-cons with a literal of the same
    /// bit pattern, whose recorded envelope would otherwise be read back as the
    /// constant's and could refuse a valid contract.
    ///
    /// A name that is not a literal is refused rather than guessed at: an
    /// expression-bodied item has its value in its own body, not in a declaration
    /// the reader can fold, so nothing here can decide it.
    pub(super) fn const_item(&self, name: &str, c: &Const) -> Result<(Var, Sign), SpecError> {
        match c {
            Const::UInt(n, ty) => match ty.as_ref().and_then(|t| t.width()) {
                Some(1) => Ok((smt::word(*n as u64 & 1, 1), Sign::Literal)),
                Some(w) if w <= 64 => {
                    let signed = ty.as_ref().map(Ty::is_signed).unwrap_or(false);
                    // A signed item's printed value is two's complement at its width
                    // (`const NEG: i8 = -1` prints `0xff`), and the sign travels with
                    // the term so a later comparison reads it as `-1`; an unsigned
                    // item's is its plain value.
                    Ok((self.unshared_const(*n as u64, w), Sign::from_bool(signed)))
                }
                _ => Err(self.err(format!(
                    "the constant `{name}` has no bit-vector width, so it is not modelled"
                ))),
            },
            Const::Bool(b) => Ok((smt::word(u64::from(*b), 1), Sign::Literal)),
            Const::Unit | Const::Str(_) | Const::Bytes(_) | Const::Other(_) => {
                Err(self.err(format!(
                    "the constant `{name}` is not a literal, so its value is not known to the \
                 contract reader"
                )))
            }
        }
    }

    /// Whether the token span `[lo, hi)` the parser just consumed contains an
    /// identifier that resolved to a *name* rather than a written constant.
    ///
    /// See [`name_tokens`](Self::name_tokens) for why this is lexical. A span with
    /// no name token is a written constant expression -- a literal, a `const` item,
    /// an associated bound (`i8::MIN`), or a fold of those -- and Rust
    /// const-evaluates it, so the fold's overflow refusals apply. A span that
    /// contains a name is a variable's arithmetic, which Rust never const-evaluates.
    pub(super) fn span_has_name(&self, lo: usize, hi: usize) -> bool {
        self.name_tokens.range(lo..hi).next().is_some()
    }

    /// Record `v`'s envelope as the union of its operands' envelopes, so a
    /// bitwise, shift or `/`/`%` result carries the literals underneath it to the
    /// later range check even though the operation itself adds no literal.
    pub(super) fn record_range_union(&mut self, v: Var, a: Var, b: Var) {
        let (mut lo, mut hi) = (i128::MAX, i128::MIN);
        let mut any = false;
        for x in [a, b] {
            if let Some((l, h)) = self.range_of(x) {
                lo = lo.min(l);
                hi = hi.max(h);
                any = true;
            }
        }
        if any {
            self.record_range(v, lo, hi);
        }
    }

    /// Record a constant term's own value as its envelope, as the value Rust
    /// range-checks it at: an unsigned constant is its magnitude, a signed one is
    /// its two's-complement value (`128i8` and `i8::MIN` are both `-128`, which is
    /// legal, where the bare `128` is `+128`, which is not).
    pub(super) fn record_const(&mut self, v: Var, signed: bool) {
        if let Some(val) = self.const_value(v) {
            let w = smt::bits(v);
            let sv: i128 = if signed {
                if w >= 64 {
                    val as i64 as i128
                } else if val & (1u64 << (w - 1)) != 0 {
                    val as i128 - (1i128 << w)
                } else {
                    val as i128
                }
            } else {
                val as i128
            };
            self.record_range(v, sv, sv);
        }
    }

    /// Record a folded `+ - *` result: the union of its operands' envelopes (the
    /// literals underneath) and the result's own value (the intermediate Rust
    /// checks). `2 & 128` keeps the `128`; `100 + 100` adds the `200`.
    ///
    /// An *opaque* result (a fold that touched a complement) records only its
    /// operands. Its own value is a *guess*: the reader evaluates it unsigned
    /// because the fold's type is not known here, so `!1 + 1` records `255` where
    /// the `i8` the fold finally meets makes it `-1`. Range-checking that guess
    /// refused a valid `y == !(!1 + 1)` for an `i8` -- the `255` is out of range
    /// for the signed type, though no `255` is written. The genuine operand
    /// envelopes still carry, so a literal anywhere under the fold is still
    /// checked, and an overflowing intermediate is refused in `fold_const_arith`
    /// before it can reach here.
    pub(super) fn record_fold_result(&mut self, v: Var, a: Var, b: Var, sgn: Sign) {
        self.record_range_union(v, a, b);
        if !sgn.is_opaque() && self.const_value(v).is_some() {
            self.record_const(v, sgn.eval());
        }
    }

    /// Record the envelope of a unary negation. Rust checks the *negated value*,
    /// so the operand's literals carry over (negated) -- `-(128 - 63)` is rejected
    /// for the inner `128` even though the negated value `-65` fits. The one
    /// exception is a pristine bare literal: `-128` is legal for an `i8` even
    /// though `128` alone is not, because there the negated value *replaces* the
    /// magnitude rather than sitting inside a fold, so its magnitude is not
    /// checked. `bare` says the operand is such a literal.
    pub(super) fn record_negation(&mut self, nv: Var, operand: Var, bare: bool) {
        if let Some((lo, hi)) = self.range_of(operand) {
            if !bare {
                self.record_range(nv, lo, hi);
            }
            self.record_range(nv, -hi, -lo);
        }
    }

    /// Refuse a constant whose *literals or folded intermediates* do not fit the
    /// type they meet. Rust range-checks every literal and every constant `+ - *`
    /// intermediate against the type the expression is read at -- `2 & 128` is an
    /// `i8` error although the fold's value is `0`, and `128 - 63` is rejected
    /// although its value `65` fits -- so a contract the reader would otherwise
    /// *decide* on a program rustc rejects is refused instead. The envelope is
    /// recorded by [`record_const`](Self::record_const) and friends; a term with
    /// no entry (a name, a cast) has nothing to check.
    fn check_range(&self, v: Var, wide: u8, signed: bool) -> Result<(), SpecError> {
        let Some((lo, hi)) = self.range_of(v) else {
            return Ok(());
        };
        let fits = |x: i128| {
            if signed {
                x >= -(1i128 << (wide - 1)) && x < (1i128 << (wide - 1))
            } else {
                x >= 0 && (x as u128) < (1u128 << wide)
            }
        };
        if !fits(lo) || !fits(hi) {
            let shown = if !fits(lo) { lo } else { hi };
            return Err(self.err(format!(
                "a constant value `{shown}` does not fit the operand's {wide}-bit {} type, so \
                 the shape is refused",
                if signed { "signed" } else { "unsigned" }
            )));
        }
        Ok(())
    }

    /// Refuse a *signed* operand meeting an *unsigned* one, in either order.
    ///
    /// Rust never lets the two sides of a comparison or an arithmetic operator
    /// differ in signedness. A literal takes its type from the operand it meets,
    /// so `x == -1` and `x + -1` for a `u8` are compile errors ("cannot apply
    /// unary operator `-` to type `u8`"). The reader carries a negation as a bit
    /// pattern at the operand's width, which reads `-1` as `255`: a wrong *value*,
    /// and a wrong value in a precondition is a false proof (`requires: x + -1 >= 0`
    /// is trivially true, so any postcondition is proved). So the shape is refused
    /// wherever two operands of one operator can meet, which is the comparison
    /// *and* the arithmetic levels.
    ///
    /// Two *names* of different signedness are the same mistake. `a > b` for an
    /// `i8` and a `u8` is `E0308: mismatched types`, and the reader has to read it
    /// as *some* sign. It picks signed, which is a real reading and not a false
    /// proof, but it is a reading of a program rustc rejects -- so the shape is
    /// refused rather than decided, the same answer as the constant case. It also
    /// closes a semantic hole between this parser and the body: the body reads each
    /// operand at *its own* signedness, so the contract and the body could disagree
    /// about which of `a > b` or `ule(b, a)` is meant.
    ///
    /// The check is narrow. An *untyped* operand (a bare literal, or the complement
    /// of one) is not this shape -- it adopts the typed operand's sign instead, and
    /// is resolved by `Sign::combine`. Two constants are aligned and range-checked
    /// by `align_widths`/`fold_const_arith`. Only a signed *typed* operand against
    /// an unsigned *typed* operand, or a signed constant against an unsigned name,
    /// triggers it -- exactly the pairs rustc rejects.
    pub(super) fn refuse_mixed_signedness(
        &self,
        l: Var,
        ls: Sign,
        r: Var,
        rs: Sign,
    ) -> Result<(), SpecError> {
        // An untyped operand adopts the other side's sign, so it never clashes.
        let (Some(lb), Some(rb)) = (ls.typed(), rs.typed()) else {
            return Ok(());
        };
        if lb == rb {
            return Ok(());
        }
        let lconst = self.const_value(l).is_some();
        let rconst = self.const_value(r).is_some();
        // Both sides are typed names: `a > b` for an `i8` and a `u8`.
        if !lconst && !rconst {
            return Err(self.err("operands of different signedness cannot be combined"));
        }
        // At least one side is a constant, and the signs differ. rustc rejects the
        // pairing whether the other side is a name (`-1 > x` for a `u8`) or another
        // constant (`-1 > 0u8`, `-1i8 == 0u8`): a signed constant cannot adopt the
        // unsigned operand's type. The both-constants case used to fall through --
        // the earlier check required exactly *one* constant -- and was read as a
        // *signed* comparison, silently deciding an invalid program (`-1 <= 0u8`
        // "verified" as `-1 <= 0`).
        Err(self.err("a signed constant cannot be combined with an unsigned operand"))
    }

    /// The value a constant *denotes*, at its own width.
    ///
    /// A bare literal is non-negative, so its bit pattern is its value. A signed
    /// constant (`i8::MIN`) or a negation (`-1`) is two's-complement, so the top
    /// bit is a sign bit and the value is negative when it is set. `128` and
    /// `i8::MIN` share the bit pattern `0x80` and mean different things, which is
    /// why the flag is passed rather than inferred.
    pub(super) fn signed_value(&self, v: Var, sgn: bool) -> i128 {
        let w = smt::bits(v);
        let val = self.const_value(v).unwrap_or(0);
        if !sgn {
            return val as i128;
        }
        if w >= 64 {
            val as i64 as i128
        } else if val & (1u64 << (w - 1)) != 0 {
            val as i128 - (1i128 << w)
        } else {
            val as i128
        }
    }

    /// Fold a constant `+`, `-` or `*` *exactly*, widening past the operand width
    /// when the true result does not fit it.
    ///
    /// Rust const-eval rejects a constant expression that overflows its type --
    /// `200u8 + 100u8` is an error, `0u8 - 1u8` too -- and the range check in
    /// [`Self::resize_const`] is what turns that into a refusal. But the check
    /// only sees the value the fold produced, and letting the width-`w` engine
    /// wrap first produced the *wrong* value: `200 + 100` became `44`, so
    /// `x <= 200 + 100` for a `u8` read as `x <= 44` -- a *stronger* precondition
    /// than the author wrote, and `ensures: ret <= 44` was proved for a body that
    /// fails at `x == 100`. That is a false proof, not a refusal.
    ///
    /// Widening keeps the value exact so the later check refuses the shape when
    /// the operand it meets is too narrow, and still reads a result that fits a
    /// wider operand (`x as u16 <= 200 + 100` is `300`, which rustc accepts). An
    /// unsigned expression that goes negative is refused outright: the reader's
    /// own model says such an expression is unsigned, and `0u8 - 1u8` is a
    /// rustc error, so handing the comparison a negative value would only make it
    /// read the wrong predicate.
    ///
    /// Returns `None` when the exact result already fits, in which case the
    /// ordinary wrapping operator produces the same term and nothing changes.
    ///
    /// The two operands are `(value, sign, is-name)` triples plus the operator:
    /// eight scalars in all, each read independently, which is why the grouping
    /// clippy would prefer is not clearer here -- the same shape the other
    /// eight-argument helpers in this crate carry an `allow` for.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn fold_const_arith(
        &self,
        op: &str,
        a: Var,
        sa: Sign,
        b: Var,
        sb: Sign,
        a_is_name: bool,
        b_is_name: bool,
    ) -> Result<Option<(Var, Sign)>, SpecError> {
        // Only a fold of two constants can be decided here; a symbolic operand
        // leaves the operation to the engine.
        let (Some(_), Some(_)) = (self.const_value(a), self.const_value(b)) else {
            return Ok(None);
        };
        // A *name* that happens to hold a constant (a loop counter bound to its
        // entry value in an invariant) is not a written constant expression, and
        // Rust never range-checks a variable's arithmetic as one: `i - 1` on a
        // `u32` `i` is a wrapping subtraction, not `0u32 - 1u32`. Leave it to the
        // engine rather than refusing it as a written underflow. The flags are
        // lexical (see `name_tokens`), because a name and a written literal can be
        // the *same* hash-consed term.
        if a_is_name || b_is_name {
            return Ok(None);
        }
        let w = smt::bits(a);
        let signed = sa.eval() || sb.eval();
        let (va, vb) = (self.signed_value(a, sa.eval()), self.signed_value(b, sb.eval()));
        // The signed minimum, which is the one value a division can overflow on.
        let min = -(1i128 << (w - 1));
        if matches!(op, "/" | "%") {
            // `i8::MIN / -1` and `i8::MIN % -1` are a rustc *panic*/const-eval
            // error; the engine's divider would wrap them to `MIN` and `0`, a
            // wrong value rather than a refusal.
            if signed && vb == -1 && va == min {
                return Err(self
                    .err(format!("a constant `{op}` overflows the {w}-bit signed operand width")));
            }
            return Ok(None);
        }
        if !matches!(op, "+" | "-" | "*") {
            return Ok(None);
        }
        let r: i128 = match op {
            "+" => va + vb,
            "-" => va - vb,
            _ => va * vb,
        };
        // An *opaque* operand (a complement, or a fold that touched one) has no
        // signedness of its own: Rust infers it from the type the fold meets, which
        // is not known here. The reader guesses from the other operand, and when
        // *no* operand fixes a sign the guess can disagree with the reading the fold
        // finally gets. Two shapes follow, both of which the reader would otherwise
        // *decide* on a program rustc rejects.
        let untyped_opaque =
            (sa.is_opaque() || sb.is_opaque()) && !sa.fixes_type() && !sb.fixes_type();
        if untyped_opaque && (sa == Sign::NegLiteral || sb == Sign::NegLiteral) {
            // A negated bare literal (`-0`) beside an opaque operand is `E0277`
            // (`cannot apply unary - to type u16`) when the fold meets an unsigned
            // type and legal when it meets a signed one: `!100 * -0` is rejected for
            // a `u16` but accepted for an `i16`. The reader cannot tell which, so
            // the shape is refused rather than decided on the wrong reading.
            return Err(self.err(format!(
                "a constant `{op}` of an untyped operand and a negated literal is \
                 sign-ambiguous: the negation is legal only at a signed type"
            )));
        }
        let fits = if signed {
            let hi = (1i128 << (w - 1)) - 1;
            r >= min && r <= hi
        } else {
            r >= 0 && (r as u128) < (1u128 << w)
        };
        // A fold that *fits* under the reader's guess can still overflow under the
        // other reading: `!127 - 63` is `128 - 63 = 65` unsigned but `i8::MIN - 63`
        // -- a rustc overflow -- signed. The reader decided it (`65`) for a program
        // rustc rejects. The two readings disagree on the overflow, so the shape is
        // refused. (When the guess does *not* fit, the width-dependent refusal below
        // is the answer, and its message is kept.)
        if untyped_opaque && fits {
            let alt = !signed;
            let (av, bv) = (self.signed_value(a, alt), self.signed_value(b, alt));
            let ar: i128 = match op {
                "+" => av + bv,
                "-" => av - bv,
                _ => av * bv,
            };
            let alt_fits = if alt {
                ar >= min && ar < (1i128 << (w - 1))
            } else {
                ar >= 0 && (ar as u128) < (1u128 << w)
            };
            if !alt_fits {
                return Err(self.err(format!(
                    "a constant `{op}` of an untyped operand is sign-ambiguous: it overflows the \
                     {w}-bit operand width under one reading and not the other"
                )));
            }
        }
        if fits {
            return Ok(None);
        }
        if !signed && r < 0 {
            return Err(self.err(format!(
                "a constant expression underflows the {w}-bit unsigned operand width"
            )));
        }
        // The narrowest width that holds the exact result, *at the expression's
        // own signedness*. The signed case matters: `i8::MAX + 1` is `128`, which
        // fits an unsigned `u8` but not a signed one, and an unsigned test here
        // would leave it at eight bits where it reads as `-128` -- a new false
        // proof in place of the one being fixed.
        let mut width = 1u8;
        let mut holds = false;
        while width <= 64 {
            holds = if signed {
                r >= -(1i128 << (width - 1)) && r < (1i128 << (width - 1))
            } else {
                (r as u128) < (1u128 << width)
            };
            if holds {
                break;
            }
            width += 1;
        }
        if !holds {
            // Wider than any engine word: nothing to compare against.
            return Err(self.err("a constant expression is wider than the engine's 64-bit words"));
        }
        // The widened result keeps a *typed* operand's sign. With two untyped
        // operands the result is one of two very different things, and conflating
        // them was a false proof:
        //
        // * A fold of *bare literals* (`200 + 100`) is a width-independent
        //   **value**: `300` is `300` at any width that holds it, so it may widen
        //   exactly like a literal. It is `Literal`.
        // * A fold that touches a *complement* (`!0 + 2`) is a width-dependent bit
        //   pattern: `!0` is `-1`/`255`/`65535` according to the width, so
        //   `!0 + 2` is `1` against an `i16` but the reader holds it at the
        //   scope's width. Emitting it at the engine's full width let a later
        //   resize *truncate* it to the operand -- `ensures: (x as i16 + 2) == !0
        //   + 2` was *verified* for `257 == 1`. It is `Opaque`, and `resize_const`
        //   refuses its widening.
        let out = if signed {
            Sign::Signed
        } else if sa == Sign::Unsigned || sb == Sign::Unsigned {
            Sign::Unsigned
        } else if sa.is_opaque() || sb.is_opaque() {
            // An untyped fold whose exact result does not fit the operand width:
            // `!0 + 1` is `256` at the scope's width, `!0 + 2` is `257`. Its value
            // depends on the width Rust infers for it, and the reader learns that
            // width only at the operator that consumes the fold. Carrying the
            // scope-width value and letting `resize_const` truncate it later was a
            // false proof: `(!0 + 1) < 1u8` *verified* (`0 < 1`) and
            // `(!0 + 2) == 1u8` did too (`257` truncated to `1`), though rustc
            // rejects both as an arithmetic overflow.
            //
            // A *signed* partner is no safer, so the refusal cannot be narrowed to
            // the unsigned case: `(!0 + 200) == x` for an `i8` `x` *verified* with
            // `x == -57` (the scope-width `!0` is `255`, `255 + 200` is `455`,
            // truncated to an `i8`'s `-57`), and rustc rejects the fold as `literal
            // out of range for i8`. The value is simply not known until the width
            // is, so it is refused.
            //
            // Only the overflowing branch is reached here, so a fold that fits (a
            // value that is the same at any width holding it, like `200 + 100`) is
            // unaffected -- the control the corpus asserts still reads.
            return Err(self.err(format!(
                "a constant `{op}` of an untyped operand is width-dependent and overflows the \
                 {w}-bit operand width, so its value is not known where it is read"
            )));
        } else {
            Sign::Literal
        };
        // Emit at the narrowest width that holds the exact result, at the
        // expression's own signedness. A fold with a *typed* operand keeps that
        // operand's type, so this is where its exact value lands. (An untyped
        // `Opaque` fold was refused above, so it never reaches here.)
        let mask = if width >= 64 { u64::MAX } else { (1u64 << width) - 1 };
        Ok(Some((smt::word(r as u64 & mask, width), out)))
    }

    /// Resize a constant operand to `wide` bits, refusing one that does not fit.
    ///
    /// Widening is exact: zero-extend unsigned, sign-extend signed. Narrowing is
    /// where a contract can be wrong rather than merely imprecise -- `a <= 300`
    /// for a `u8` would become `a <= 44` if the value were truncated -- so a
    /// value that does not fit is an error and the function is skipped, not a
    /// weaker proof.
    ///
    /// The check runs at *equal* width too, which is what `own_signed` is for. A
    /// bare literal is non-negative, but a signed bound (`i8::MIN`) or a negation
    /// (`-1`) is its two's-complement value; `128` and `i8::MIN` share the bit
    /// pattern `0x80` and mean different things. Without the distinction, `128`
    /// meeting an `i8` was accepted as the bit pattern for `-128`, so `x <= 128`
    /// was read as `x <= -128` -- a wrong value, and a false proof (`ensures: x !=
    /// 127` "held"). The constant's `Sign` tells the two apart: a non-negative
    /// literal is checked as `+val`, a signed one as its two's-complement value, and
    /// an *opaque* one (`!0`) takes the operand's sign, which is the type Rust infers
    /// for it.
    fn resize_const(&self, v: Var, wide: u8, signed: bool, own: Sign) -> Result<Var, SpecError> {
        let w = smt::bits(v);
        let val = self.const_value(v).expect("resize_const is only called on a constant");
        // Every literal and every constant `+ - *` intermediate in the term is
        // range-checked against the type it meets here, not only the value that
        // reaches the comparison: `2 & 128` is an `i8` error although its value is
        // `0`. This is what makes a contract the reader would otherwise decide on a
        // rustc-rejected program a refusal instead.
        self.check_range(v, wide, signed)?;
        // An *opaque* constant (`!0`, or a fold that touched a complement) is held
        // at the *scope's* width, and its value depends on the operand width Rust
        // would infer -- `!0` is `-1`/`255`/`65535` by context. A *narrowing* to the
        // operand is exact (the complement at width W is the low W bits of the
        // scope-width complement), so it truncates without a value check. A
        // *widening* cannot be modelled: no fixed extension of the scope-width
        // pattern recovers the operand-width value, and guessing was the false
        // proof (`!0 + 2` read as `257` and truncated into an `i16`).
        //
        // The value check the plain-literal path performs is *not* the one that
        // applies here. A complement's value is always the operand's low `W` bits,
        // so it fits any `W` by construction; what Rust range-checks is the
        // complement's *operand*, against the type the complement meets. `!128`
        // for an `i8` is a `literal out of range for i8` error even though the
        // reader holds `127`, and truncating that to the operand silently turned a
        // rejected program into `y <= 127` -- `i8::MAX` -- which *verified*. So the
        // tracked operand is checked against the operand type here.
        if own.is_opaque() {
            if wide > w {
                return Err(self.err(
                    "a widening of an untyped constant is not modelled: its value depends on the \
                     operand's width, which is not known where it is read",
                ));
            }
            if let Some((lo, hi)) = own.opaque_operand() {
                // The type the complement meets is the operand's: signed up to
                // `2^(W-1) - 1`, unsigned up to `2^W - 1`. A tracked operand
                // literal that exceeds it is a shape rustc rejects, so the contract
                // is refused. The envelope is the operand literals' union, so a
                // literal anywhere under the complement is checked (`!(128 - 63)`
                // is refused for its `128`), and its *low* end is checked too: a
                // negated operand can leave the envelope negative (`!(-7)`).
                let (min, max) = if signed {
                    (-(1i128 << (wide - 1)), (1i128 << (wide - 1)) - 1)
                } else {
                    (0, (1i128 << wide) - 1)
                };
                if lo < min || hi > max {
                    let shown = if lo < min { lo } else { hi };
                    return Err(self.err(format!(
                        "the complement of `{shown}` does not fit the operand's {wide}-bit \
                         {} type, so the shape is refused",
                        if signed { "signed" } else { "unsigned" }
                    )));
                }
            }
            return Ok(if wide < w { smt::truncate(v, wide) } else { v });
        }
        // A *typed* constant -- a bare literal (non-negative) or a signed
        // bound/negation (two's-complement) -- has its own signedness, and that is
        // what decides whether it fills or sign-extends.
        let effective_signed = own.eval();
        // The value the constant denotes, at its own width. A literal written
        // without a type is non-negative; a signed bound or a negation is its
        // two's-complement value.
        let sval: i128 = if effective_signed {
            if w >= 64 {
                val as i64 as i128
            } else if val & (1u64 << (w - 1)) != 0 {
                val as i128 - (1i128 << w)
            } else {
                val as i128
            }
        } else {
            val as i128
        };
        let fits = if signed {
            let lo = -(1i128 << (wide - 1));
            let hi = (1i128 << (wide - 1)) - 1;
            sval >= lo && sval <= hi
        } else {
            sval >= 0 && (sval as u128) < (1u128 << wide)
        };
        if !fits {
            // Report the value as written: a signed constant (`-129`, `i8::MIN`)
            // reads as its negative value, not the two's-complement bit pattern,
            // so the message names the number the contract author wrote.
            let shown: i128 = if effective_signed { sval } else { val as i128 };
            return Err(
                self.err(format!("literal {shown} does not fit the operand's {wide}-bit width"))
            );
        }
        // Truncate rather than rebuild from `val`. A negative literal is the bit
        // pattern `2^w - 10` at its *source* width, so `word(val, wide)` would be
        // handed a value that does not fit `wide` and would set the engine's
        // ill-formed flag -- turning a valid contract into `Unknown`. Truncation
        // takes the low `wide` bits, which is the same bit pattern the value
        // denotes, and the `fits` check above is what keeps it from being silent.
        //
        // How a *widened* constant fills the new high bits follows the value it
        // *denotes*, which is `effective_signed`. A bare literal is non-negative, so
        // it zero-extends: Rust's `(255u8 as i16) == 255` is *true*, and filling
        // from the operand's sign instead sign-extended the `255` to `65535` and
        // *refuted* a postcondition Rust accepts -- a false refutation, the mirror
        // of a false proof. A typed signed constant (`-1`, a `MIN` bound)
        // sign-extends. An opaque constant never reaches here: it returned above.
        if wide >= w {
            Ok(if effective_signed && wide > w {
                smt::sign_extend(v, wide)
            } else {
                smt::word(val, wide)
            })
        } else {
            Ok(smt::truncate(v, wide))
        }
    }

    /// Make two operands agree in width, by resizing the *constant* one.
    ///
    /// A contract literal is written without a type, so its width has to come
    /// from the operand it meets. Sizing it from the widest name in scope instead
    /// makes `ret <= 255` a 64-bit comparison whenever a slice or array length (a
    /// `usize`) is also in scope, and an 8-bit `ret` against a 64-bit constant is
    /// ill-formed -- which the engine reports as `Unknown` for *every* obligation
    /// in the run, not just that one. So the width is decided here, per use.
    ///
    /// Only a constant is resized: a non-constant operand's width is a property
    /// of its type, and changing it would change what the term means. Two
    /// non-constant operands of different widths cannot arise from Rust that
    /// compiles, so that is refused rather than coerced.
    pub(super) fn align_widths(
        &self,
        a: Var,
        sa: Sign,
        b: Var,
        sb: Sign,
        signed: Sign,
    ) -> Result<(Var, Var), SpecError> {
        let signed = signed.eval();
        let (wa, wb) = (smt::bits(a), smt::bits(b));
        // Which operand is a *bare* literal, or a bare negation of one, and so
        // has no type of its own: Rust infers its width from the operand it meets,
        // and only such a value may be resized to the other side (`Sign::Literal`).
        //
        // Every other constant carries a type of its own -- a suffix (`1i8`), a
        // named bound (`i8::MIN`), a cast, or a fold with a typed operand -- and a
        // width mismatch between it and a typed partner is a Rust error (`E0308`),
        // not a resize. Resizing it instead let `-1i8 < (x as i16)` and
        // `1i8 == 1i16` *verify* although rustc rejects both: the signedness gate
        // sees two signed operands and passes, so the width was the only remaining
        // evidence, and it was being erased.
        let a_adapts = sa.adapts();
        let b_adapts = sb.adapts();
        let mismatch = || self.err("operands of different widths cannot be combined");
        match (self.const_value(a), self.const_value(b)) {
            // Both constants: give the pair one width. The range check runs on
            // whichever operand is resized: a contract that meets no typed name
            // still has to be one rustc would accept. `128 <= i8::MAX` is a
            // `literal out of range` error in Rust, and without the check here it
            // read as `-128 <= 127` -- always true -- so the shape is refused
            // rather than decided. A bare literal is checked as `+val` and a named
            // bound as its two's-complement value (see `resize_const`), so
            // `i8::MIN <= i8::MAX` still reads while `128 <= i8::MAX` does not.
            //
            // A *bare* literal's width is only a placeholder (it holds its value
            // at the scope's width); it must take the *other* operand's width,
            // whichever side is wider. Aligning to the narrower unconditionally
            // instead resized the *wider* side down -- `128i16 as i32 == 128`,
            // where the cast result is 32 bits and the literal is 8, narrowed the
            // 32-bit `128` to eight bits and refused a valid comparison.
            //
            // With *neither* operand a bare literal the two types are both fixed,
            // so a width mismatch is the Rust error and is refused; at equal width
            // the resize is the identity term but the range check still runs.
            (Some(_), Some(_)) => match (a_adapts, b_adapts) {
                (true, false) => Ok((self.resize_const(a, wb, signed, sa)?, b)),
                (false, true) => Ok((a, self.resize_const(b, wa, signed, sb)?)),
                (false, false) => {
                    if wa == wb {
                        let a = self.resize_const(a, wa, signed, sa)?;
                        let b = self.resize_const(b, wb, signed, sb)?;
                        Ok((a, b))
                    } else {
                        Err(mismatch())
                    }
                }
                (true, true) => {
                    if wa > wb {
                        Ok((self.resize_const(a, wb, signed, sa)?, b))
                    } else if wb > wa {
                        Ok((a, self.resize_const(b, wa, signed, sb)?))
                    } else {
                        let a = self.resize_const(a, wa, signed, sa)?;
                        let b = self.resize_const(b, wb, signed, sb)?;
                        Ok((a, b))
                    }
                }
            },
            // One constant: resize it to the other operand's width. This runs at
            // *equal* width too, where the resize is the identity term but the
            // range check is not: `128` meeting an `i8` must be refused, not read
            // as the bit pattern for `-128`. Skipping the call at equal width is
            // what let `x <= 128` mean `x <= -128` -- a wrong value and a false
            // proof. `sa`/`sb` carry each constant's own signedness, so a bare
            // literal (non-negative) is told apart from a signed bound that
            // happens to share its bit pattern.
            //
            // A constant whose type is *fixed* (not a bare literal) may only meet
            // a name of its own width; a mismatch is refused, as above.
            (Some(_), None) => {
                if a_adapts || wa == wb {
                    Ok((self.resize_const(a, wb, signed, sa)?, b))
                } else {
                    Err(mismatch())
                }
            }
            (None, Some(_)) => {
                if b_adapts || wa == wb {
                    Ok((a, self.resize_const(b, wa, signed, sb)?))
                } else {
                    Err(mismatch())
                }
            }
            (None, None) => {
                if wa == wb {
                    Ok((a, b))
                } else {
                    Err(mismatch())
                }
            }
        }
    }
}
