//! The contract expression parser: Rust's precedence, and Rust's typing rules.

use crate::mir::parse::Const;
use crate::mir::spec::contract::SpecError;
use crate::mir::spec::token::{Tok, tokenize};
use crate::smt;
use crate::smt::{Pred, Var};
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Parser<'a> {
    pub(super) toks: Vec<Tok>,
    pub(super) pos: usize,
    pub(super) args: &'a BTreeMap<String, Var>,
    pub(super) ret: Option<Var>,
    pub(super) text: String,
    /// Which argument names have a *signed* type. A contract's `<` is the
    /// signed or the unsigned comparison depending on the operand, and the
    /// unsigned one calls `-1` the largest value, so reading it off the type is
    /// the difference between a contract that says what it means and one that
    /// silently says something else.
    pub(super) signed: &'a BTreeSet<String>,
    /// Whether `ret` is signed.
    pub(super) ret_signed: bool,
    /// What to say when `ret` has no value to name. It is supplied by the
    /// caller because only the caller knows *why*: outside an `ensures` the name
    /// is meaningless, an aggregate return has no single word, and a scalar
    /// return can be unbound because the value is not known on this path. These
    /// are three different problems and the message must not describe the wrong
    /// one -- a scalar return reported as an aggregate sends the reader looking
    /// for a tuple that is not there.
    pub(super) ret_absent: &'static str,
    /// `Enum::Variant` → `(discriminant, tag width)`. Empty outside a contract
    /// evaluation, which is what makes `eval_invariant` (which has no enum
    /// layouts in hand) refuse such a name rather than guess a constant.
    pub(super) variant_consts: BTreeMap<String, (u64, u8)>,
    /// The enum-typed argument names, so a variant name that is *not* in
    /// `variant_consts` can be reported as a bad variant rather than an unknown
    /// constant.
    pub(super) enum_args: BTreeSet<String>,
    /// Named `const` items, name → the literal the item was defined with, so a
    /// contract can name a constant the way the body does. Empty outside a
    /// contract evaluation that was given the program's table, in which case a
    /// `const` name is refused rather than guessed at -- the same answer the
    /// reader gave before this table existed. See [`FieldEnv::consts`].
    pub(super) consts: BTreeMap<String, Const>,
    /// The *entry* value of each name a contract may write `old(name)` for.
    ///
    /// A reference argument's name denotes the value it addresses, which the body
    /// may write, so an `ensures` that names it means the value at *return*; the
    /// entry value is reachable only through `old`. Empty outside an `ensures`,
    /// where `old` is refused rather than guessed -- the same discipline as
    /// `ret_absent`.
    pub(super) old_args: BTreeMap<String, Var>,
    /// `(tag, success discriminant, failure discriminant)` for an enum-returning
    /// function, so `ret.is_ok()` and friends read the tag. `None` when the return
    /// is not an enum, in which case the methods are refused rather than answered
    /// from a tag that does not exist.
    pub(super) ret_enum_tags: Option<(Var, u64, u64)>,
    /// The `ret.<Variant>` payload bindings, mangled name → `(tag, discriminant)`.
    /// A clause that mentions one of these is guarded on the tag, because the
    /// payload exists only on that variant's paths. See
    /// [`FieldEnv::ret_payload_guards`].
    pub(super) ret_payload_guards: BTreeMap<String, (Var, u64)>,
    /// The `(min, max)` envelope, as `i128`, of the *literals and folded
    /// intermediate values* in the term a `Var` holds. Rust range-checks every
    /// literal and every constant `+ - *` intermediate against the type the
    /// expression is read at, not only the value that meets the comparison:
    /// `2 & 128` for an `i8` is `literal out of range for i8` although the fold's
    /// value is `0`, and `128 - 63` is rejected although its value `65` fits.
    /// The engine folds the term, so the reader can only see the result; this
    /// map remembers what the result was built from. Terms are hash-consed
    /// (`smt::mk_term`), so keying on the term id is exact.
    ///
    /// A complement (`!128`) is *not* propagated into the envelope through its
    /// value: the complement's own `Opaque` payload already carries the operand
    /// that Rust range-checks (`128`), and the complement's *value* (`127`) is
    /// not a literal. Only a bare literal, a unary `-`, and a `+ - *` fold
    /// contribute.
    pub(super) range: BTreeMap<u32, (i128, i128)>,
    /// The term ids of *pristine bare literals* (`128`, `1`). A bare literal is
    /// the one thing Rust does *not* check as written when it sits directly under
    /// a unary `-`: `-128` is legal for an `i8` even though `128` alone is not,
    /// because the negated value, not the magnitude, is what meets the type. This
    /// set tells `parse_neg` apart that case from a literal *inside* a fold, whose
    /// magnitude is checked as written (`-(128 - 63)` is rejected for its `128`).
    pub(super) bare_literals: BTreeSet<u32>,
    /// The `[start, end)` token ranges of *parenthesized predicate groups* whose
    /// inner conjuncts already carry their per-variant payload guards.
    ///
    /// `parse_and` guards each conjunct by scanning the tokens it consumed. A group
    /// re-enters the predicate grammar, so its inner conjuncts are guarded per
    /// variant -- and then the enclosing conjunct's scan would find both payload
    /// names again and add a *combined* guard `tag == 0 && tag == 1`, which is
    /// unsatisfiable and makes the whole group vacuously true:
    /// `(ret.Ok == 9 && ret.Err == 8)` was *verified* on a body returning `Err(7)`.
    /// The scan skips any token inside a recorded range, so the inner guards are the
    /// only ones applied -- each payload restricted to its own variant, which is the
    /// correct reading.
    ///
    /// The range is *not* dropped by a negation, and that is deliberate: a negated
    /// payload clause is guarded by [`Parser::parse_cmp`]'s `!` arm, which applies the
    /// discriminant guard to the whole negated predicate. The range stays recorded so
    /// the enclosing conjunct's scan skips the already-guarded tokens.
    pub(super) guarded_groups: Vec<(usize, usize)>,
    /// True while [`Parser::parse_cmp`] is parsing the operand of a `!`.
    ///
    /// A negation must not guard its operand's payload clause *inside* the `!`:
    /// `!(ret.Ok == 9)` as `!(tag == 0 => payload == 9)` is false on an `Err` return,
    /// a false refutation, while the equivalent `ret.Ok != 9` reads
    /// `tag == 0 => payload != 9`, true there. A payload clause is *scoped* to its
    /// variant, and the scope wraps the whole clause including the negation, so the
    /// guard is applied by the `!` arm *outside* the `not`, and `guard_ret_payloads`
    /// returns its clause unchanged while this is set.
    pub(super) in_negation: bool,
    /// The width a shift amount's bare literals are floored at, or `0` outside an
    /// amount.
    ///
    /// A shift amount is a value of its *own* type, not of the shifted operand's:
    /// Rust leaves the amount's type unconstrained, so an unsuffixed amount
    /// expression defaults to `i32` and is folded at 32 bits. Sizing the amount's
    /// bare literals to the scope's width instead made `x >> (2 << 7)` fold the
    /// amount to `0` at an eight-bit scope (the eight-bit `2 << 7` wraps) where
    /// rustc computes `256` and rejects the shift, so the reader *decided* a
    /// comparison on a program rustc rejects. Flooring at 32 bits makes the fold
    /// agree with rustc's `i32` evaluation, so the wrapped value never appears.
    ///
    /// The floor is the amount's *inferred* type, which is [`amount_width`]'s job:
    /// `i32` when nothing in the amount fixes it, or the width of a *typed*
    /// (suffixed) operand when one does -- `1u8 + (2 << 7)` is a `u8` expression,
    /// so its `2 << 7` is `0u8`, not the `256` a blind `i32` floor would build.
    /// The field is set at each shift and restored after the amount is parsed, so a
    /// nested shift's *operand* still sees the enclosing amount's floor.
    ///
    /// [`amount_width`]: Self::amount_width
    pub(super) amount_floor: u8,
    /// The token indices at which an *identifier the parser was given* (an
    /// argument, `ret`, a local, `old(...)`, `*name`) was consumed, rather than a
    /// written literal, an associated constant (`i8::MIN`) or a `const` item.
    ///
    /// This is *lexical* provenance, and it has to be: a name can be bound to a
    /// constant term -- an invariant is evaluated in the loop-head state, where a
    /// counter like `i` holds the constant it had on entry (`0`) -- so a name and
    /// a written `0` can be the *same* hash-consed term. Keying provenance on the
    /// term id marked a written literal as a name (a written `0 - 1` was accepted
    /// because an argument was pinned to `0` elsewhere in the contract). Rust never
    /// treats a variable's arithmetic as a constant expression, so `i - 1` is a
    /// wrapping subtraction, not the compile error `0u32 - 1u32`; a `const` *item*
    /// and an associated constant, by contrast, Rust really does const-evaluate, so
    /// they stay written constants.
    pub(super) name_tokens: BTreeSet<usize>,
}

impl<'a> Parser<'a> {
    pub(super) fn new(
        s: &str,
        args: &'a BTreeMap<String, Var>,
        ret: Option<Var>,
        signed: &'a BTreeSet<String>,
        ret_signed: bool,
    ) -> Parser<'a> {
        Parser {
            toks: tokenize(s),
            pos: 0,
            args,
            ret,
            text: s.to_string(),
            signed,
            ret_signed,
            variant_consts: BTreeMap::new(),
            enum_args: BTreeSet::new(),
            consts: BTreeMap::new(),
            old_args: BTreeMap::new(),
            ret_enum_tags: None,
            ret_payload_guards: BTreeMap::new(),
            range: BTreeMap::new(),
            bare_literals: BTreeSet::new(),
            name_tokens: BTreeSet::new(),
            guarded_groups: Vec::new(),
            in_negation: false,
            amount_floor: 0,
            ret_absent: "`ret` is only meaningful in `ensures`",
        }
    }

    /// Whether the variable named `name` is signed, for choosing the comparison.
    pub(super) fn is_signed_name(&self, name: &str) -> bool {
        if name == "ret" || name == "result" {
            return self.ret_signed;
        }
        self.signed.contains(name)
    }

    /// Recognize `<name>.is_ok()` / `.is_some()` / `.is_err()` / `.is_none()` as
    /// a whole predicate, where `<name>` is `ret` (an enum-returning function) or
    /// an enum-typed *argument*.
    ///
    /// The four are the *discriminant* predicates: `is_ok`/`is_some` test the
    /// success variant's tag (`Ok` is 0, `Some` is 1) and `is_err`/`is_none` the
    /// failure one. They are total over the tag, so they need no payload guard --
    /// unlike `ret.Ok`, which names a payload that exists on only one variant.
    ///
    /// An argument's tag is bound under `arg__tag`, and the *discriminants* are not
    /// recorded per argument (only `ret`'s are), so for an argument the method is
    /// read against the tag's own domain: `is_ok`/`is_some` test the *success*
    /// discriminant from the enum's layout, which the parser looks up. That lookup
    /// is the one the return case avoids by recording the pair up front; the
    /// argument case resolves it here so the two agree on what `Ok`/`Some` mean.
    ///
    /// Returns `Ok(None)` when the tokens are not this shape (so the caller
    /// continues with the ordinary grammar) and `Err` when they *are* the shape but
    /// the name is not an enum, which is a refusal rather than a silent
    /// fall-through: `ret.is_ok()` on a `u8` return must not be read as some other
    /// comparison.
    pub(super) fn try_ret_variant_method(&mut self) -> Result<Option<Pred>, SpecError> {
        let Some(Tok::Ident(base)) = self.peek() else { return Ok(None) };
        // `ret . method (` -- four tokens. A bare `ret` (no `.`) is left for the
        // ordinary grammar, which resolves it to the return value.
        if !matches!(self.toks.get(self.pos + 1), Some(Tok::Op(o)) if o == ".") {
            return Ok(None);
        }
        let Some(Tok::Ident(method)) = self.toks.get(self.pos + 2) else { return Ok(None) };
        if !matches!(self.toks.get(self.pos + 3), Some(Tok::Op(o)) if o == "(") {
            return Ok(None);
        }
        if !matches!(self.toks.get(self.pos + 4), Some(Tok::Op(o)) if o == ")") {
            return Ok(None);
        }
        let base = base.clone();
        let method = method.clone();
        // An enum-typed *argument* binds its tag under `arg__tag`, and that is
        // checked first: an argument's own name wins over the `ret`/`result` alias,
        // so a function with an argument called `result` reads the argument rather
        // than the return.
        let arg_tag = self.args.get(&format!("{base}__tag")).copied();
        let (tag, success, failure) =
            if let Some(tag) = arg_tag {
                let Some(sf) = self.arg_enum_discriminants(&base) else { return Ok(None) };
                (tag, sf.0, sf.1)
            } else if base == "ret" || base == "result" {
                match self.ret_enum_tags {
                    Some(t) => t,
                    None => return Err(self.err(
                        "`is_ok`/`is_some`/`is_err`/`is_none` is only meaningful on an enum return",
                    )),
                }
            } else {
                // Not an enum argument and not `ret`: not this shape, so the caller's
                // ordinary grammar reports the `.`.
                return Ok(None);
            };
        let d = match method.as_str() {
            "is_ok" | "is_some" => success,
            "is_err" | "is_none" => failure,
            _ => return Ok(None),
        };
        let p = smt::eq_const(tag, d);
        self.pos += 5;
        Ok(Some(p))
    }

    /// The `(success, failure)` discriminants of an enum-typed *argument*, from the
    /// variant constants the binder recorded (`<arg>::Ok`, `<arg>::Some`, …).
    ///
    /// Returns `None` when the argument is not an enum (no `__tag` binding) or has
    /// neither a success nor a failure variant -- a user enum with neither `Ok` nor
    /// `Some` has no "success" that the type alone names, so `is_ok` on it is
    /// refused rather than guessed.
    fn arg_enum_discriminants(&self, arg: &str) -> Option<(u64, u64)> {
        let find = |v: &str| self.variant_consts.get(&format!("{arg}::{v}")).map(|(d, _)| *d);
        let success = find("Ok").or_else(|| find("Some"))?;
        let failure = find("Err").or_else(|| find("None"))?;
        Some((success, failure))
    }

    pub(super) fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }

    pub(super) fn err(&self, reason: impl Into<String>) -> SpecError {
        SpecError { text: self.text.clone(), reason: reason.into() }
    }

    pub(super) fn eat_op(&mut self, op: &str) -> bool {
        if let Some(Tok::Op(o)) = self.peek() {
            if o == op {
                self.pos += 1;
                return true;
            }
        }
        false
    }

    /// Whether the `(` at the cursor opens a parenthesized *predicate* rather
    /// than arithmetic. Scans to the matching `)` and looks for a comparator or
    /// a boolean operator *anywhere inside* that group. Only a lookahead --
    /// nothing is consumed.
    ///
    /// The scan must not stop at depth one. `((a == 0))` is a predicate wearing a
    /// redundant pair of parentheses, and its comparator sits at depth two; a
    /// depth-one test misses it, the group is then read as arithmetic, the `==`
    /// cannot be consumed, and the whole contract fails to parse. A contract that
    /// fails to parse is a function that never gets verified, so the extra pair
    /// would quietly drop the obligation.
    ///
    /// Looking deeper is safe because the scan stops at the matching close: for
    /// `(a + b) == c` the scan returns at the `)` after `b` and never sees the
    /// `==`, so the group stays arithmetic.
    pub(super) fn paren_is_predicate(&self) -> bool {
        self.paren_is_predicate_from(self.pos)
    }

    /// [`Self::paren_is_predicate`], starting at an explicit token index.
    ///
    /// The `!` lookahead needs this: to decide whether `!` negates a *predicate* it
    /// must ask about the `(` that follows the `!`, not the one at the cursor.
    fn paren_is_predicate_from(&self, start: usize) -> bool {
        let mut depth = 0usize;
        for (off, t) in self.toks[start..].iter().enumerate() {
            match t {
                Tok::Op(o) if o == "(" => {
                    // A group whose leading predicate is an enum method
                    // (`(ret.is_ok())`, `!(x.is_none())`) is a predicate even though
                    // it carries no comparator. Recognising it here is what makes
                    // grouping and negation of the enum-method predicates parse
                    // instead of falling through to arithmetic.
                    if self.enum_method_is_predicate_from(start + off) {
                        return true;
                    }
                    depth += 1;
                }
                Tok::Op(o) if o == ")" => {
                    depth -= 1;
                    if depth == 0 {
                        return false;
                    }
                }
                Tok::Op(o)
                    if matches!(
                        o.as_str(),
                        "==" | "!=" | "<=" | ">=" | "<" | ">" | "&&" | "||"
                    ) =>
                {
                    return true;
                }
                Tok::Ident(n) if n == "true" || n == "false" => return true,
                _ => {}
            }
        }
        false
    }

    /// Whether the `(` at `start` opens the `base.method()` shape of an enum
    /// discriminant predicate (`ret.is_ok()`, `x.is_none()`).
    ///
    /// This is a *syntactic* lookahead only: whether `base` really names an enum is
    /// decided when the predicate is parsed (and refused if it is not). It exists so
    /// the grouping and negation lookaheads treat `(ret.is_ok())` as a predicate
    /// rather than arithmetic; without it the method reached the arithmetic parser
    /// and the contract was skipped.
    fn enum_method_is_predicate_from(&self, start: usize) -> bool {
        matches!(self.toks.get(start), Some(Tok::Op(o)) if o == "(")
            && self.enum_method_shape(start + 1)
    }

    /// The bare `base.method()` shape of an enum discriminant predicate, with no
    /// enclosing parenthesis: `Ident . is_ok|is_some|is_err|is_none ( )` at `start`.
    /// Used for `!ret.is_some()`, where the `!` is followed by the method directly.
    fn enum_method_shape(&self, start: usize) -> bool {
        if !matches!(self.toks.get(start), Some(Tok::Ident(_))) {
            return false;
        }
        if !matches!(self.toks.get(start + 1), Some(Tok::Op(o)) if o == ".") {
            return false;
        }
        let Some(Tok::Ident(m)) = self.toks.get(start + 2) else { return false };
        if !matches!(m.as_str(), "is_ok" | "is_some" | "is_err" | "is_none") {
            return false;
        }
        matches!(self.toks.get(start + 3), Some(Tok::Op(o)) if o == "(")
            && matches!(self.toks.get(start + 4), Some(Tok::Op(o)) if o == ")")
    }

    /// Whether the `!` at the cursor applies to a *predicate* rather than a value.
    ///
    /// True for `!(a == b)` (a parenthesized predicate) and `!true`/`!false`; false
    /// for `!x`, `!7` and `!x == 5`, where `!` is the unary prefix on a value.
    pub(super) fn bang_is_predicate(&self) -> bool {
        match self.toks.get(self.pos + 1) {
            Some(Tok::Op(o)) if o == "(" => self.paren_is_predicate_from(self.pos + 1),
            Some(Tok::Ident(n)) if n == "true" || n == "false" => true,
            // `!ret.is_some()`: the `!` is followed by the enum method directly, so
            // the predicate shape is the bare `base.method()` rather than a group.
            Some(Tok::Ident(_)) => self.enum_method_shape(self.pos + 1),
            _ => false,
        }
    }

    pub(super) fn expect_end(&self) -> Result<(), SpecError> {
        if self.pos == self.toks.len() {
            Ok(())
        } else {
            Err(self.err(format!("trailing tokens from token {}", self.pos)))
        }
    }
}
