//! The typing state of a contract operand: fixed, adaptable, or width-dependent.

/// The signedness of a subexpression: signed, unsigned, or *not yet known*.
///
/// A bare literal has no type of its own -- Rust infers it from the operand it
/// meets -- so reading it as either sign at the point it is parsed is a guess.
/// The guess is harmless where signed and unsigned agree (`+`, `&`, `==`) but
/// wrong where they do not (`>>`, `/`, `%`, an ordering comparison), and the
/// wrong pick *discharged* `ensures: ret <= (!0 >> 1)` for an `i8` (a false
/// proof: `!0 >> 1` is `127` unsigned and `-1` signed).
///
/// So an untyped operand is carried as `Literal` (a bare, non-negative literal,
/// whose value is unambiguous) or `Opaque` (an untyped constant that is not a
/// plain literal -- the complement of one, or a fold of untyped operands -- whose
/// sign cannot be recovered). An untyped operand adopts the typed operand's sign
/// at a bitwise or additive operator; a *sign-sensitive* operator (`>>`, `/`,
/// `%`, an ordering comparison, a widening cast) refuses an `Opaque` operand
/// rather than guessing, because the two readings disagree there.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Sign {
    Signed,
    Unsigned,
    /// A negated *bare* literal, `-1` or `-128`: signed, but — like a literal —
    /// its width is inferred from the operand it meets (`-1 < (x as i16)` is
    /// well-typed). A suffixed or bound constant (`-1i8`, `i8::MIN`) is `Signed`
    /// and carries its own width, so a mismatch with a typed partner is `E0308`.
    NegLiteral,
    Literal,
    /// An untyped constant that is not a bare literal -- the complement of one
    /// (`!0`, `!128`) -- whose sign cannot be recovered, so it takes the operand's.
    /// The payload is the *(min, max) envelope of the operand literals* Rust
    /// range-checks against the type the complement meets -- `(128, 128)` for
    /// `!128`, `(63, 128)` for `!(128 - 63)` -- because Rust checks those literals
    /// even though the reader holds the complement's value. It is carried here
    /// rather than recorded in the `range` map: the complement's value term is a
    /// plain constant (`!128` is `word(127, 8)`), so it is *hash-consed with an
    /// unrelated bare `127`* and attaching the operand's envelope to that id made
    /// the reader refuse the innocent literal. `None` when the operand is not a
    /// tracked constant, which is the conservative reading: the fit cannot be shown.
    Opaque(Option<(i128, i128)>),
}

impl Sign {
    pub(super) fn from_bool(b: bool) -> Sign {
        if b { Sign::Signed } else { Sign::Unsigned }
    }
    /// The sign to *evaluate* with, for a `+ - * & | ^ <<` or `== !=`: signed and
    /// unsigned agree there, so an untyped operand may take the other side's sign
    /// (or unsigned, which is a literal's natural reading).
    pub(super) fn eval(self) -> bool {
        matches!(self, Sign::Signed | Sign::NegLiteral)
    }
    /// Whether this is an untyped constant that is not a bare literal.
    pub(super) fn is_opaque(self) -> bool {
        matches!(self, Sign::Opaque(_))
    }
    /// The complement operand literals' envelope, when it is tracked.
    pub(super) fn opaque_operand(self) -> Option<(i128, i128)> {
        if let Sign::Opaque(m) = self { m } else { None }
    }
    /// Whether the operand's *width* is inferred from the other side rather than
    /// fixed by its own type. A bare literal, a bare negation of one, and an
    /// untyped constant that is not a bare literal (the complement of one, or a
    /// fold of untyped operands -- `!0`, `(!0 + 1)`) all have no type of their own,
    /// so Rust infers their width from the operand they meet. Only a value whose
    /// type is fixed (`1i8`, `i8::MIN`, a cast, a name) has a width of its own, and
    /// a mismatch between it and a typed partner is `E0308`.
    pub(super) fn adapts(self) -> bool {
        !self.fixes_type()
    }
    /// Whether the operand's type is *fixed* by its own form (`1i8`, `i8::MIN`, a
    /// cast, a name) rather than inferred from context. Such a value cannot meet
    /// an operand of another width or signedness.
    pub(super) fn fixes_type(self) -> bool {
        matches!(self, Sign::Signed | Sign::Unsigned)
    }
    /// The sign a *typed* operand forces on an untyped partner, if any.
    pub(super) fn typed(self) -> Option<bool> {
        match self {
            Sign::Signed | Sign::NegLiteral => Some(true),
            Sign::Unsigned => Some(false),
            Sign::Literal | Sign::Opaque(_) => None,
        }
    }
    /// Resolve a pair: the typed operand's sign, or `None` when neither is typed.
    pub(super) fn resolve(a: Sign, b: Sign) -> Option<bool> {
        a.typed().or_else(|| b.typed())
    }
    /// The sign of `a <op> b`: the typed operand's, or the untyped pair's own.
    ///
    /// A pair with a *fixed* operand takes that operand's sign. With neither fixed
    /// the result keeps the pair's own nature: `Opaque` when a width-dependent
    /// untyped constant is involved (`!0 + 2`), `NegLiteral` when the pair is a
    /// signed but width-adaptive value (`-1 + 1`), and `Literal` otherwise.
    pub(super) fn combine(a: Sign, b: Sign) -> Sign {
        if a.fixes_type() || b.fixes_type() {
            if a == Sign::Signed || b == Sign::Signed { Sign::Signed } else { Sign::Unsigned }
        } else if a.is_opaque() || b.is_opaque() {
            // A fold of complements (`!0 + 2`) has no tracked operand of its own;
            // the operands' literal envelopes are unioned, so a literal anywhere
            // under the fold is still range-checked where the fold is read. `None`
            // only when neither side carried one (the conservative reading).
            Sign::Opaque(Sign::union_env(a.opaque_operand(), b.opaque_operand()))
        } else if a == Sign::NegLiteral || b == Sign::NegLiteral {
            Sign::NegLiteral
        } else {
            Sign::Literal
        }
    }
    /// Is this a sign-*ambiguous* operand: an untyped constant that is not a bare
    /// literal, so signed and unsigned readings of it differ?
    pub(super) fn ambiguous(self) -> bool {
        self.is_opaque()
    }
    /// The union of two optional envelopes: the min of the mins and the max of the
    /// maxes, or the one that is present when only one is.
    pub(super) fn union_env(
        a: Option<(i128, i128)>,
        b: Option<(i128, i128)>,
    ) -> Option<(i128, i128)> {
        match (a, b) {
            (Some((alo, ahi)), Some((blo, bhi))) => Some((alo.min(blo), ahi.max(bhi))),
            (Some(e), None) | (None, Some(e)) => Some(e),
            (None, None) => None,
        }
    }
}
