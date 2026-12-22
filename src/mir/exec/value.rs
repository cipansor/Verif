//! The values an environment holds: a word with a signedness, a predicate, or a refusal.

use crate::mir::parse::Ty;
use crate::smt::{Pred, Var};

/// A symbolic value.
///
/// `Unknown` propagates: any operation on it stays unknown, and a path that
/// returns or asserts an unknown value is not evidence of anything. That is the
/// single rule that keeps this frontend honest — there is no place where an
/// unmodelled construct is quietly given a convenient meaning.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sign {
    /// The type is `i8`/`i16`/`i32`/`i64`/`i128`/`isize`.
    Signed,
    /// The type is unsigned, or has no integer signedness at all.
    Unsigned,
    /// The dump did not print enough type for the sign to be read -- a literal
    /// with no suffix, and nothing in scope to take it from.
    ///
    /// This variant is why the enum has three cases rather than two. The bug the
    /// type exists to prevent was a *default*: a site that could not read the
    /// sign fell back to unsigned, and unsigned `0 < a` on an `i8` calls
    /// `i8::MIN` the largest value. With only two variants that fallback is
    /// always available to write; with three, every signedness-sensitive site has
    /// to handle `Unknown` explicitly and the compiler names the ones that do not.
    Unknown,
}

impl Sign {
    /// The sign `ty` declares.
    ///
    /// A type with no integer signedness (`bool`, an aggregate, a reference)
    /// answers `Unsigned`, which is the right reading for *widening* it (zero
    /// fill) but not for a comparison -- but rustc gives such a type no
    /// comparison to make, so `Unsigned` is not a fallback here, it is the
    /// reading.
    pub fn of(ty: &Ty) -> Sign {
        if ty.is_signed() { Sign::Signed } else { Sign::Unsigned }
    }

    /// The sign, or `None` when it could not be read.
    ///
    /// Deliberately *not* named `is_signed`: a `bool` answer would let a
    /// signedness-sensitive site write `if v.is_signed()` and silently take the
    /// unsigned branch on `Unknown`, which is the false proof the type prevents.
    /// Every caller has to say what it does when the sign is missing.
    pub fn known(self) -> Option<bool> {
        match self {
            Sign::Signed => Some(true),
            Sign::Unsigned => Some(false),
            Sign::Unknown => None,
        }
    }

    /// The sign a bare `bool` (as the seeds and the `Indexed` store carry it)
    /// stands for. Kept as a constructor so the conversion is in one place: a
    /// `bool` read the wrong way round is exactly the bug this type exists to
    /// make impossible.
    pub fn of_bool(signed: bool) -> Sign {
        if signed { Sign::Signed } else { Sign::Unsigned }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Val {
    /// A bit-vector of a known width, *and* the signedness its type declares.
    ///
    /// The sign lives in the value rather than beside it because the bug it
    /// prevents was precisely a signedness threaded alongside: each call site
    /// asked `operand_signedness` and a site that forgot got `Unsigned`. `0 < a`
    /// on an `i8` became an unsigned test (so `i8::MIN` read as positive), and
    /// `-1i8 as i16` zero-filled to `255` -- two reachable false proofs, both
    /// from a missing sign. Here a missing sign is a construction-site error.
    Sym(Var, Sign),
    Bool(Pred),
    /// An aggregate (array or tuple). Its parts live in the environment's
    /// `elems`/`fields` maps, keyed by the aggregate's own local.
    Agg,
    Unknown,
}
