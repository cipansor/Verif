//! Element identity: which slice element a `&T` names, kept compositional through combinators.

use crate::mir::exec::value::Val;
use crate::smt;
use crate::smt::Pred;

/// A slice element named by the `(slice local, index)` pair its `&T` points at.
pub(super) type ElemRef = (u32, u64);

/// The pseudo-index `slice::last` keys its fresh element variable by.
///
/// A slice's length is symbolic, so `s[len - 1]` names no index the store can
/// pin. The element is a single fresh variable per slice, and this sentinel is
/// the key that makes every `last()` call on the same slice read the *same*
/// variable. It cannot collide with a real index: an array's elements are below
/// `MAX_INDEX_CHAIN`, and a `get(k)` index is a literal far below this.
pub(super) const LAST_INDEX: u64 = u64::MAX;

/// The slice element an `Option<&T>` payload names, carried *compositionally* so a
/// chain of combinators composes rather than each step reading only the operands'
/// leaf identities.
///
/// `slice::first`/`get` produce a leaf; `or`/`and` build a `Select` over their two
/// operands. Keeping the tree (rather than flattening each combinator's result to a
/// single leaf) is what makes `a.first().or(b.first()).or(c.first())` select the
/// *first* element on `Some`: a flat representation loses the inner `or`, and the
/// outer combinator then reads a missing identity as permission to take the
/// argument's element -- a false proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ElemId {
    /// A concrete `(slice, index)` the reference was built from.
    Leaf(ElemRef),
    /// `cond` selects the first child on true, the second on false. Either child
    /// may itself be a `Select`, so the tree is not flattened.
    Select(Pred, Box<ElemId>, Box<ElemId>),
}

/// Fold an element identity into an `ite` over the element words it names, or
/// `None` when any leaf is missing or poisoned. `read` resolves a leaf to its word
/// *and sign*, so a signed slice element keeps its signedness (a conditional choice
/// between two elements of one slice has one shared sign, which must survive).
pub(super) fn eval_elem_id(id: &ElemId, read: &impl Fn(ElemRef) -> Option<Val>) -> Option<Val> {
    match id {
        ElemId::Leaf(e) => read(*e),
        ElemId::Select(c, t, f) => {
            let then = eval_elem_id(t, read)?;
            let els = eval_elem_id(f, read)?;
            match (then, els) {
                (Val::Sym(a, sa), Val::Sym(b, _)) => Some(Val::Sym(smt::ite(*c, a, b), sa)),
                _ => None,
            }
        }
    }
}
