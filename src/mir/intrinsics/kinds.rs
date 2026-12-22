//! The vocabulary: which operation a recognised call name denotes.

use crate::mir::parse::{BinOp, Ty};
use crate::smt::{Pred, Var};

/// The widest bit-vector the divider is asked about.
///
/// The engine's divider is exact but large, and a quotient term at `u64` is past
/// what the BDD holds. Above this the model declines, which leaves the path
/// unknown rather than slow. Declining is the intended answer; a model that
/// hangs is worse than one that says "I could not decide".
pub const DIV_MAX_WIDTH: u8 = 32;

/// The widest operand whose *product* the intrinsics model will widen to test.
///
/// Overflow for a product needs the exact `2w`-bit result, and a `2w`-bit
/// multiplier is the scaling wall this crate documents. Past this the query is
/// not worth posing, so the model declines and the path stays unknown. The plain
/// `*` path reaches further -- it uses an exact division test rather than a
/// widened product, and `DIV_MAX_WIDTH` is its limit -- so this bound is the
/// intrinsics' own, stated here so the two cannot be confused.
///
/// The bound is measured rather than guessed. The widened product is what makes a
/// `u16` product decidable at all: with this bound at 8, every `u16`
/// `saturating_mul`/`checked_mul` reported "past what the model covers" and no
/// contract over one could be settled. At 16 a guarded `u16` product is
/// *verified* and a mis-guarded one is correctly *refuted*, both in under 200ms,
/// because the obligation's guard and the model's predicate are the same term and
/// the boolean fold settles them without blasting the multiplier.
///
/// **Raised to 32, and the two costs were measured apart.** What the wider bound
/// admits is the whole `u32` surface, and it pays off because the two shapes at
/// `u32` cost very different things:
///
/// * the *value* -- the `wrapping_*` family, which builds no predicate -- is a
///   plain `w`-bit multiply and settles in milliseconds: `x.wrapping_mul(31)`,
///   `x.wrapping_mul(y)`, `(x * y) * z` and `x * x` all verify in under 50ms, and
///   `hash_step` (`h.wrapping_mul(31).wrapping_add(b as u32)`) went from
///   `incomplete` to `verified` in 0.00s;
/// * the *widened* `2w`-bit product is built only when a family actually needs the
///   failure predicate. It is a 64-bit multiply, so it is not free: a constant
///   multiplier usually folds the obligation without blasting it
///   (`x.saturating_mul(2)` verifies in 0.00s), while a fully symbolic one can
///   answer `Unknown` after ~5s -- `x.saturating_mul(y)` at `u32` is undecided,
///   which is the honest answer, not a wrong one, and it is bounded by the
///   engine's own apply budget rather than hanging.
///
/// The bound is `32` and not `64` because `2w == 128` cannot be widened at all:
/// `mul_failure` clamps the widened width at 64, so a `u64` product's predicate is
/// refused (`wide == w`) and reported "past what the model covers". Raising this
/// constant to 64 would not help even for the *value*: a `u64` `wrapping_mul` is
/// already past the BDD wall and comes back `incomplete` in 0.01s. So 32 is where
/// the cheap shape reaches and the expensive one is merely declined.
///
/// It is *not* the division form the plain-`*` path uses. That form was measured
/// here and is strictly worse: a `u16` idiom that the widened test settles in
/// 180ms came back `Unknown` after 3.2s, because these idioms ask about the
/// *value* of a `core` call and carry no hand-written guard for a division to
/// cancel against. The two paths therefore share the overflow *rule* but not its
/// cheapest spelling.
pub const MUL_MAX_WIDTH: u8 = 32;

/// The widest base `pow` is modelled at.
///
/// Lower than [`MUL_MAX_WIDTH`], and deliberately so. `pow`'s fold is up to 64
/// `mul_failure` queries composed into one term -- a `mul` and a squaring per
/// exponent bit -- so it costs a large multiple of a single product rather than
/// the product itself. Raising this to the product bound buys nothing and costs
/// seconds: a `u16` `saturating_pow` with a symbolic exponent was still
/// `Unknown`, but only after twelve seconds of diagram work, where the same
/// refusal at 8 bits is immediate. An answer that cannot be reached is not worth
/// paying for, so the fold keeps the tighter bound.
pub const POW_MAX_WIDTH: u8 = 8;

/// The discriminant of the `Some` variant, where a modelled `Option` payload
/// lives. rustc numbers `None` 0 and `Some` 1.
pub const SOME_TAG: u64 = 1;

/// The discriminant of the `None` variant. The complement of [`SOME_TAG`].
pub const NONE_TAG: u64 = 0;

/// The discriminant of the `Ok` variant, where a modelled `Result` payload lives.
/// rustc numbers `Ok` 0 and `Err` 1 -- the opposite of `Option`'s numbering, which
/// is why the executor reads the payload variant off the method rather than
/// assuming [`SOME_TAG`].
pub const OK_TAG: u64 = 0;

/// The discriminant of `ControlFlow`'s `Continue` variant, which carries the
/// value a `?` *yields*. rustc numbers `Continue` 0 and `Break` 1, so `Break` --
/// the residual that `?` returns early -- is [`BREAK_TAG`].
pub const CONTINUE_TAG: u64 = 0;

/// The discriminant of `ControlFlow`'s `Break` variant, which carries the
/// residual (the error) a `?` propagates. See [`CONTINUE_TAG`].
pub const BREAK_TAG: u64 = 1;

/// The discriminants of `core::cmp::Ordering`'s variants, which `Ord::cmp`
/// returns. Unlike `Option`/`Result` the numbering is signed and negative for
/// `Less`: `Less` is -1, `Equal` 0, `Greater` 1, all read at the enum's `i8`
/// discriminant width. A three-way comparison is exactly the sign of `x - y`, so
/// the model is `ite(slt(x, y), LESS, ite(slt(y, x), GREATER, EQUAL))` and the
/// three constants are the tags a `switchInt` on `discriminant(_)` compares.
pub const ORDERING_LESS: i64 = -1;
/// `Ordering::Equal`'s discriminant. See [`ORDERING_LESS`].
pub const ORDERING_EQUAL: i64 = 0;
/// `Ordering::Greater`'s discriminant. See [`ORDERING_LESS`].
pub const ORDERING_GREATER: i64 = 1;

/// What a modelled intrinsic computes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Intrinsic {
    /// The operation, result taken modulo `2^w`. Cannot fail.
    Wrapping(BinOp),
    /// The operation, clamped to the type's range. Cannot fail.
    Saturating(BinOp),
    /// The operation as `Option<T>`: `None` where it would overflow or divide by
    /// zero, `Some(result)` otherwise.
    Checked(BinOp),
    /// The operation as `(T, bool)`: the wrapped result and whether it overflowed.
    /// Cannot fail.
    ///
    /// The flag is the *same* predicate the `checked_` family negates and the
    /// `saturating_` family branches on, so the three families cannot disagree
    /// about what "overflow" means.
    Overflowing(BinOp),
    /// A unary operator (`neg`, `abs`) in one of the four families.
    ///
    /// `neg` and `abs` are not two-operand operators, so they do not fit the
    /// `BinOp` variants above; they are unary *shapes* that each family happens to
    /// define. The family is carried because the four disagree about the failure
    /// case -- `wrapping_neg` returns the wrapped value, `checked_neg` returns
    /// `None`, `saturating_neg` clamps, `overflowing_neg` reports the flag.
    Unary(Family, UnOp),
    /// A bit count: one of `count_ones`, `count_zeros`, `leading_zeros`,
    /// `leading_ones`, `trailing_zeros` or `trailing_ones`.
    ///
    /// Its result is wider than its operand (`u8::count_ones` returns `u32`), so
    /// unlike every other shape it is built at the operand's width and
    /// zero-extended to the destination's. It cannot fail.
    Bits(BitKind),
    /// `iN::ilog2`/`iN::ilog10`: the integer logarithm, floor.
    ///
    /// `ilog2` is the index of the highest set bit and `ilog10` the largest `k`
    /// with `10^k <= x`. Like a bit count the result is a `u32` regardless of the
    /// operand's type (`u8::ilog2` is `u32`), so it is built at the operand's
    /// width and zero-extended. Unlike a bit count it is *not* total: both panic
    /// on a non-positive argument (an operand `<= 0`, which for an unsigned type
    /// is `x == 0`), so the shape yields a [`Outcome::ValueOrPanic`] and the
    /// executor turns the failure predicate into a reachable-panic obligation --
    /// the same polarity as `iN::abs`'s overflow. `ilog2` exists on both
    /// signednesses; `ilog10` on both too.
    Ilog(LogKind),
    /// `iN::checked_ilog2`/`checked_ilog10`: the integer logarithm as an `Option`.
    ///
    /// The `Option` counterpart of [`Intrinsic::Ilog`]: `None` exactly where the
    /// plain call would panic (a non-positive argument), so the tag is the
    /// *negation* of the same failure predicate and no panic obligation is
    /// emitted. Its result is a `u32` whatever the operand's type, exactly as the
    /// plain form's is, so it is zero-extended to `result_w`. Exists on both
    /// signednesses.
    CheckedIlog(LogKind),
    /// `iN::next_multiple_of`: the smallest multiple of `b` that is `>= a`.
    ///
    /// A method that *panics*: on a zero divisor, and on an overflow (`u8::MAX`
    /// `next_multiple_of` `100` overflows and panics in a checked build). So it is
    /// a [`Outcome::ValueOrPanic`], and the executor reports both failures as one
    /// reachable-panic obligation. Unsigned-only -- the signed spelling is
    /// unstable on this toolchain -- so a signed receiver is refused rather than
    /// read. The value is `a + (b - a % b) % b`, which is `a` when `a % b == 0`.
    NextMultipleOf,
    /// `iN::checked_next_multiple_of`: the same value as
    /// [`Intrinsic::NextMultipleOf`], as an `Option`.
    ///
    /// The `Option` counterpart of the panicking plain method: `None` exactly
    /// where the plain call would panic (a zero divisor, or an overflow), so the
    /// tag is the *negation* of the same failure predicate and no panic obligation
    /// is emitted. Unsigned-only, like the plain method.
    CheckedNextMultipleOf,
    /// `iN::next_power_of_two`: the smallest power of two `>= x`.
    ///
    /// Unsigned-only (there is no such method on the signed types), and a
    /// *panicking* method: the result does not fit for `x > 2^(w-1)`, so
    /// `u8::MAX.next_power_of_two()` panics in a checked build and is `0` in a
    /// wrapping one. So it is a [`Outcome::ValueOrPanic`], and the failure
    /// predicate is exactly "the rounded value came out `0`" -- which is `false`
    /// at `x == 0` (the value is `1`, the one input where the wrap-around would
    /// otherwise look like a failure). The value is computed by the classic
    /// smear-and-add, which is total at `w` bits.
    NextPowerOfTwo,
    /// `iN::checked_next_power_of_two`: `Some(next_power_of_two)` where the plain
    /// method does not overflow, `None` where it does.
    ///
    /// The same value and the same condition as [`Intrinsic::NextPowerOfTwo`],
    /// packaged as an `Option` -- the `checked_*` counterpart, so a caller that
    /// guards on `is_some` proves its result is in range.
    CheckedNextPowerOfTwo,
    /// A `pow` in one of the four families: `wrapping_pow`, `saturating_pow`,
    /// `checked_pow` or `overflowing_pow`.
    ///
    /// Its *exponent* is a `u32` operand while its *base* has the method's own
    /// width, so unlike every other shape it reads two operands of different
    /// types. It also cannot be written as one `BinOp`: `pow` is a fold over the
    /// exponent's bits, so it is its own shape rather than a member of the
    /// `Wrapping`/`Saturating`/`Checked`/`Overflowing` operators. The family is
    /// carried for the same reason it is on `Unary`: the four disagree about the
    /// failure case, and `pow`'s failure is an *overflow*, not a zero divisor.
    Pow(Family),
    /// A mixed-signedness addition: `wrapping_add_signed`, `saturating_add_signed`,
    /// `checked_add_signed`, `overflowing_add_signed` and their `_unsigned`
    /// counterparts.
    ///
    /// Its two operands have *opposite* signedness -- `u8::wrapping_add_signed`
    /// adds an `i8` to a `u8` -- so it is its own shape rather than a `BinOp`,
    /// whose operands share a type. It is one variant and not two because the
    /// *value* is the same addition of two `w`-bit words either way: rustc
    /// reinterprets the operand of the opposite signedness and adds, which is one
    /// term whatever the direction. Only the failure predicate reads which side is
    /// signed, and that is already carried by the operand's sign -- the executor
    /// passes it as `signed` -- so the direction is not stored a second time here,
    /// where it could drift from the sign the model actually reads.
    MixedAdd(Family),
    /// A `bool`-valued predicate (`is_power_of_two`).
    ///
    /// Its *return type* is `bool`, not an integer, so unlike every other shape
    /// it produces a [`Pred`] rather than a [`Var`]. It is one bit by
    /// construction, so `result_w` is not read for it.
    Bool(BoolKind),
    /// `slice::len`: the number of elements, as a `usize`.
    ///
    /// A slice's length is a *symbolic input* the frontend already binds for the
    /// bounds checks (`PtrMetadata`), so the model is that same variable, not a
    /// fresh one -- otherwise `s.len()` in a contract and the body's `s.len()`
    /// would be two numbers. The executor reads it through `length_of`.
    SliceLen,
    /// `slice::is_empty`: `len == 0`, the same length variable compared to zero.
    ///
    /// The length is the one the *executor* holds, so the two shapes read the
    /// same number and `is_empty()` cannot disagree with `len() == 0`.
    SliceIsEmpty,
    /// `slice::first`: `Option<&T>` -- `Some(&s[0])` when the slice is non-empty,
    /// `None` otherwise.
    ///
    /// The element is the executor's own `s[0]` variable (the same one a
    /// `s[0]` read names), so the `Option`'s payload *is* that element rather than
    /// a fresh one. The length test is the executor's length variable compared to
    /// zero, so `first()` cannot disagree with `is_empty()`.
    SliceFirst,
    /// `slice::get`: `Option<&T>` -- `Some(&s[k])` when `k < len`, `None`
    /// otherwise.
    ///
    /// Unlike `first`, the index is an operand: `get(i)` is `Some(s[i])` under
    /// `i < len`, and the element is looked up by the index's *value*. A symbolic
    /// index on a slice has no finite domain, so the executor refuses it rather
    /// than reading an arbitrary element -- the same rule a `s[i]` subscript
    /// follows. A literal index (`get(0)`) is exact.
    SliceGet,
    /// `slice::last`: `Option<&T>` -- `Some(&s[len - 1])` when the slice is
    /// non-empty, `None` otherwise.
    ///
    /// The element is a *fresh* variable, not a named index. A slice's length is
    /// symbolic, so `s[len - 1]` names no index the store can pin; reading a fresh
    /// value is an *over*-approximation of the element, which is the sound
    /// direction -- a contract proved of every element holds of the last one, and a
    /// claim that is false of some element is refuted (the counterexample is
    /// permitted, not wrong, because a slice with that element can exist). An
    /// *array*'s length is a constant, so `a.last()` is the exact element `a[N-1]`
    /// and is modelled as that element rather than a fresh one.
    SliceLast,
    /// `IntoIterator::into_iter` / `slice::iter`: begin iterating a slice.
    ///
    /// `for x in xs` (with `xs: &[T]`) desugars to
    /// `<&[T] as IntoIterator>::into_iter(xs)` then `Iterator::next` on the
    /// resulting `std::slice::Iter`, so the model holds a *cursor* -- the base
    /// slice local and a position -- that `next` advances. The position is a
    /// concrete `u64`, so each iteration names the element at a constant index
    /// (`s[0]`, `s[1]`, ...), which is the same element variable a contract's
    /// `s[0]` names. A loop cut havocs the cursor (dropping it), so a `for` loop
    /// with an `invariant:` -- where the position would be symbolic -- refuses
    /// `next` rather than reading an arbitrary element.
    SliceIntoIter,
    /// `Iterator::next` on a `std::slice::Iter`: `Option<&T>` -- `Some(&s[pos])`
    /// when `pos < len`, `None` otherwise, advancing the cursor.
    ///
    /// The guard is the slice's own length variable, so `next` cannot disagree
    /// with `len`/`is_empty`/`first`. The element is the store's element at the
    /// concrete `pos`, recorded in `slice_elem_ref` so the loop body's
    /// `*_payload` read resolves to it.
    SliceNext,
    /// `Iterator::copied` on a slice/array cursor: the identity adapter.
    ///
    /// `xs.iter().copied()` wraps the cursor in a `Copied<Iter>` that yields `T`
    /// by value instead of `&T`. The model treats a reference as its referent, so
    /// the *cursor* is unchanged -- the adapter only carries it to the destination
    /// -- and `next` on the result reads the same element. The element type must be
    /// `Copy` for `.copied()` to compile, so nothing is skipped.
    SliceCopied,
    /// `Iterator::rev` on a cursor: a direction flag, carried like `copied`.
    SliceRev,
    /// `Iterator::skip(n)` on a cursor: advances the position by `n`.
    SliceSkip,
    /// `Iterator::step_by(n)` on a cursor: advances the position by `n` each step.
    SliceStepBy,
    /// `Iterator::take(n)` on a cursor: caps the effective end at `pos + n`.
    SliceTake,
    /// `Iterator::fold(init, f)` on a cursor: folds a modelled reducer closure.
    SliceFold,
    /// `Iterator::map(f)` on a cursor: a lazy element transform (closure).
    SliceMap,
    /// `Iterator::filter(f)` on a cursor: a lazy element predicate (closure).
    SliceFilter,
    /// `Iterator::all(f)` on a cursor: true iff the predicate holds for every element.
    SliceAll,
    /// `Iterator::any(f)` on a cursor: true iff the predicate holds for some element.
    SliceAny,
    /// `Iterator::count` on a slice/array cursor: `len - pos`.
    ///
    /// The cursor is a concrete position, so the remaining count is the length
    /// minus it, on the slice's own length variable -- the same one `len`/
    /// `is_empty`/`first` read. Exact even when the length is symbolic, because
    /// `pos <= len` always holds.
    SliceCount,
    /// `Iterator::sum::<T>` on a slice/array cursor: the sum of the remaining
    /// elements, `s[pos] + ... + s[len-1]`.
    ///
    /// The number of addends is the *length*, so this is modelled only when that
    /// length is a constant -- an array's type length, or a slice whose length the
    /// precondition pinned (`requires: xs.len() == N`). A symbolic length has no
    /// fixed number of addends to build a term from, so it is refused rather than
    /// summed over a wrong range. Each element is the store's element at that
    /// concrete index, so the sum is over the same variables a contract's `xs[k]`
    /// names.
    SliceSum,
    /// `Iterator::last` on a slice/array cursor: `Option<&T>` -- `Some` of the last
    /// remaining element when the cursor has not run out, `None` otherwise.
    ///
    /// An array's length is a constant, so the element is the exact `s[N-1]`; a
    /// slice's length is symbolic, so the element is a single fresh variable per
    /// slice (keyed by a sentinel), the same over-approximation `slice::last` uses.
    SliceIterLast,
    /// `Iterator::nth(k)` on a slice/array cursor: `Option<&T>` of the element `k`
    /// places past the cursor, advancing it.
    ///
    /// `k` must be a *constant*: a slice's length is symbolic, so a symbolic offset
    /// names no single index and reading "some element" would be a wrong value. The
    /// element is the store's element at `pos + k`, the same variable a contract's
    /// `s[pos + k]` names.
    SliceNth,
    /// `Iterator::max` / `Iterator::min` on a slice/array cursor: `Option<T>` /
    /// `Option<&T>` of the extreme remaining element.
    ///
    /// A fold of comparisons over the remaining elements, so (like `sum`) it needs
    /// a *constant* length. The payload is the extreme *value*; for a reference
    /// payload the element identity is a `Select` tree over the elements, so a
    /// deref reads the same value. A slice of symbolic length is refused.
    SliceExtreme(ExtremeKind),
    /// A method on a `Vec<T>`: `new`, `push` or `len`.
    ///
    /// A `Vec` has no bit-vector value (its fields -- a heap pointer, a length
    /// and a capacity -- are not printed by the dump), so the model is a
    /// *length* the executor holds per local, tracked exactly through the three
    /// calls the corpus uses. `new` sets it to `0`, `push` adds one, and `len`
    /// reads it. The element is not modelled, so any call whose result depends on
    /// the elements (`pop`, `get`, indexing, `is_empty` on a container whose
    /// length is not a length) is refused rather than guessed.
    ///
    /// The *path* is checked (see [`names_vec_impl`]) so a user type spelled
    /// `Vec` is refused, and the same-dump lookup answers a real body first.
    VecMethod(VecMethod),
    /// `String::{new, from, push_str, len, is_empty}`: the `String` *length* model.
    ///
    /// A `String` is a `Vec<u8>` underneath, and its fields are not printed by the
    /// dump, so only the length is tracked -- `new` is `0`, `push_str` adds the
    /// appended `&str`'s byte length, `from` is that length, and `len`/`is_empty`
    /// read it. A `&str`'s byte length is a *symbolic* input when it is an
    /// argument (the same variable `str::len` reads) and a constant when it is a
    /// literal (`const "ab"` is `2`). The bytes are not modelled, so a call whose
    /// result depends on the *contents* is refused. The path is checked (see
    /// [`names_string_impl`]) so a user type spelled `String` is refused, and the
    /// same-dump lookup answers a real body first.
    StringMethod(StringMethod),
    /// `Box::<T>::new`: the boxed-value model.
    ///
    /// A `Box<T>` is a pointer to a heap `T`, and the dump never prints the
    /// allocation, so the model tracks the *boxed value* the executor stored at
    /// construction and makes the pointer a nonzero token. The compiler's null
    /// check before the deref (`Ne(SIZE, 0) && Eq(ptr, 0)`) is then discharged, and
    /// `*b` reads the stored value. A `Box<T>`'s drop glue is `T`'s, so a
    /// `Box<u8>` is glue-free while a `Box<PanicOnDrop>` is not.
    BoxMethod(BoxMethod),
    /// `std::mem::drop::<T>(v)`: the explicit drop. A glue-free `T` has no
    /// observable destructor, so the call is a no-op; a `T` with drop glue the
    /// tool cannot run is refused (a no-op would hide a panicking destructor).
    /// Answered by the executor (see `mem_drop`), which holds the declared
    /// layouts the bare-name check needs.
    MemDrop,
    /// `iN::abs_diff`: the absolute difference of two operands, as the type.
    ///
    /// Its result is *unsigned* even on a signed type -- `i8::abs_diff(-128, 127)`
    /// is `255`, which is why the result is a `u8` and not an `i8` -- so the model
    /// widens the operands to the sign, subtracts the smaller from the larger, and
    /// narrows back. It exists on both signednesses; on an unsigned type it is a
    /// plain `|x - y|`, which is the same expression.
    AbsDiff,
    /// `iN::rotate_left`/`rotate_right`: a rotation by a `u32` amount.
    ///
    /// The amount is a `u32` beside a value of the method's own width, and `core`
    /// reduces it modulo the width (`u8::rotate_left(x, 8)` is `x`), so the model
    /// is a barrel shifter in each direction OR-ed together, with the amount read
    /// modulo the width. It exists on both signednesses and is total.
    Rotate(RotateKind),
    /// `iN::wrapping_shl`/`wrapping_shr`: a shift with the amount reduced modulo
    /// the width.
    ///
    /// Total, and the amount is a `u32` beside a value of the method's own width.
    /// `core` reduces it modulo the width (`1u8.wrapping_shl(8)` is `1`), so it is
    /// the *same* reduction a rotation does -- one `and`, no divider -- rather than
    /// the plain `<<`/`>>` (which panic past the width) or the engine's variable
    /// shift (which saturates to zero). `wrapping_shr` is *arithmetic* on a signed
    /// type (it fills from the sign bit, `-8i8.wrapping_shr(1)` is `-4`) and
    /// *logical* on an unsigned one, so the sign decides which. Exists on both
    /// signednesses.
    WrappingShift(ShiftKind),
    /// `iN::signum`: `-1`, `0` or `1` according to the sign of the operand.
    ///
    /// It exists only on the *signed* types (`u32::signum` is not a method), so a
    /// signed operand is the method's own meaning and an unsigned one is refused
    /// rather than read. Total, and the result has the operand's own type and
    /// width: `slt(x, 0) ? -1 : (sgt(x, 0) ? 1 : 0)`.
    Signum,
    /// `iN::div_euclid`: Euclidean division, the quotient `q` with `a == q*b + r`
    /// and `0 <= r < |b|`.
    ///
    /// A *total* value method: `iN::div_euclid` panics on a zero divisor and on
    /// `MIN / -1`, and both of those are what the plain `/` already reports -- the
    /// executor emits the same divide-by-zero and overflow obligations for a
    /// `div_euclid` call as for a `/`, from the operands, so the model only has to
    /// supply the *value*. Signed-only (the unsigned spelling is the plain `/`),
    /// and the value is the truncating quotient adjusted *away* from the remainder
    /// when the remainder is negative: `r = a % b; r >= 0 ? q : (b > 0 ? q - 1 : q
    /// + 1)`. The direction is the part that is easy to get backwards -- `-7`
    /// `div_euclid` `3` is `-3`, not `-2`.
    DivEuclid,
    /// `iN::rem_euclid`: Euclidean remainder, `0 <= r < |b|`.
    ///
    /// The companion of [`Self::DivEuclid`], with the same totality: the panics are
    /// a zero divisor and `MIN / -1`, both reported by the plain `/` obligations.
    /// The value is `r = a % b; r >= 0 ? r : r + |b|`.
    RemEuclid,
    /// `iN::div_ceil`: division rounding toward positive infinity.
    ///
    /// A *total* value method on the unsigned types (`u32::div_ceil`); on the
    /// signed types it is unstable and refused, so only an unsigned operand is
    /// read. The panics are the plain `/` ones (a zero divisor). The value is
    /// `q = a / b` rounded up when the remainder is nonzero: `r != 0 ? q + 1 : q`.
    DivCeil,
    /// `iN::midpoint`: the midpoint `(a + b) / 2`, rounded toward zero, computed
    /// *without* the overflow a plain `a + b` would have.
    ///
    /// A *total* value method on both signednesses (`u8::midpoint` is `(a + b) / 2`
    /// with the sum taken at one bit of headroom). The result rounds toward zero,
    /// not toward negative infinity: `(-5).midpoint(-2)` is `-3`, where the floor
    /// would be `-4`. The model never forms `a + b` at the operand width -- that is
    /// the whole point of the method -- so it is written as the classic
    /// `(a & b) + ((a ^ b) >> 1)` with the sign and rounding corrections a
    /// fixed-width machine needs: see [`midpoint`].
    Midpoint,
    /// `iN::reverse_bits`: the operand's bits in reverse order.
    ///
    /// Total, and exists on both signednesses; the result has the operand's type
    /// and width. The model is a shift-OR fold over the bits, so it is a plain
    /// bit permutation rather than a table.
    BitReverse,
    /// `iN::swap_bytes`: the operand's bytes in reverse order, with an odd trailing
    /// byte kept in place (a `u16` swaps its two bytes; a `u8` is unchanged).
    ///
    /// Total, both signednesses, and the model is a byte-level rotation by half the
    /// width -- which is why it reuses [`rotate`]: the bytes reverse, so each byte
    /// travels half the *width*, i.e. `w/2` bits (a `u16` rotates by `8`, a `u32`
    /// by `16`).
    ByteSwap,
    /// `iN::to_be`/`to_le` and the associated `iN::from_be`/`iN::from_le`: a
    /// byte-order conversion.
    ///
    /// `to_be` on a little-endian target is `swap_bytes`, and on a big-endian one
    /// it is the identity; `to_le` is the reverse. The *target* endianness is not
    /// something the dump states, so the model reads it from the compilation and
    /// applies the matching of the two. `from_be`/`from_le` are the involutions of
    /// `to_be`/`to_le` on the same target -- a conversion *from* a byte order is
    /// the same permutation as a conversion *to* it -- so one model serves both.
    /// Total, both signednesses. The `_bytes` forms are not modelled (they return
    /// an array, not an integer).
    ByteOrder(ByteOrderKind),
    /// `iN::to_ascii_uppercase`/`to_ascii_lowercase`: the ASCII case of a `u8`.
    ///
    /// Total, `u8`-only: `b'a'..=b'z'` becomes `b'A'..=b'Z'` (and the reverse),
    /// every other byte unchanged. The model is one `ite` over the range, so the
    /// two cannot disagree about the boundaries.
    AsciiCase(AsciiCaseKind),
    /// `Ord::min` or `Ord::max`: the smaller or larger of two operands of one
    /// type.
    ///
    /// Unlike every other shape this is a *trait* method, so its dump spelling is
    /// `<u8 as Ord>::min` rather than a `core::num::<impl …>` path. The executor
    /// therefore lets a same-dump body win and consults this model only as a
    /// fallback, so a local trait method of the same shape is inlined rather than
    /// modelled. It is total and reads the sign to pick the ordering, so both
    /// signednesses are modelled.
    MinMax(MinMaxKind),
    /// `PartialEq::eq`/`ne` and `PartialOrd::lt`/`le`/`gt`/`ge`: the six
    /// comparison operators in their *trait-method* spelling.
    ///
    /// Like [`Intrinsic::MinMax`] this is a trait method, so the dump spells a call
    /// `<u8 as PartialEq>::eq` or `<u8 as PartialOrd>::lt` rather than a
    /// `core::num::<impl …>` path, and the model is a fallback behind the same-dump
    /// lookup. The method is the trait spelling of `<`/`<=`/`==`/`!=`/`>`/`>=`, so
    /// the value is one comparison at the operands' common width and sign; the
    /// result is a `bool`, exactly as an `Eq`/`Ult` term would be. Both operands
    /// take `&self`, so the executor follows the reference as it does for the
    /// `is_ascii_*` receivers.
    Cmp(PartialCmpKind),
    /// `Ord::cmp`: the three-way ordering, returning `core::cmp::Ordering`.
    ///
    /// The sibling of [`Intrinsic::MinMax`] and the same trait-method shape: the
    /// dump spells a call `<u8 as Ord>::cmp`, naming the trait rather than a
    /// `core::num::<impl …>` path, so the model is a fallback behind the same-dump
    /// lookup. Unlike every other modelled shape the result is a *three-variant
    /// enum* whose tag is a signed `i8` discriminant (`Less` = -1, `Equal` = 0,
    /// `Greater` = 1), so the executor writes the discriminant/payload pair rather
    /// than a single value. `eval` returns `None` for it.
    OrdCmp,
    /// A widening integer conversion: `From::from` or `Into::into`.
    ///
    /// Like [`Intrinsic::MinMax`] this is a *trait* method, so the dump spells a
    /// call `<u16 as From<u8>>::from` (or `<u8 as Into<u16>>::into`) rather than a
    /// `core::num::<impl …>` path, and the model is a fallback behind the same-dump
    /// lookup. Unlike every other shape the two operand *types* differ -- that is
    /// the whole content of the call -- so the source and destination signednesses
    /// are carried explicitly. Only a strictly *widening* conversion is modelled;
    /// see [`Conversion`].
    Conversion(Conversion),
    /// The inherent `abs` on a signed integer: `i32::abs`.
    ///
    /// It is its own shape rather than a member of the four families because its
    /// failure is a **panic**, not a value: `i32::MIN.abs()` overflows, and there
    /// is no `wrapping_abs`-style spelling of the plain call to fall back on. So
    /// unlike every other unary shape the model yields a
    /// [`Outcome::ValueOrPanic`], and the executor turns the failure predicate
    /// into a reachable-panic obligation -- the same polarity as a rustc-inserted
    /// `assert`. `abs` exists only on the signed types, so a signed operand is the
    /// method's own meaning and an unsigned one is not this method at all.
    Abs,
    /// The inherent `unsigned_abs` on a signed integer: `i32::unsigned_abs`.
    ///
    /// Its value is the same magnitude `abs` computes, read as the *unsigned*
    /// type (`i8::unsigned_abs(-128)` is `128u8`). The model is therefore the same
    /// `0 - x`/`x` `ite` the families' `abs` uses, and it needs no failure
    /// predicate: at `MIN` the truncating `0 - x` yields the correct magnitude
    /// (`0 - 0x80 == 0x80 == 128`), which is exactly the bit pattern the *signed*
    /// `abs` cannot represent -- so `unsigned_abs` is total where `abs` panics.
    /// Signed-only, like `abs`.
    UnsignedAbs,
    /// `iN::cast_unsigned` / `uN::cast_signed`: reinterpret the same `w` bits at
    /// the opposite signedness.
    ///
    /// The *value* is the operand unchanged -- a cast between same-width
    /// signednesses is a re-interpretation, not a conversion -- so the model
    /// carries only the resulting *type*, which is what a later comparison or
    /// division reads. It is the one shape whose result signedness is the
    /// *opposite* of the operand's, so it cannot be folded into the "result has
    /// the operand's sign" rule the rest of `eval` follows. Total, and the same
    /// width as the operand (`i32::cast_unsigned` is `u32`).
    SignednessCast,
    /// The inherent `pow`: `a.pow(b)`.
    ///
    /// Like [`Intrinsic::Abs`] its failure is a **panic** (`assert!` on overflow),
    /// not a value, and there is no family-prefixed spelling of the plain call to
    /// fall back on -- the four families' `wrapping_pow`/`checked_pow`/… are their
    /// own `Intrinsic::Pow` shapes. So it yields a [`Outcome::ValueOrPanic`], and
    /// the executor turns the failure predicate into a reachable-panic obligation,
    /// the same polarity as the families' `pow` (which the plain call's debug
    /// `assert!` mirrors). Total on both signednesses.
    PowPanic,
    /// The inherent `Ord::clamp`: `x.clamp(lo, hi)`.
    ///
    /// Three operands, so it does not fit `eval`'s two-operand signature and is
    /// evaluated by [`clamp`] instead. Like [`Intrinsic::Abs`] its failure is a
    /// **panic** -- `assert!(lo <= hi)`, the only panic in `core`'s body, since
    /// clamping an out-of-range `x` is the method's whole purpose -- so it yields
    /// a [`Outcome::ValueOrPanic`]. The dump spells it as the *trait* method
    /// `<u32 as Ord>::clamp`, so it is admitted by name like
    /// [`Intrinsic::MinMax`] and the same-dump lookup still answers a local trait
    /// first.
    Clamp,
    /// A standard-library enum method: `Option`'s `unwrap`, `unwrap_or`,
    /// `expect`, `is_some`, `is_none`, and `Result`'s `is_ok`, `is_err`,
    /// `unwrap`, `unwrap_or`.
    ///
    /// These read the receiver's *enum* state rather than a bit-vector operand, so
    /// they are answered by the executor from its discriminant/payload stores and
    /// `eval` returns `None` for them. They are modelled only on the standard
    /// library's `Option`/`Result` (see [`names_option_impl`] and
    /// [`names_result_impl`]); a same-dump body always wins the lookup first.
    OptionMethod(OptionMethod),
    /// A `for`-loop range: the `RangeInclusive`/`Range` shapes and the
    /// `IntoIterator`/`Iterator` methods the desugaring calls on them.
    ///
    /// These are the first modelled methods whose receiver is a *struct* rather
    /// than an integer, an enum or a slice, so they are answered by the executor
    /// from its field store: the `start`/`end`/`exhausted` words a `new` wrote and
    /// a `next` advances. `eval` returns `None` for all of them. The struct is the
    /// standard library's own, so the *type path* is checked (see [`names_range`]);
    /// a same-dump body always wins the lookup first.
    Range(RangeMethod),
    /// `Try::branch`, the `?` operator's first call.
    ///
    /// `expr?` lowers to `<T as Try>::branch(expr)` producing a
    /// `ControlFlow<Residual, T>`, whose `Continue` arm carries the success value
    /// and whose `Break` arm carries the residual (the error, wrapped). The
    /// executor answers it from the receiver's enum state and writes the
    /// `ControlFlow`'s tag and both payloads, so the `switchInt` on
    /// `discriminant(_)` and the `(_ as Continue).0` / `(_ as Break).0` downcasts
    /// that follow decide. Like [`Intrinsic::MinMax`] this is a *trait* method
    /// (`<Result<u8, u8> as Try>::branch`), so the model is a fallback behind the
    /// same-dump lookup. `eval` returns `None` for it.
    TryBranch,
    /// `FromResidual::from_residual`, the `?` operator's second call.
    ///
    /// On the `Break` arm `from_residual` converts the residual back into the
    /// function's return enum (`Result::Err(e)` / `Option::None`). It is the
    /// mirror of [`Intrinsic::TryBranch`]: the residual's failure tag and payload
    /// become the result enum's. `eval` returns `None` for it.
    FromResidual,
}

/// A method on a `Vec<T>`.
///
/// The model is a *length* the executor tracks per local, not the elements: the
/// dump prints a `Vec` as an opaque `std::vec::Vec<T>` local with no fields, so
/// there is nothing else to read. `new` and `push` are the only writers and `len`
/// the only reader, which is exactly the surface `make` uses. A method whose
/// result depends on the *elements* (indexing, `pop`, `get`, `first`) is not in
/// this set and stays unmodelled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VecMethod {
    /// `Vec::new()` -> an empty vector, length `0`.
    New,
    /// `Vec::push(&mut self, value)` -> appends one element, length `+ 1`.
    Push,
    /// `Vec::len(&self) -> usize` -> the current length.
    Len,
    /// `Vec::is_empty(&self) -> bool` -> the length is zero.
    IsEmpty,
    /// `Vec::pop(&mut self) -> Option<T>` -> the length decreases by one when it
    /// is non-zero, and the element at the old `len - 1` is the payload when the
    /// length is a constant the model can pin.
    Pop,
    /// `Vec::clear(&mut self)` -> an empty vector, length `0`. Total (no panic),
    /// so it is a plain length reset; the elements become unreachable, which the
    /// bounds check already enforces.
    Clear,
    /// `<Vec<T> as Index<usize>>::index(&self, i) -> &T`, the call `v[i]` lowers
    /// to. The element is the store's own `i`-th variable, and the result is a
    /// *reference* to it, recorded in `slice_elem_ref` so a later `*` reads the
    /// element rather than the reference local. A constant index is exact; a
    /// symbolic one is refused (the store has no chain for a `Vec`).
    Index,
    /// `<Vec<T> as Deref>::deref(&self) -> &[T]`, which `v.first()`/`v.get(k)`/
    /// `v.len()` (when not the inherent method) go through. The destination is the
    /// same `indexed` store as the vector -- a *copy* of it, sharing the element
    /// variables that exist at the point of the deref, so `v.first()` and `v[0]`
    /// name one element.
    Deref,
    /// `Vec::as_slice(&self) -> &[T]`, the explicit spelling of [`Self::Deref`].
    AsSlice,
}

/// A method on a `String`, modelled by its *length* only.
///
/// A `String` is a `Vec<u8>` underneath and its fields are not printed, so the
/// model tracks the length exactly as [`VecMethod`] does: `new` is `0`,
/// `push_str` adds the appended `&str`'s byte length, `from` is that length, and
/// `len`/`is_empty` read it. The bytes are not modelled, so a method whose result
/// depends on the contents is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StringMethod {
    /// `String::new()` -> an empty string, length `0`.
    New,
    /// `String::from(&str)` (spelled `<String as From<&str>>::from`) -> a string
    /// whose length is the source's byte length.
    From,
    /// `String::push_str(&mut self, &str)` -> the length grows by the appended
    /// slice's byte length.
    PushStr,
    /// `String::len(&self) -> usize` -> the tracked length.
    Len,
    /// `String::is_empty(&self) -> bool` -> the length is zero.
    IsEmpty,
    /// `String::clear(&mut self)` -> an empty string, length `0`. Total (no panic).
    Clear,
}

/// The one `Box` method modelled: `Box::new`.
///
/// A `Box<T>` is a pointer to a heap `T`; the dump never prints the allocation, so
/// the model tracks the *boxed value* the executor stored at construction and makes
/// the pointer a nonzero token (so the null check `Ne(SIZE, 0) && Eq(ptr, 0)` the
/// compiler inserts before the deref is discharged). The deref `*b` then reads the
/// stored value. `T`'s own drop glue is honoured by `drop_is_noop`, so a `Box<T>`
/// is glue-free exactly when `T` is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoxMethod {
    /// `Box::<T>::new(v)` -> a box holding `v`.
    New,
}

/// Which extreme `Iterator::max`/`Iterator::min` computes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExtremeKind {
    /// `Iterator::max`: the greatest remaining element.
    Max,
    /// `Iterator::min`: the least remaining element.
    Min,
}

/// A method on a `for`-loop range.
///
/// The `for` desugaring lowers to a fixed set of calls, and this is exactly that
/// set: `RangeInclusive::new` / `Range::new` construct, `into_iter` is the
/// identity the desugaring wraps, and `next` yields the next element or `None`.
/// Modelling them makes the commonest loop in Rust reachable through the existing
/// loop machinery (an `invariant:` decides it; without one it is unwound like any
/// other loop).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RangeMethod {
    /// `RangeInclusive::new(start, end)` -> `RangeInclusive { start, end, exhausted: false }`.
    /// `Range::new(start, end)` -> `Range { start, end }`.
    New,
    /// `IntoIterator::into_iter(range)` -> the range itself. The desugaring calls
    /// this once before the loop; it copies the range and returns it unchanged.
    IntoIter,
    /// `Iterator::next(&mut range) -> Option<Idx>`.
    ///
    /// The exclusive `Range` yields `start` while `start < end` and then `None`.
    /// The inclusive `RangeInclusive` yields `start` while it is not exhausted and
    /// then `None`, marking itself exhausted once `start` reaches the end -- see
    /// [`RangeMethod::Next`]'s evaluator for the exact predicate, which has to
    /// reproduce `core`'s `forward_overflowing` at the type's boundary.
    Next,
}

/// Which family of a `core::num` method name a call belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Family {
    /// `wrapping_*`: the result modulo `2^w`.
    Wrapping,
    /// `saturating_*`: the result clamped to the type's range.
    Saturating,
    /// `checked_*`: `Option<T>`.
    Checked,
    /// `overflowing_*`: `(T, bool)`.
    Overflowing,
}

/// A unary operator that each family defines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    /// Negation: `-x`.
    Neg,
    /// Absolute value: `|x|`.
    Abs,
}

/// A `bool`-valued predicate: a `core::num` method that answers a truth value
/// rather than a number.
///
/// These are the methods whose *return type* is `bool`, so unlike every other
/// shape the model produces a [`Pred`] rather than a [`Var`] and the executor
/// writes it with [`Env::set`] as a `Val::Bool`. The return width is one bit by
/// construction, which is why no `result_w` is read for them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoolKind {
    /// `is_power_of_two`: true exactly for `1 << k`, `k < w`.
    ///
    /// A *total* predicate, and unsigned-only: `is_power_of_two` is not a method
    /// on the signed types, so a dump that calls it is unsigned or is not a real
    /// dump. `0` is not a power of two (the zero bit pattern is `0` clear bits,
    /// not one), and the type's width is the highest exponent it can hold, so a
    /// signed reading would be wrong in both directions -- see [`is_modelled`].
    PowerOfTwo,
    /// The ASCII class tests on `u8`: `is_ascii_digit`, `is_ascii_alphabetic`,
    /// `is_ascii_alphanumeric`, `is_ascii_uppercase`, `is_ascii_lowercase`,
    /// `is_ascii_hexdigit`, `is_ascii_whitespace`, `is_ascii_punctuation`,
    /// `is_ascii_control` and `is_ascii`.
    ///
    /// `core` defines every one of these as a range test on the byte, so the model
    /// is one or more comparisons rather than a table: `is_ascii_digit` is
    /// `b >= b'0' && b <= b'9'`, `is_ascii` is `b < 128`, and so on. They are
    /// unsigned-only and exist only on `u8` -- `core` has no `is_ascii_digit` on
    /// `u32` -- so a signed or wider receiver is not this method.
    Ascii(AsciiKind),
    /// `is_negative`: the value is below zero, which is the top bit set on a
    /// signed type. The model is `slt(x, 0)`, and it exists only on the signed
    /// types, so an unsigned receiver is refused rather than read (the top bit of
    /// a `u8` is not a sign).
    Negative,
    /// `is_positive`: the value is above zero. The model is `sgt(x, 0)`, on the
    /// signed types only for the same reason as [`Self::Negative`].
    Positive,
    /// `is_multiple_of`: true exactly when `b != 0 && a % b == 0`.
    ///
    /// The `b != 0` half is what makes it total: `core` defines `is_multiple_of(0)`
    /// as `a == 0` (so `0.is_multiple_of(0)` is `true` and `5.is_multiple_of(0)` is
    /// `false`), which is the same predicate `a % b == 0 && b != 0 || a == 0`. It
    /// exists only on the *unsigned* types -- `i32::is_multiple_of` does not exist
    /// on this toolchain -- so a signed receiver is refused rather than read, and
    /// the model is `b != 0 && urem(a, b) == 0 || a == 0`.
    MultipleOf,
}

/// The ASCII class a `u8` byte belongs to, for [`BoolKind::Ascii`].
///
/// Each variant is one `core` method, and the model is the method's own range
/// test, so the two cannot disagree about the boundaries. A byte is a `u8`, so
/// every comparison here is unsigned and the constants are the ASCII code points
/// spelled as their character literals.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AsciiKind {
    /// `is_ascii_digit`: `b'0'..=b'9'`.
    Digit,
    /// `is_ascii_alphabetic`: `b'a'..=b'z'` or `b'A'..=b'Z'`.
    Alphabetic,
    /// `is_ascii_alphanumeric`: digit or alphabetic.
    Alphanumeric,
    /// `is_ascii_uppercase`: `b'A'..=b'Z'`.
    Uppercase,
    /// `is_ascii_lowercase`: `b'a'..=b'z'`.
    Lowercase,
    /// `is_ascii_hexdigit`: digit, `b'A'..=b'F'` or `b'a'..=b'f'`.
    HexDigit,
    /// `is_ascii_whitespace`: space, tab, newline, form feed or carriage return.
    Whitespace,
    /// `is_ascii_punctuation`: the printable non-alphanumeric, non-space ASCII.
    Punctuation,
    /// `is_ascii_control`: the C0 controls and DEL, `0..=0x1f` or `0x7f`.
    Control,
    /// `is_ascii`: `b < 128`.
    Ascii,
}

/// `Ord::min` and `Ord::max`: the smaller or larger of two values of one type.
///
/// Unlike every other shape these are *trait* methods, not inherent ones, so the
/// dump spells a call `<u8 as Ord>::min` -- the `Ord` trait itself, with no
/// `core::num::<impl …>` path. That is why the model is a *fallback*: the executor
/// resolves a same-dump body first and reaches the model only when none claims the
/// name, so a local trait method of the same shape is inlined rather than
/// modelled. The trait path must also be the standard library's `Ord`, which is
/// what keeps a differently-qualified local trait out (see [`names_ord_trait`]).
/// The model itself is total and reads the sign to pick the comparison: `min`/`max`
/// are the same two-operand ite either way, only the ordering predicate differs, so
/// both signednesses are modelled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MinMaxKind {
    /// The smaller of the two operands: `a <= b ? a : b`.
    Min,
    /// The larger of the two operands: `a >= b ? a : b`.
    Max,
}

/// `PartialEq` and `PartialOrd`: the six comparison operators as trait methods.
///
/// `x.eq(&y)`, `x.lt(&y)`, `x.ge(&y)` and the rest are the method spellings of
/// `==`, `<`, `>=` and the rest, so the model is the same comparison the operators
/// build. Both methods are *trait* methods, so the dump spells the call
/// `<u8 as PartialEq>::eq` -- the trait, with no `core::num::<impl …>` path -- which
/// is why the model is a fallback behind the same-dump lookup, exactly as
/// [`Intrinsic::MinMax`] is. The trait path must be the standard library's (see
/// [`names_cmp_trait`]), so a module-qualified local `m::PartialOrd` is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PartialCmpKind {
    /// `PartialEq::eq`: `a == b`.
    Eq,
    /// `PartialEq::ne`: `a != b`.
    Ne,
    /// `PartialOrd::lt`: `a < b`.
    Lt,
    /// `PartialOrd::le`: `a <= b`.
    Le,
    /// `PartialOrd::gt`: `a > b`.
    Gt,
    /// `PartialOrd::ge`: `a >= b`.
    Ge,
}

/// A byte-order conversion: `to_be` or `to_le`.
///
/// `core` has no `to_ne` *value* method (only `to_ne_bytes`), so there are two
/// variants, not three. Both depend on the *target's* endianness, which the dump
/// does not state; the model reads it from the compilation
/// (`cfg!(target_endian)`) so a big-endian target gets the identity for `to_be`
/// and the swap for `to_le`, and a little-endian target the reverse.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByteOrderKind {
    /// `to_be`: big-endian byte order.
    Be,
    /// `to_le`: little-endian byte order.
    Le,
}

/// `to_ascii_uppercase`/`to_ascii_lowercase` on a `u8`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AsciiCaseKind {
    /// `to_ascii_uppercase`: `b'a'..=b'z'` -> the matching uppercase letter.
    Upper,
    /// `to_ascii_lowercase`: `b'A'..=b'Z'` -> the matching lowercase letter.
    Lower,
}

/// A standard-library enum method the model knows: `Option`'s `unwrap`,
/// `unwrap_or`, `expect`, `is_some`, `is_none`, and `Result`'s `is_ok`, `is_err`,
/// `unwrap`, `unwrap_or`.
///
/// Unlike every other modelled shape these read the receiver's *enum* state -- the
/// tag and the payload -- rather than a bit-vector operand, so the model is not a
/// function of a value but a reader of the environment's discriminant/payload
/// stores. The executor is where they are answered (see `enum_method`), because
/// only it holds those stores; `eval` has no operand to compute them from and
/// returns `None` for them the way it does for `slice::len`.
///
/// The receiver is `self` for `unwrap`/`unwrap_or` and `&self` for the predicates,
/// so the dump prints `_0 = Option::<u32>::unwrap(move _3)` for the first group
/// and `_2 = &_1; _0 = Option::<u8>::is_some(move _2)` for the second. The
/// executor follows the reference, so both spellings reach the same enum local.
///
/// The variant a method reads is carried *in the method* rather than looked up per
/// enum: for `Option` the payload is on `Some` (tag [`SOME_TAG`]) and `is_some` is
/// that tag; for `Result` the payload is on `Ok` (tag 0) and `is_ok` is that tag.
/// One executor arm answers both families, because the two are the same shape with
/// the payload on the other discriminant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptionMethod {
    /// `unwrap_or(default)`: the payload on the success variant, the default on
    /// the other. Total.
    UnwrapOr,
    /// `unwrap_or_default()`: the payload on the success variant, `T::default()`
    /// on the other. Total. The default is the *scalar* zero of the payload's own
    /// width, which is what `Default` gives for every integer and `bool`; a
    /// payload with no bit width (a struct) is refused rather than guessed.
    UnwrapOrDefault,
    /// `unwrap()`: the payload, and a **panic** on the failure variant. The one
    /// shape here whose failure is a panic, so it yields a reachable-panic
    /// obligation rather than a plain value.
    Unwrap,
    /// `expect(msg)`: the payload, and a **panic** on the failure variant with the
    /// given message. Identical to [`OptionMethod::Unwrap`] except that the message
    /// is carried rather than fixed, so the two share one model and differ only in
    /// the panic text.
    Expect,
    /// `is_some()` / `is_ok()`: the tag equals the *success* discriminant
    /// ([`SOME_TAG`] for `Option`, `0` for `Result`).
    IsSuccess,
    /// `is_none()` / `is_err()`: the tag equals the *failure* discriminant
    /// (`0` for `Option`, `1` for `Result`). `core` defines it as `!is_success()`,
    /// and the model tests the tag against the failure constant so the two cannot
    /// disagree.
    IsFailure,
    /// `Option::ok_or(err)`: `Ok(payload)` on `Some`, `Err(err)` on `None`. Total
    /// for a scalar payload and a scalar error. The error argument is moved into
    /// the result on the `None` path and dropped on the `Some` path, so its
    /// destructor is the reason this is not unconditionally total (see the
    /// executor's glue check).
    OkOr,
    /// `Result::ok()`: `Some(payload)` on `Ok`, `None` on `Err`. The `Err` payload
    /// is dropped, so its destructor is the glue the executor checks.
    Ok,
    /// `Result::err()`: `Some(payload)` on `Err`, `None` on `Ok`. The `Ok` payload
    /// is dropped, so its destructor is the glue the executor checks.
    Err,
    /// `Option::or(other)`: the receiver on `Some`, `other` on `None`. Total. The
    /// *value* is one `ite` on the tag; both payloads are carried, so no path is
    /// lost.
    Or,
    /// `Option::and(other)`: `other` on `Some`, the receiver (`None`) on `None`.
    /// Total, and the mirror of [`OptionMethod::Or`].
    And,
    /// `Option<&T>::copied()` / `Option<&T>::cloned()`: the value the payload
    /// reference addresses, with the tag unchanged.
    ///
    /// The model stores a `&T` payload as the *value* it addresses (the
    /// single-owner reading every reference in this frontend takes), so the
    /// result's payload is the receiver's -- `v.first().copied()` and
    /// `*v.first().unwrap()` name one word. Only the tag passes through
    /// unchanged, and the element identity is dropped, because the result is a
    /// value rather than a reference, so a later `*` on it is not modelled.
    /// `copied` and `cloned` are the same shape (`Copy` and `Clone` both copy the
    /// referent), so one variant serves both.
    Copied,
}

/// A widening integer conversion: `u16::from(x)` where `x: u8`, `x.into()`.
///
/// The two operand types differ -- that is what the call *is* -- so unlike every
/// other shape the model reads two widths and two signednesses. The value is the
/// source widened to the destination's width, and the *source's* signedness picks
/// the extension: a signed source sign-extends (`-1i8` to `i16` is `-1`), an
/// unsigned one zero-fills (`255u8` to `u16` is `255`). The destination's
/// signedness only labels the result.
///
/// # Why only a *widening* conversion is modelled
///
/// `core` implements `From` for the integer types only where the source fits
/// entirely in the destination, and never across signedness: `u16::from(u8)`,
/// `i16::from(i8)` and `i16::from(u8)` exist, while `u16::from(i8)` and
/// `i8::from(u8)` do not (they would not be total, so `core` has no such `impl`).
/// So a real `<D as From<S>>::from` call with `S` and `D` both integer is
/// *necessarily* a widening or a same-width call, and both are exactly a zero- or
/// sign-extension of the source's `w` bits to the destination's width (a same-width
/// extension leaves the value unchanged, which is `core`'s reflexive `impl<T>
/// From<T> for T`). A model that saw only a *narrowing* call would have to guess at
/// a truncation `core` never performs; [`eval`] refuses those by name, and the
/// executor refuses a call whose types it cannot read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Conversion {
    /// `From::from`: `<D as From<S>>::from(x)`.
    From,
    /// `Into::into`: `<S as Into<D>>::into(x)`.
    Into,
}

/// The source and destination types of a conversion call, read from its name.
///
/// A conversion's two types are both in the name, and reading them there is what
/// keeps the model independent of how the executor happens to have typed the
/// argument: `From`'s spelling is `<DEST as From<SRC>>::from`, so the *self* type
/// is the destination and the type parameter is the source, while `Into`'s is
/// `<SRC as Into<DEST>>::into`, where they are the other way round. A name whose
/// self type or parameter does not parse as an integer is refused by the caller,
/// which reads the widths with [`int_width`] and requires the destination to be at
/// least as wide as the source -- a real integer `From` is always a widening.
pub fn conversion_types(name: &str, kind: Conversion) -> Option<(Ty, Ty)> {
    let (self_part, after_as) = name.rsplit_once(" as ")?;
    let self_ty = Ty::parse(self_part.trim_start_matches('<'));
    let open = after_as.find('<')?;
    let close = after_as.find(">::")?;
    if close <= open {
        return None;
    }
    // `after_as` is `TRAIT<PARAM>>::method`, so the slice up to `>::` carries the
    // trait's own closing `>`. An integer type never contains `>`, so dropping a
    // trailing one is exactly the type parameter and not a nested generic.
    let param = after_as[open + 1..close].trim_end_matches('>');
    let param_ty = Ty::parse(param);
    Some(match kind {
        Conversion::From => (param_ty, self_ty),
        Conversion::Into => (self_ty, param_ty),
    })
}

/// A bit count.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BitKind {
    /// The number of set bits: `count_ones`.
    Ones,
    /// The number of high zero bits, before the highest set bit: `leading_zeros`.
    LeadingZeros,
    /// The number of low zero bits, before the lowest set bit: `trailing_zeros`.
    TrailingZeros,
    /// The number of clear bits: `count_zeros`.
    ///
    /// `core` defines it as `count_ones(!x)`, and the model computes it that way
    /// rather than by a second summation, so the two cannot disagree.
    CountZeros,
    /// The number of high set bits, before the highest clear bit: `leading_ones`.
    ///
    /// `core` defines it as `leading_zeros(!x)`.
    LeadingOnes,
    /// The number of low set bits, before the lowest clear bit: `trailing_ones`.
    ///
    /// `core` defines it as `trailing_zeros(!x)`.
    TrailingOnes,
}

/// An integer logarithm: `ilog2` or `ilog10`.
///
/// Distinct from [`BitKind`] because a log is not a bit *count*: it is not a sum
/// over the operand's bits, and unlike a count it *panics* on a non-positive
/// argument. Keeping it a separate enum is what stops a log from being answered
/// by the count path, which is total.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LogKind {
    /// `ilog2`: the index of the highest set bit, `w - 1 - leading_zeros(x)` for
    /// `x > 0`.
    Ilog2,
    /// `ilog10`: the largest `k` with `10^k <= x`.
    Ilog10,
}

/// Which way a rotation turns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RotateKind {
    /// Bits move toward the high end; the top bits wrap to the bottom.
    Left,
    /// Bits move toward the low end; the bottom bits wrap to the top.
    Right,
}

/// Which way a `wrapping_shl`/`wrapping_shr` shifts.
///
/// The direction is the whole content for `shr`, whose fill depends on the
/// receiver's signedness (arithmetic for a signed type, logical for an unsigned
/// one); `shl` fills with zeros either way.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShiftKind {
    /// `wrapping_shl`: bits move toward the high end, zeros shift in.
    Left,
    /// `wrapping_shr`: bits move toward the low end; the fill follows the sign.
    Right,
}

impl Intrinsic {
    /// True for the shapes that take one operand and no operator.
    ///
    /// `eval` and the executor both branch on this: a unary call has no second
    /// argument to read, so the two-operand path must not be entered for it.
    pub fn is_unary(self) -> bool {
        matches!(
            self,
            Intrinsic::Unary(..)
                | Intrinsic::Bits(_)
                | Intrinsic::Ilog(_)
                | Intrinsic::CheckedIlog(_)
                | Intrinsic::Bool(
                    BoolKind::PowerOfTwo
                        | BoolKind::Ascii(_)
                        | BoolKind::Negative
                        | BoolKind::Positive
                )
                | Intrinsic::Abs
                | Intrinsic::UnsignedAbs
                | Intrinsic::SignednessCast
                | Intrinsic::Signum
                | Intrinsic::NextPowerOfTwo
                | Intrinsic::CheckedNextPowerOfTwo
                | Intrinsic::BitReverse
                | Intrinsic::ByteSwap
                | Intrinsic::ByteOrder(_)
                | Intrinsic::AsciiCase(_)
                | Intrinsic::OptionMethod(
                    OptionMethod::Unwrap
                        | OptionMethod::Expect
                        | OptionMethod::IsSuccess
                        | OptionMethod::IsFailure
                )
        )
    }
}

/// What a modelled call produced.
#[derive(Clone, Copy, Debug)]
pub enum Outcome {
    /// A plain value, written to the destination local.
    Value(Var),
    /// An `Option`. The tag is a *term*, not a constant: it is `1` where the
    /// operation is defined and `0` where it is not, so the `switchInt` that
    /// consumes it takes the right arm on each path. The payload is the
    /// operation's result, and it is only ever read on a path whose condition
    /// already forces the tag to `Some` -- rustc emits the downcast projection
    /// only inside that arm, which is what makes an ungated payload sound.
    Option { tag: Var, payload: Var },
    /// A `(T, bool)` tuple: the wrapped value and the overflow flag, for the
    /// `overflowing_*` family. Field 0 is the value and field 1 is the flag,
    /// which is the order rustc's own `(result, overflowed)` tuple uses.
    ///
    /// Unlike the `Option` tag, the flag is written as a `bool` and not as a
    /// word: nothing compares it to a variant discriminant, so it is read by a
    /// `bool` consumer (`assert(!flag)`, or a `ret.1` in a contract).
    Tuple { value: Var, overflowed: Pred },
    /// A `bool`: the whole result of a predicate method (`is_power_of_two`).
    ///
    /// The destination local's type is `bool`, so the value is a `Pred` and not a
    /// `Var` -- writing a one-bit word into a `bool` local would leave the local
    /// readable only as a word, and the `if` that consumes it reads a predicate.
    Bool(Pred),
    /// A value plus a *reachable-panic* predicate: the shape for a method whose
    /// failure is a panic rather than a value (`iN::abs` at `MIN`, `Ord::clamp`
    /// with `lo > hi`).
    ///
    /// This is deliberately not the `Tuple` shape: a `Tuple` is the
    /// `overflowing_*` return, where the flag is a `bool` the program *reads*.
    /// Here the predicate is not part of any value -- it is the condition under
    /// which the call panics -- so the executor turns it into an obligation of
    /// the same polarity as a rustc-inserted `assert`: the call is safe exactly
    /// where `path ∧ fails` is unsatisfiable. Nothing assumes the predicate on
    /// the fall-through path; the panic is *checked* separately, and the result
    /// value is written unconditionally because a path where the predicate holds
    /// is already reported as a failure.
    ValueOrPanic {
        /// The value the call yields when it does not panic.
        value: Var,
        /// The condition under which the call panics.
        fails: Pred,
    },
}
