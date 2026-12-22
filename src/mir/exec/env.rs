//! The symbolic environment: what every local and every part of a local holds.

use crate::mir::exec::element::{ElemId, ElemRef, LAST_INDEX, eval_elem_id};
use crate::mir::exec::models::iter::IterState;
use crate::mir::exec::value::{Sign, Val};
use crate::mir::parse::{Const, EnumLayout, MirProgram, Place, Proj, USIZE_WIDTH};
use crate::smt;
use crate::smt::Var;
use std::collections::{BTreeMap, BTreeSet};

/// Local-to-symbolic environment, with side maps for aggregate parts.
#[derive(Clone, Debug)]
pub(super) struct Env {
    pub(super) locals: BTreeMap<u32, Val>,
    /// Array elements, keyed by (local, index).
    pub(super) elems: BTreeMap<(u32, u64), Val>,
    /// An element of an array reached through a *field path*: `o.a[0]` is keyed by
    /// `(local, [the field chain before the index], index)`.
    ///
    /// A separate store from [`Self::elems`] because that one is keyed by `(local, index)`
    /// only, so `o.a[0]` and `o.b[0]` would collide on `(local, 0)` -- reading the wrong
    /// array's element. And separate from [`Self::indexed`], which is keyed by local and holds
    /// an *argument*'s array or slice; a field array is not the local itself. Only elements
    /// this run explicitly wrote are served from here; a read of an element that was never
    /// written is `Unknown`, never a seed or a literal.
    pub(super) elems_path: BTreeMap<(u32, Vec<u32>, u64), Val>,
    /// A field *inside* an element of an array or tuple literal whose element is
    /// itself an aggregate: `[o.i, o.j]` keys element 0's leaf under
    /// `(local, 0, [0])` (index, then the field chain within the element).
    ///
    /// The mirror image of [`Self::elems_path`], and a separate store for the same
    /// reason it is separate from [`Self::elems`]: the key is the whole path, and
    /// here the index comes *first* and the field chain is inside the element. That
    /// is how `[o.i, o.j][0].v` reads -- `_2[_5].0`, an index then a field -- which
    /// is the opposite order from `o.a[0]`. Keying it the other way round would
    /// collide `a[0].v` with `a.v[0]`. Only leaves this run wrote are served; a
    /// field no write reached is `Unknown`, never a seed.
    pub(super) elem_parts: BTreeMap<(u32, u64, Vec<u32>), Val>,
    /// Tuple fields, keyed by (local, field).
    pub(super) fields: BTreeMap<(u32, u32), Val>,
    /// `(local, field) -> (tag, tag width)` for each *enum-typed field* of a
    /// struct argument whose tag was seeded.
    ///
    /// Separate from `fields` because the two answer different questions: `fields`
    /// holds the field's *value* (which for a unit-only enum is the tag), while
    /// this holds the tag a `discriminant` read must use. A `match` on the field
    /// copies it into a temp first, and the temp needs the tag carried over --
    /// `Rvalue::Discriminant` reads the tag of a *local*, so the copy is where the
    /// link has to be made.
    pub(super) field_tags: BTreeMap<(u32, u32), (Var, u8)>,
    /// A *nested* field path, keyed by (local, the projection chain from the
    /// local to the leaf). `o.i.v` on a `&Outer` is `(1, [0, 0])`.
    ///
    /// The single-field store cannot answer a nested path: its key is one field
    /// index, and `(((*_1).0).0)` would look up `(1, 0)` twice and return the
    /// *outer* field's value for the leaf. A path is a walk, not a field, so it
    /// gets its own store and its own key. Only paths a contract binds are
    /// seeded; a nested read the contract did not name finds nothing here and
    /// stays `Unknown`, which is the same refusal the reader gives today.
    pub(super) nested: BTreeMap<(u32, Vec<u32>), Val>,
    /// The *length* of a slice- or `str`-typed field, keyed by
    /// `(local, the field chain to the field)`: `self.slice.len()` on a
    /// `&StrRead` is `(1, [0])`.
    ///
    /// A field's length is not in the dump and not in the type, so it is a fresh
    /// symbolic input -- see `FieldEnv::path_len_seeds`. It is a *separate* store
    /// from [`Self::indexed`] because that one is keyed by a local and describes a
    /// slice the local *is*, not a slice the local *holds*.
    pub(super) field_lens: BTreeMap<(u32, Vec<u32>), Var>,
    /// Locals whose element store was poisoned by a write the run could not pin
    /// (`a[i] = x` with a symbolic `i`). Every element is unknown, so no read may
    /// serve one.
    ///
    /// `indexed`'s own `poisoned` flag covers an *argument's* array, but a literal
    /// array's elements live in `elems`, which has no such flag. Without this marker
    /// the poison was invisible to the call boundary: a helper's `a[i] = E { v: 7 }`
    /// dropped the callee's elements, the copy-back copied nothing back, and the
    /// caller's own `elems`/`nested`/`elem_parts` survived -- so a later element read
    /// or copy returned the *pre-call* leaf, and a false contract was **proved**.
    pub(super) poisoned_elems: BTreeSet<u32>,
    /// Locals written as a *whole* place (an empty projection), so the call
    /// return merge can tell "the callee assigned `*v`" from "the callee left
    /// `v` alone". Copying the callee's value back unconditionally would replace
    /// the caller's variable with the callee's unseeded `Unknown` for a helper
    /// that never wrote through the reference, turning a contract the caller
    /// could have proved into an incomplete one.
    pub(super) whole_writes: BTreeSet<u32>,
    /// Enum payloads, keyed by (local, variant), with the payload's width.
    /// Written by the `checked_*` model and read through a `Proj::Downcast`.
    pub(super) payloads: BTreeMap<(u32, u64), (Val, u8)>,
    /// Enum tags, keyed by local, as symbolic values: `1` where the operation is
    /// defined and `0` where it is not. Not a constant, because whether
    /// `checked_add` returns `Some` depends on the operands.
    pub(super) discriminants: BTreeMap<u32, Val>,
    /// Locals whose type is a reference, and which may therefore be dereferenced.
    ///
    /// A dereference is only transparent for a local the frontend introduced as a
    /// `&T` *argument*. `Ty::Ref` is modelled as its referent, so `*_1` and `_1`
    /// name the same symbolic value; that is the single-owner reading of a
    /// reference, not an aliasing model. A local that is not in this set has no
    /// such backing, and a deref of it reads `Unknown` rather than inventing a
    /// value.
    pub(super) deref_ok: BTreeMap<u32, ()>,
    /// The place a reference local addresses: `_2 = &_1` records `2 -> _1`, and
    /// `_3 = &_1.0` records `3 -> _1.0`.
    ///
    /// This is what lets `*_2` read what `_2` addresses. The frontend does not
    /// track aliasing (see the module docs on scope), so a reference is modelled
    /// as the *single* place it was created from, not as a value that could be
    /// pointed anywhere: `let r = &c; r.lo` reads `c.lo`, which is sound for the
    /// shape rustc lowers a local borrow to, and `_2 = &_1; _2 = &_3` overwrites
    /// the mapping rather than keeping both. A reference this store has no entry
    /// for reads `Unknown`, which is the honest answer for a pointer whose
    /// target the run never saw.
    pub(super) addressed: BTreeMap<u32, Place>,
    /// For a reference local, the *caller's* local whose address it was built from,
    /// carried across a call boundary when the reference is passed as an argument.
    ///
    /// `addressed` cannot cross a call: a callee's `&mut u8` argument is a fresh
    /// local whose `addressed` entry is the caller's place, but when the callee
    /// returns that reference the caller's destination needs a place in the
    /// *caller's* frame, and the callee's local indices mean nothing there. This
    /// records the origin in terms the caller can use -- `_3 = &mut _1` records
    /// `3 -> _1` -- so a returned reference can be resolved to the caller's storage
    /// rather than dropped. Without it `let r = identity(&mut x); *r = 5` lost the
    /// write: `_2 = identity(_3)` left `_2` with no address, `*_2 = 5` was a write to
    /// a local no caller reads, and the false `ret == 0` was **proved**.
    pub(super) ref_origin: BTreeMap<u32, Place>,
    /// For a reference *argument* of the callee, the place it denotes in the
    /// *caller's* frame. The callee's local indices are meaningless to the caller,
    /// so a reference the callee returns through such a local is translated back
    /// through this map -- which is how `*c.lo_mut() = 5` finds `c.lo`.
    pub(super) arg_source: BTreeMap<u32, Place>,
    /// Values addressed by an index, with a length: slice arguments (`&[T]`) and
    /// array arguments (`[T; N]`), keyed by the local the argument lives in.
    ///
    /// A slice has no length in its type, so its length is a fresh symbolic input
    /// -- it is whatever the caller passed. An array's length is the constant in
    /// its type. Either way the length is a *word* here, and the elements are
    /// distinct inputs per index, so `xs[0]` and `xs[1]` are two values and
    /// `xs[0] == xs[1]` is not provable; see `Indexed::elems`.
    pub(super) indexed: BTreeMap<u32, Indexed>,
    /// A slice iterator's cursor (`std::slice::Iter`), keyed by the local that
    /// holds the iterator.
    ///
    /// `for x in xs` desugars to `into_iter` (which starts the cursor at position
    /// 0 over the base slice local) and `next` (which reads the element at the
    /// current position and advances it). The position is a *concrete* `u64`, so
    /// each iteration names the element at a constant index -- the same element
    /// variable a contract's `s[k]` names. A loop cut havocs the cursor (drops
    /// it), so a `for` loop with an `invariant:` -- where the position would be
    /// symbolic -- refuses `next` rather than reading an arbitrary element.
    pub(super) iters: BTreeMap<u32, IterState>,
    /// A local that carries a reference to a slice *element* (`slice::first`/`get`
    /// produce `Option<&T>`), mapped to the element it names: `(indexed local,
    /// index)`.
    ///
    /// Two locals share one entry: the `Option` local the call wrote, and -- once
    /// `unwrap` moves the payload out -- the reference local the payload moved to.
    /// The payload is a *place*, not a value, and the shape the caller reads it
    /// through is `*_2`, a dereference. Recording the element lets `Env::get`
    /// answer `*_2` with the slice's own element variable (the same one a `s[0]`
    /// read names), so the payload is not a fresh value the slice never holds. A
    /// reference this store has no entry for is read as `Unknown` by the deref,
    /// which is the honest answer rather than a wrong element.
    ///
    /// The identity is *compositional* ([`ElemId`]), so a chain of `or`/`and`
    /// composes rather than each step reading only its operands' leaves -- a flat
    /// representation made `a.first().or(b.first()).or(c.first())` select `c`'s
    /// element on the `Some` path, a false proof.
    pub(super) slice_elem_ref: BTreeMap<u32, ElemId>,
    /// The program's enum layouts, so a variant *construction* constant
    /// (`Mode::Idle`) resolves to its discriminant.
    ///
    /// Carried by value rather than borrowed: the map is small, and a borrow
    /// would put a lifetime on `Env` for every call site of `operand` -- a table
    /// read once per constant is not worth that.
    pub(super) enums: BTreeMap<String, EnumLayout>,
    /// The program's named `const` items, so a use site (`_0 = const K`) folds to
    /// the literal the item was defined with instead of staying unknown. See
    /// [`crate::mir::parse::MirProgram::consts`].
    pub(super) consts: BTreeMap<String, Const>,
    /// The width of each modelled enum tag, keyed by local.
    ///
    /// A tag's width is the *discriminants'*, not the dump's `isize`. Recording
    /// it here keeps `discriminant` reading the tag back at the width the
    /// contract's comparison was checked at, instead of widening a small tag to
    /// 64.
    pub(super) tag_widths: BTreeMap<u32, u8>,
    /// The rendered `format_args!` message each local holds, keyed by local.
    ///
    /// A `panic!` message is not a literal in edition 2024: it is a
    /// `fmt::Arguments` value built by a chain of `core::fmt` calls, and the
    /// `panic_fmt` that consumes it is a *diverging* call whose only argument is a
    /// local. Without a store for the message the report could only name the
    /// mangled callee, so this carries the finished message from where it is built
    /// to where it is consumed. Only string-valued locals are ever inserted.
    pub(super) strs: BTreeMap<u32, String>,
    /// The *pieces* each local holds, keyed by local, for a local that carries a
    /// promoted `&[&str]`.
    ///
    /// The pieces are kept apart from [`Self::strs`] because the number of
    /// placeholders is not known until the `Arguments` call that consumes them
    /// says how many arguments it was given: the same pieces render `"zero "` for
    /// `new_const` and `"zero {}"` for `new_v1::<1, 1>`. Joining early would bake
    /// in the wrong count.
    pub(super) piece_sets: BTreeMap<u32, Vec<String>>,
    /// The `b"…"` template each local holds, keyed by local, for the `new::<LEN, A>`
    /// spelling. Kept raw -- not decoded -- because the decode needs the argument
    /// count, which only the consuming call knows.
    pub(super) tmpl_bytes: BTreeMap<u32, Vec<u8>>,
    /// The value each `Box` local holds, keyed by the box local. `Box::<T>::new(v)`
    /// stores `v` here; the compiler's null check reads a nonzero pointer token from
    /// the box's field 0, and the deref `*b` reads this back.
    pub(super) boxed: BTreeMap<u32, Val>,
    /// The pointer local a `Box`'s deref goes through, mapped to the box local.
    /// `_3 = (_2.0) as *const u8` records `_3 -> _2`, so `*_3` reads `boxed[_2]`.
    pub(super) box_refs: BTreeMap<u32, u32>,
    /// The string pieces of each `promoted` constant, copied from
    /// [`crate::mir::parse::MirProgram::promoted_strs`] so `eval_rvalue` can read
    /// a `const NAME::promoted[0]` operand without the whole program in hand.
    pub(super) promoted: BTreeMap<String, Vec<String>>,
}

/// A modelled value with a length and elements: a slice, an array, or a `Vec`.
#[derive(Clone, Debug)]
pub(super) struct Indexed {
    /// The length. A symbolic input for a slice, the type's constant for an
    /// array; the executor only needs it to be a word of `usize` width.
    pub(super) len: Var,
    /// Whether the length can change (`Vec::push`/`pop`) rather than being fixed
    /// by the type or by the caller (`[T; N]`, `&[T]`).
    ///
    /// This is what a `Vec` adds to the slice model, and it is load-bearing in two
    /// places. The loop-header havoc must replace a mutable length with a fresh
    /// `usize` -- a loop that pushes changes the length, and leaving the entry
    /// length at the exit edge is a *false proof* (`ret == 0` for a real `ret == 3`,
    /// the hole the length havoc exists for). A whole-value write must *drop* a
    /// mutable length rather than poison it -- poisoning keeps the length, so
    /// `v = other; v.len()` would read the old one.
    pub(super) len_mutable: bool,
    /// The width of one element, which is the *referent's* width (`u8` for
    /// `&[u8]` or `[u8; 4]`), not the length's. Taking it from `len` would make
    /// every element 64 bits wide and mis-size every read.
    ///
    /// `0` means the width is **not modelled** — a generic `&[T]`, where `T` is
    /// an unbound type parameter. The length is still a real value (`len` and
    /// `is_empty` read only the length), so the store exists and those answer;
    /// every *element* operation refuses `0` rather than inventing a width, so
    /// `v[0]` on a `&[T]` is a missing value, never a wrong one.
    pub(super) elem_w: u8,
    /// The signedness of one element. Every element of an array or slice has the
    /// same type, so one sign serves them all; an element read out of this store
    /// carries it, which is what keeps `xs[0] < 0` a signed test on an `&[i8]`.
    pub(super) elem_signed: bool,
    /// `index value -> element variable`. Only indices whose value the run can
    /// resolve can be looked up here; a symbolic index that cannot be pinned is
    /// refused rather than guessed.
    pub(super) elems: BTreeMap<u64, Var>,
    /// The array's fixed length, when it is an array rather than a slice.
    ///
    /// A slice's length is a symbolic input, so there is no finite domain to
    /// enumerate and a symbolic subscript stays refused. An array's length is in
    /// its type, so `a[i]` can be modelled as an ite chain over `0..N` -- exactly,
    /// which is what this field makes possible.
    pub(super) fixed_len: Option<u64>,
    /// How many steps a *slice's* symbolic chain enumerates, when the contract
    /// established that its length is within `MAX_INDEX_CHAIN`.
    ///
    /// A slice has no length in its type, so unlike `fixed_len` there is no
    /// constant to take from the type. This is `Some(MAX_INDEX_CHAIN)` only when
    /// the contract's precondition was proved to imply `len <= MAX_INDEX_CHAIN`,
    /// which is what makes enumerating that many steps an exact model of *every*
    /// index in the slice. Without it a symbolic slice subscript stays refused:
    /// the chain would have to stop somewhere, and stopping before the length
    /// would fall through to a wrong element.
    pub(super) slice_steps: Option<u64>,
    /// Whether an element write invalidated the seeded elements.
    ///
    /// `elems` is seeded with one variable per element the contract named, and
    /// the ite chain is built from them. A write to an element the store cannot
    /// represent per index -- an aggregate element, or a symbolic index -- makes
    /// every element unknown rather than leaving the seeded value readable: a
    /// stale element is not a missing proof, it is a *wrong* one, and it is
    /// exactly what `a[0] = 0; a[i]` would otherwise prove. The length survives,
    /// because a write does not change it.
    pub(super) poisoned: bool,
}

impl Env {
    pub(super) fn new() -> Env {
        Env {
            locals: BTreeMap::new(),
            elems: BTreeMap::new(),
            elems_path: BTreeMap::new(),
            field_lens: BTreeMap::new(),
            elem_parts: BTreeMap::new(),
            fields: BTreeMap::new(),
            field_tags: BTreeMap::new(),
            nested: BTreeMap::new(),
            poisoned_elems: BTreeSet::new(),
            payloads: BTreeMap::new(),
            discriminants: BTreeMap::new(),
            deref_ok: BTreeMap::new(),
            addressed: BTreeMap::new(),
            ref_origin: BTreeMap::new(),
            arg_source: BTreeMap::new(),
            indexed: BTreeMap::new(),
            iters: BTreeMap::new(),
            slice_elem_ref: BTreeMap::new(),

            whole_writes: BTreeSet::new(),
            enums: BTreeMap::new(),
            consts: BTreeMap::new(),
            tag_widths: BTreeMap::new(),
            strs: BTreeMap::new(),
            piece_sets: BTreeMap::new(),
            tmpl_bytes: BTreeMap::new(),
            boxed: BTreeMap::new(),
            box_refs: BTreeMap::new(),
            promoted: BTreeMap::new(),
        }
    }

    /// [`Env::new`] plus the program's enum layouts, `const` items and promoted
    /// `&[&str]` pieces, so the `core::fmt` model can read a `panic!` message back.
    pub(super) fn with_prog(prog: &MirProgram) -> Env {
        Env {
            enums: prog.enums.clone(),
            consts: prog.consts.clone(),
            promoted: prog.promoted_strs.clone(),
            ..Env::new()
        }
    }

    /// The element variable for `index` of an indexed value (slice or array)
    /// `local`, created on first use.
    ///
    /// Two different indices are two different variables, and the same index read
    /// twice is the same variable, which is what makes an indexed read a
    /// *function* of the index rather than an arbitrary value per read.
    pub(super) fn index_elem(&mut self, local: u32, index: u64) -> Option<(Var, Sign)> {
        let s = self.indexed.get_mut(&local)?;
        if s.poisoned {
            return None;
        }
        // An unmodelled element width (a generic `&[T]`) has no element variable
        // to create: a width is what makes the variable a value, and inventing one
        // would mis-size every read. Refusing keeps an element read a missing
        // value; the *length* is unaffected, so `len`/`is_empty` still answer.
        if s.elem_w == 0 {
            return None;
        }
        let sign = Sign::of_bool(s.elem_signed);
        if let Some(v) = s.elems.get(&index) {
            return Some((*v, sign));
        }
        let w = s.elem_w;
        let v = smt::var(w);
        s.elems.insert(index, v);
        Some((v, sign))
    }

    /// The ite chain standing for `a[i]` on a fixed-length array or on a slice
    /// whose length the contract bounded, or `None` when neither applies.
    ///
    /// An array has a finite domain, so `a[i]` is *exactly* `ite(i == 0, e0, ...)`
    /// over `0..N`. Every element is created if it does not exist yet, so the
    /// chain is a function of `i` and the same `i` read twice is the same value.
    /// The caller must be under `i < N`: the bounds assert rustc emits supplies
    /// that, and without it the chain would fall through to the last element,
    /// which is a wrong value rather than a missing one.
    ///
    /// A slice's length is symbolic, so there is no type length to enumerate. Its
    /// chain enumerates `0..MAX_INDEX_CHAIN`, which is exact for *every* index the
    /// slice can hold -- and therefore for the index the body reads -- but only
    /// because the contract established `len <= MAX_INDEX_CHAIN` first. Without
    /// that the entry is absent and this returns `None`, which is the refusal a
    /// slice's symbolic subscript had before.
    fn index_chain(&mut self, local: u32, index: Var) -> Option<Val> {
        let (n, elem_w, elem_signed) = {
            let s = self.indexed.get(&local)?;
            // An unmodelled element width has no elements to build a chain from.
            if s.elem_w == 0 {
                return None;
            }
            // An array's steps come from its type; a slice's from the contract.
            (s.fixed_len.or(s.slice_steps)?, s.elem_w, s.elem_signed)
        };
        if n > crate::mir::spec::MAX_INDEX_CHAIN {
            return None;
        }
        let mut elems = Vec::with_capacity(n as usize);
        for k in 0..n {
            elems.push(self.index_elem(local, k)?.0);
        }
        let mut chain = smt::word(0, elem_w);
        for k in (0..n).rev() {
            chain = smt::ite(smt::eq_const(index, k), elems[k as usize], chain);
        }
        // The chain's *value* is an element, so it carries the element's sign.
        Some(Val::Sym(chain, Sign::of_bool(elem_signed)))
    }

    /// Read `(*_1)[_2]` — an indexed element (a slice or an array) subscripted by
    /// a local.
    ///
    /// Returns `None` when the place is not an indexed read at all, so the caller
    /// falls through to the ordinary path; returns `Some(Unknown)` when it *is*
    /// one but the index cannot be pinned, so an unresolvable subscript is a
    /// missing value rather than an arbitrary element.
    ///
    /// The element is created on first read, which is why this takes `&mut self`
    /// and `get` cannot: the first read of `xs[0]` has no variable yet, and the
    /// second read must find the same one.
    pub(super) fn read_indexed(&mut self, p: &Place) -> Option<Val> {
        if !self.indexed.contains_key(&p.local) {
            return None;
        }
        // An element write this store could not represent per index leaves every
        // element unknown, so the read is a missing value rather than the seeded
        // one the body overwrote.
        if self.indexed.get(&p.local).is_some_and(|s| s.poisoned) {
            return Some(Val::Unknown);
        }
        let index = match p.proj.as_slice() {
            [Proj::Deref, Proj::Index(k)] | [Proj::Index(k)] => *k,
            [Proj::Deref, Proj::IndexVar(li)] | [Proj::IndexVar(li)] => {
                match self.locals.get(li) {
                    Some(Val::Sym(v, _)) => {
                        let v = *v;
                        match smt::evaluate(v, |_| None) {
                            Some(k) => k,
                            // A symbolic index on an array or on a
                            // contract-bounded slice is modelled as an ite chain;
                            // on an unbounded slice there is no finite domain, so
                            // the element is genuinely unknown and stays a refusal.
                            None => return self.index_chain(p.local, v),
                        }
                    }
                    _ => return Some(Val::Unknown),
                }
            }
            _ => return None,
        };
        Some(match self.index_elem(p.local, index) {
            Some((v, sign)) => Val::Sym(v, sign),
            None => Val::Unknown,
        })
    }

    /// Rewrite a place whose head is a dereference of an addressed local, so
    /// `_2 = &_1; *_2` reads `_1`.
    ///
    /// The rewrite is a *substitution*, not a copy of the value: `*_2` becomes
    /// the place `_2` addresses, so a later write through the reference and a
    /// later read of the target meet in one store, which is the whole point of
    /// borrowing. `_2 = &_1.0; (*_2)` becomes `_1.0`, and a reference to a
    /// reference (`_4 = &(*_2)`) resolves again, which the loop allows for. The
    /// bound is the same shape as the other unwind bounds: a chain longer than
    /// this is a shape the frontend does not produce, and stopping leaves the
    /// deref to read `Unknown` rather than looping.
    ///
    /// A deref of a local that is *not* in `addressed` is left alone, so the
    /// `deref_ok` argument case (`_1: &[u8]`, `*_1`) still reaches `get`'s own
    /// `Proj::Deref` arm.
    pub(super) fn resolve(&self, p: &Place) -> Place {
        let mut cur = p.clone();
        for _ in 0..8 {
            if !matches!(cur.proj.first(), Some(Proj::Deref)) {
                break;
            }
            let Some(target) = self.addressed.get(&cur.local) else { break };
            let mut proj = target.proj.clone();
            proj.extend_from_slice(&cur.proj[1..]);
            cur = Place { local: target.local, proj };
        }
        cur
    }

    /// The element index a place's subscript names, when the run can pin it.
    ///
    /// `a[0]` and `a[_3]` are the same element, and rustc spells the subscript as a
    /// local (`IndexVar`) in almost every shape the frontend meets; a leading
    /// `Deref` (`(*_1)[_3]`, how a write through a `&mut [T; N]` lowers) names the
    /// same local's element, and reading past it is what the element-write paths
    /// need -- without that a whole-element write through a helper never reached
    /// its re-root, so the caller's leaf survived the call.
    ///
    /// A subscript the run cannot pin returns `None`: it names no single element, so
    /// no single slot can be re-rooted onto. Anything past the subscript is not part
    /// of the index either, and is refused.
    pub(super) fn elem_index_of(&self, proj: &[Proj]) -> Option<u64> {
        let proj = match proj.first() {
            Some(Proj::Deref) => &proj[1..],
            _ => proj,
        };
        match proj {
            [Proj::Index(k)] => Some(*k),
            [Proj::IndexVar(li)] => match self.locals.get(li) {
                Some(Val::Sym(x, _)) => smt::evaluate(*x, |_| None),
                _ => None,
            },
            _ => None,
        }
    }

    /// Move one element's leaves onto a whole local, as that local's own parts.
    ///
    /// The inverse of [`Self::rebase_elem_parts`]. `_5 = copy _3[_6]` -- the first
    /// half of `a[0] = b[0]` -- reads an element of `_3` into a temp, and the leaves
    /// under `(3, 0, chain)` become the temp's `fields`/`nested` parts, so the second
    /// half's re-root finds them like any whole-local source. Without this the leaves
    /// die at the temp: reading an element yields its leaf *scalar*, not its parts,
    /// so the write saw a scalar and the destination leaf read `Unknown` -- a
    /// coverage hole in both directions, and the reason `rebase_elem_parts`'s
    /// element-source arm alone was not enough.
    pub(super) fn carry_elem_leaf_onto_local(&mut self, src: &Place, dest: u32) -> bool {
        let src = self.resolve(src);
        let Some(k) = self.elem_index_of(&src.proj) else { return false };
        let s = src.local;
        // No poison check here, and that is deliberate: the leaf maps *are* the
        // record of which indices have been re-established. `poison_elems` clears
        // them, so a poisoned element carries nothing and this returns `false` on
        // its own; a pinned write *after* the poison (`a[i].v = 7; a[0].v = 9`)
        // re-populates exactly that index's leaf, and refusing it because the
        // array-wide marker is still set would lose a value the body does know --
        // `let x = a[0]; x.v` would read `Unknown` though the leaf is `9`. The
        // marker stays for the call boundary, where it means "this array is not
        // wholly known", which is a different question from "is this leaf known".
        let leaves: Vec<(Vec<u32>, Val)> = self
            .elem_parts
            .iter()
            .filter(|((l, ek, _), _)| *l == s && *ek == k)
            .map(|((_, _, c), v)| (c.clone(), *v))
            .collect();
        let nested: Vec<(Vec<u32>, Val)> = self
            .nested
            .iter()
            .filter(|((l, c), _)| *l == s && c.first() == Some(&(k as u32)))
            .map(|((_, c), v)| (c[1..].to_vec(), *v))
            .collect();
        if leaves.is_empty() && nested.is_empty() {
            return false;
        }
        if s == dest {
            return false;
        }
        // The destination is replaced whole, so its previous parts must not survive:
        // a leaf the source does not carry would be a stale *wrong* value. This is
        // the same drop `copy_parts` does, and for the same reason -- `set` is told
        // `Val::Agg` (parts moved), so it will not clear them itself.
        self.forget_parts(dest);
        for (chain, v) in leaves.into_iter().chain(nested) {
            match chain.as_slice() {
                [f] => {
                    self.fields.insert((dest, *f), v);
                }
                _ => {
                    self.nested.insert((dest, chain), v);
                }
            }
        }
        true
    }

    /// Follow one level of *value* indirection: the place a pointer local's
    /// value addresses.
    ///
    /// This is the step `resolve` deliberately does not take. `resolve` rewrites
    /// an explicit `*_2`; `pointee` answers "where does `_2` point", which is what
    /// `PtrMetadata(_2)` asks -- the metadata belongs to the pointee, not to the
    /// pointer. A local with no recorded address is returned unchanged, so the
    /// `&[T]` argument case (`_1` is the slice) falls through to `indexed`.
    pub(super) fn pointee(&self, p: &Place) -> Place {
        let r = self.resolve(p);
        match (r.proj.is_empty(), self.addressed.get(&r.local)) {
            (true, Some(t)) => self.resolve(t),
            _ => r,
        }
    }

    /// A place whose `IndexVar` steps are replaced by the literal they hold *in
    /// this frame*.
    ///
    /// A returned reference's origin is a place in the callee's terms, and a
    /// `&mut self.a[0]` records the *local* that held `0` -- `_2` -- not the
    /// literal, because `_2` is the index the dump names. That local dies at the
    /// call boundary, so a caller that translates the origin gets a place no
    /// `elems_path` entry is ever keyed by, and a write through the returned
    /// reference is dropped. Resolving the index here, while the callee's locals
    /// are still live, turns it into the literal the caller's store agrees on.
    ///
    /// A symbolic index is left as it is: its value is not a single element the
    /// caller could name either, so refusing to pin it is what keeps the write
    /// from landing on an arbitrary element.
    pub(super) fn pin_index_vars(&self, p: &Place) -> Place {
        let mut proj = p.proj.clone();
        for step in &mut proj {
            if let Proj::IndexVar(li) = step {
                if let Some(Val::Sym(x, _)) = self.locals.get(li) {
                    if let Some(k) = smt::evaluate(*x, |_| None) {
                        *step = Proj::Index(k);
                    }
                }
            }
        }
        Place { local: p.local, proj }
    }

    /// Move the parts stored under `src` to `dst`, re-rooting them when either place is
    /// nested, and report whether there were any.
    ///
    /// This generalises [`Self::copy_parts`], which is the whole-place-to-whole-place case and
    /// carries the element, payload, tag and index stores as well. This one is reached when a
    /// nested place is on at least one side, and it moves the two field-shaped stores:
    ///
    /// - a struct literal into a nested field, `o.i = InnerBox { v: 9 }` -> `(_1.0) = move _2`
    ///   (whole source, nested destination);
    /// - a nested-to-nested move, `o.i = o.j` -> `_2 = move (_1.1); (_1.0) = move _2` (the
    ///   first step is a nested source into a whole temp, the second a whole source into a
    ///   nested destination).
    ///
    /// [`Self::copy_parts`] is reached only when both places are whole, so without this the
    /// parts never land under the nested place and the later read (`(_1.0).0`, the nested
    /// store keyed by the whole chain) finds nothing. The body's value is then unknown, and a
    /// contract that *is* false of the body is reported unreadable instead of refuted.
    ///
    /// Both projections are read as field paths (`field_steps`), and both are *resolved*
    /// first, so a write through a reference (`((*_1).0) = move _2`) reaches the target's
    /// field path rather than stopping at the leading deref -- what makes the write and the
    /// read meet in one store. Any other projection (an index, a downcast, a second deref)
    /// names a store this helper does not re-root, and writing a part where no read consults
    /// it would be a lost proof at best, so those are refused.
    ///
    /// A part is re-keyed relative to the source's own path: the entry at `(src.local, sp)`
    /// (or the single-field entry whose key *is* `sp`) is the value at `src`, and it lands at
    /// the destination's path. A whole destination replaces every part it had, so its old
    /// parts are dropped first; a nested destination keeps its siblings, because only the
    /// paths under it are being written. A path that re-roots to the whole local (a field of
    /// one moved into a whole place) becomes the local's value.
    pub(super) fn rebase_parts(&mut self, src: &Place, dst: &Place) -> bool {
        let src = self.resolve(src);
        let dst = self.resolve(dst);
        let Some(sp) = field_steps(&src.proj) else { return false };
        let Some(dp) = field_steps(&dst.proj) else { return false };
        if src.local == dst.local && sp == dp {
            return false;
        }
        let s = src.local;
        // The source's parts, keyed relative to the source's own path. The `nested` store is
        // the chain-shaped one (length two or more) and the `fields` store the single-field
        // one; a source path `sp` selects the entries under it, and the entry *at* it (a
        // single-field source) is the whole moved value.
        let mut rels: Vec<(Vec<u32>, Val)> = Vec::new();
        for ((l, chain), v) in &self.nested {
            if *l == s {
                if let Some(tail) = chain.strip_prefix(sp.as_slice()) {
                    rels.push((tail.to_vec(), *v));
                }
            }
        }
        for ((l, k), v) in &self.fields {
            if *l != s {
                continue;
            }
            if sp.is_empty() {
                rels.push((vec![*k], *v));
            } else if sp.as_slice() == [*k] {
                rels.push((Vec::new(), *v));
            }
        }
        // Elements of field-path arrays under the source path move with the value, re-keyed the
        // same way. An element *at* the source path (its chain equals `sp`) is an element of the
        // whole destination value, which the plain `elems` store answers; a deeper one keeps its
        // tail under the destination path.
        let mut elem_rels: Vec<(Vec<u32>, u64, Val)> = Vec::new();
        for ((l, chain, k), v) in &self.elems_path {
            if *l == s {
                if let Some(tail) = chain.strip_prefix(sp.as_slice()) {
                    elem_rels.push((tail.to_vec(), *k, *v));
                }
            }
        }
        // A whole-local array's elements live in `elems`, not `elems_path`, and they move with
        // the value too. Without this, an array that is a struct *field* built by a literal
        // (`ArrInner { a: [9, 1, 2, 3] }`) lost its elements at the assignment: `_2.0` held the
        // array's value but not its parts, so `o.i.a[0]` read `Unknown` and the contract stayed
        // `Incomplete` in both directions -- a coverage hole, not a false proof, since a missing
        // value proves nothing. Only a *whole* source has `elems` (a nested source's elements
        // are in `elems_path` and are handled above), so this is gated on an empty `sp`.
        let mut whole_elem_rels: Vec<(u64, Val)> = Vec::new();
        if sp.is_empty() {
            for ((l, k), v) in &self.elems {
                if *l == s {
                    whole_elem_rels.push((*k, *v));
                }
            }
        }
        let any = !rels.is_empty() || !elem_rels.is_empty() || !whole_elem_rels.is_empty();
        // A whole destination is replaced outright, so its previous parts must not survive; a
        // nested destination keeps the parts outside the written path.
        if dp.is_empty() && s != dst.local {
            self.forget_parts(dst.local);
        } else if !dp.is_empty() {
            self.elems_path.retain(|(l, c, _), _| *l != dst.local || !c.starts_with(dp.as_slice()));
        }
        for (tail, k, v) in elem_rels {
            let mut full = dp.clone();
            full.extend(tail);
            if full.is_empty() {
                self.elems.insert((dst.local, k), v);
            } else {
                self.elems_path.insert((dst.local, full, k), v);
            }
        }
        // A whole-local element of the source lands on the destination at the same shape: a
        // whole destination takes it as a whole-local element, and a nested destination takes
        // it under the destination's field chain.
        for (k, v) in whole_elem_rels {
            if dp.is_empty() {
                self.elems.insert((dst.local, k), v);
            } else {
                self.elems_path.insert((dst.local, dp.clone(), k), v);
            }
        }
        for (rel, v) in rels {
            let mut full = dp.clone();
            full.extend(rel);
            match full.len() {
                // The value *at* the source path becomes the whole destination value.
                0 => {
                    self.locals.insert(dst.local, v);
                }
                1 => {
                    self.fields.insert((dst.local, full[0]), v);
                }
                _ => {
                    self.nested.insert((dst.local, full), v);
                }
            }
        }
        any
    }

    /// Copy every derived part of `src`'s local onto `dst`, and report whether the
    /// source had any.
    ///
    /// A whole-struct assignment (`c = d`) copies a value the frontend models as
    /// its *parts*: `d`'s fields live in `fields`, not in `locals`, and `d` itself
    /// is a struct with no bit-vector meaning. Copying only the local would move an
    /// `Unknown` and leave `c.lo` reading nothing, which is why
    /// `c = d; c.lo` stayed unreadable. Copying the parts is what makes the
    /// assignment mean what it says.
    ///
    /// The destination's own parts are dropped first: a whole-value assignment
    /// replaces all of them, so a field the source does not carry must not survive
    /// from the destination's previous value -- that stale field is a *wrong*
    /// value, and it is the failure mode this store guards against everywhere else.
    pub(super) fn copy_parts(&mut self, src: &Place, dst: u32) -> bool {
        let src = self.resolve(src);
        if !src.proj.is_empty() || src.local == dst {
            return false;
        }
        let s = src.local;
        let fields: Vec<(u32, Val)> =
            self.fields.iter().filter(|((l, _), _)| *l == s).map(|((_, k), v)| (*k, *v)).collect();
        let elems: Vec<(u64, Val)> =
            self.elems.iter().filter(|((l, _), _)| *l == s).map(|((_, k), v)| (*k, *v)).collect();
        let payloads: Vec<(u64, (Val, u8))> = self
            .payloads
            .iter()
            .filter(|((l, _), _)| *l == s)
            .map(|((_, k), v)| (*k, *v))
            .collect();
        let disc = self.discriminants.get(&s).copied();
        // A field tag is a part of the value like the field itself: `c = d` makes
        // `c.op`'s discriminant `d.op`'s. Without the carry the destination's tag
        // would be dropped by `forget_parts` and a later `match c.op` would refuse
        // -- a lost proof rather than a wrong one, but the copy can decide it.
        let tags: Vec<(u32, (Var, u8))> = self
            .field_tags
            .iter()
            .filter(|((l, _), _)| *l == s)
            .map(|((_, f), t)| (*f, *t))
            .collect();
        let indexed = self.indexed.get(&s).cloned();
        // A slice-iterator cursor is a part of the local too: `_4 = move _3` copies
        // the iterator out of the temp, and without carrying the cursor the later
        // `next` would find none and refuse.
        let iter = self.iters.get(&s).copied();
        // A `Vec` is an `indexed` entry like a slice, so a move (`let w = v`)
        // carries its length *and* elements with the `indexed` copy above -- the
        // same transfer a slice's store gets. Nothing extra is needed here.
        // Nested paths are parts too, keyed by the local *and* the chain. A copy
        // that moved only the single-field parts would leave `c`'s own `c.i.v`
        // seed in place after `c = d`, so a later `c.i.v` would read `c`'s
        // pre-copy leaf rather than `d`'s -- the same stale-part hole, one level
        // down, and a false refutation of the true contract `d.i.v == 1`.
        let nested: Vec<(Vec<u32>, Val)> = self
            .nested
            .iter()
            .filter(|((l, _), _)| *l == s)
            .map(|((_, chain), v)| (chain.clone(), *v))
            .collect();
        // Elements of a field-path array are parts of the local too: `c = d` has to carry
        // `d.a[0]` to `c.a[0]`, or a later read of the destination's element finds nothing (or,
        // worse, the destination's own pre-copy element).
        let path_elems: Vec<(Vec<u32>, u64, Val)> = self
            .elems_path
            .iter()
            .filter(|((l, _, _), _)| *l == s)
            .map(|((_, chain, k), v)| (chain.clone(), *k, *v))
            .collect();
        // A field inside an element of an aggregate literal is a part too:
        // `let b = a` must carry `a[0].v` to `b[0].v`, or the copy reads the
        // destination's stale leaf (or nothing at all).
        let elem_parts: Vec<(u64, Vec<u32>, Val)> = self
            .elem_parts
            .iter()
            .filter(|((l, _, _), _)| *l == s)
            .map(|((_, k, chain), v)| (*k, chain.clone(), *v))
            .collect();
        // A seeded field length is a part too: `let b = a` copies the slice in
        // `a.slice`, so `b.slice.len()` is the same number. Without this the copy
        // would *refuse* a length it could have decided -- and, worse, a stale
        // length the destination already held would survive the copy, which is the
        // false-proof direction `forget_parts` closes for the other stores.
        let lens: Vec<(Vec<u32>, Var)> = self
            .field_lens
            .iter()
            .filter(|((l, _), _)| *l == s)
            .map(|((_, chain), v)| (chain.clone(), *v))
            .collect();
        let any = !fields.is_empty()
            || !elems.is_empty()
            || !payloads.is_empty()
            || !nested.is_empty()
            || !path_elems.is_empty()
            || !elem_parts.is_empty()
            || disc.is_some()
            || indexed.is_some()
            || iter.is_some()
            || !lens.is_empty();
        self.forget_parts(dst);
        for (chain, len) in lens {
            self.field_lens.insert((dst, chain), len);
        }
        for (k, chain, v) in elem_parts {
            self.elem_parts.insert((dst, k, chain), v);
        }
        for (chain, v) in nested {
            self.nested.insert((dst, chain), v);
        }
        for (chain, k, v) in path_elems {
            self.elems_path.insert((dst, chain, k), v);
        }
        for (k, v) in fields {
            self.fields.insert((dst, k), v);
        }
        for (f, t) in tags {
            self.field_tags.insert((dst, f), t);
        }
        for (k, v) in elems {
            self.elems.insert((dst, k), v);
        }
        for (k, v) in payloads {
            self.payloads.insert((dst, k), v);
        }
        if let Some(d) = disc {
            self.discriminants.insert(dst, d);
        }
        if let Some(ix) = indexed {
            self.indexed.insert(dst, ix);
        }
        if let Some(it) = iter {
            self.iters.insert(dst, it);
        }
        any
    }

    pub(super) fn get(&self, p: &Place) -> Val {
        let resolved = self.resolve(p);
        let p = &resolved;
        // A nested field path is a walk, not a field: `(((*_1).0).0)` must not be
        // answered by looking up the *outer* field `(1, 0)` twice, which would
        // return `o.i` for `o.i.v` -- a wrong value, not a missing one. So a chain
        // of two or more fields is answered *only* out of the nested store, and a
        // path no contract bound reads `Unknown`. The single-field walk below is
        // deliberately not consulted: it is keyed by one field index and would
        // return the intermediate aggregate for the leaf.
        if let Some(chain) = field_chain(&p.proj) {
            return self.nested.get(&(p.local, chain)).copied().unwrap_or(Val::Unknown);
        }
        let mut cur = match self.locals.get(&p.local) {
            Some(v) => *v,
            // A modelled `Option` local has no entry in `locals`: its value is
            // its tag, which lives in `discriminants`. Without this fallback a
            // read of the bare local `_2` -- which is exactly what
            // `discriminant(_2)` and `move _2` lower to -- would come back
            // unknown and the `switchInt` on the tag would go unmodelled.
            None => match self.discriminants.get(&p.local) {
                Some(v) => *v,
                // A local with no whole value but with *parts*: an aggregate a
                // modelled call wrote field-by-field (`overflowing_add` writes
                // `_0.0` and `_0.1` without ever assigning `_0`), or an enum built
                // from a variant. The projections below are what carry the value,
                // so falling through to them is right; returning `Unknown` here
                // would make every such component unreadable, which is exactly how
                // a `ret.1` contract for the `overflowing_*` family was reported
                // as an aggregate with no such component. A projection-less read
                // of such a local still has no single value, and the loop below
                // leaves `cur` as this same `Unknown` for it.
                None if !p.proj.is_empty() => Val::Unknown,
                None => return Val::Unknown,
            },
        };
        // A downcast read is a read of the variant's payload. rustc emits the
        // downcast only inside the `switchInt` arm that already matched the
        // variant, so the path condition forces the tag here and no extra gate
        // is needed. What is needed is that the payload *exists*: an enum this
        // frontend did not build has no entry, and answering `Unknown` there is
        // what keeps a stale or invented payload out of the result.
        let modelled = self.discriminants.contains_key(&p.local);
        let mut i = 0;
        while i < p.proj.len() {
            cur = match &p.proj[i] {
                // A struct field lives in `fields`; a *tuple* component lives in
                // `elems`, because `_3 = (a, b)` stores it under `Proj::Index` and
                // rustc prints the read back as `_3.0` (`Proj::Field`). The two
                // spellings of "component 0" have to meet in one store, or a tuple
                // local's component reads `Unknown`: `let t = (a, b); t.0` would
                // not be `a`. A local is a struct or a tuple and never both, so the
                // `elems` lookup can only ever hit for the tuple case, and a struct
                // whose field is genuinely unwritten finds nothing in either store
                // and stays `Unknown`.
                Proj::Field(f) => match self.fields.get(&(p.local, *f)) {
                    Some(v) => *v,
                    None => *self.elems.get(&(p.local, *f as u64)).unwrap_or(&Val::Unknown),
                },
                // An indexed element. `elems` is the array-literal map, keyed by
                // a concrete index; a slice's or array *argument*'s elements live
                // under `indexed` instead. The two must not be confused, so the
                // `indexed` lookup is tried first and only for a local that *is*
                // one.
                Proj::Index(k) => match self.indexed.get(&p.local) {
                    Some(s) if s.poisoned => Val::Unknown,
                    Some(s) => match s.elems.get(k) {
                        Some(v) => Val::Sym(*v, Sign::of_bool(s.elem_signed)),
                        // Not read yet. `get` takes `&self` and so cannot create
                        // the element; the operand path goes through
                        // `read_indexed`, which can, and does so before this
                        // is reached. Answering `Unknown` here is the fallback
                        // for a caller that did not.
                        None => Val::Unknown,
                    },
                    // A field *inside* an element whose element is an aggregate:
                    // `[o.i, o.j][0].v` is `_2[_5].0`, an index then a field. The
                    // chain after the index is what names the leaf, and it is
                    // keyed in `elem_parts` in this order. Tried before the
                    // field-path store so `a[0].v` cannot be answered by a
                    // differently ordered `a.v[0]`.
                    //
                    // The trailing field steps are consumed here (`i` advances past
                    // them): letting the loop run on would re-read `Field(0)`
                    // against the local and replace the leaf just found with the
                    // whole element, which is the wrong value this arm exists to
                    // avoid.
                    None if p.proj.len() > i + 1 => {
                        let inner = match field_steps(&p.proj[i + 1..]) {
                            Some(chain) if !chain.is_empty() => chain,
                            _ => return Val::Unknown,
                        };
                        // No poison gate: `poison_elems` cleared this map, and a
                        // pinned write after the poison re-populated exactly its
                        // index, so an entry here is always a value the body
                        // established. The array-wide marker would only hide a leaf
                        // that *is* known (`a[i].v = 7; a[0].v = 9; a[0].v`).
                        let v = *self
                            .elem_parts
                            .get(&(p.local, *k, inner.clone()))
                            .unwrap_or(&Val::Unknown);
                        i += inner.len();
                        v
                    }
                    // An element of an array reached through a *field path*: `o.a[0]` is keyed
                    // by `(local, the field chain before the index, index)`. The path form is
                    // tried first; a whole-local array has an empty chain, which is the plain
                    // `o[0]` case the `elems` map below answers. Only an element this run
                    // explicitly wrote is served; a path no write reached is `Unknown`, never a
                    // seed or a literal, so `o.a[0]` cannot read a value the body never stored.
                    None => {
                        let chain = field_steps(&p.proj[..i]).unwrap_or_default();
                        if chain.is_empty() {
                            // A whole-local array (an array literal): the plain `elems` map
                            // keeps answering it, exactly as before.
                            *self.elems.get(&(p.local, *k)).unwrap_or(&Val::Unknown)
                        } else {
                            *self.elems_path.get(&(p.local, chain, *k)).unwrap_or(&Val::Unknown)
                        }
                    }
                },
                // `(*_1)[_2]` — a subscript that is a local. The element is
                // looked up by the index's *value*: a constant index names one
                // element, and a symbolic index names none the run can pin, so it
                // reads `Unknown` rather than an arbitrary element. Reading an
                // arbitrary element would make `xs[i]` a different value per
                // read, which is a wrong proof waiting to happen.
                Proj::IndexVar(li) => {
                    let sym = match self.locals.get(li) {
                        Some(Val::Sym(v, _)) => Some(*v),
                        _ => None,
                    };
                    match sym.and_then(|v| smt::evaluate(v, |_| None)) {
                        Some(k) => match self.indexed.get(&p.local) {
                            Some(s) if s.poisoned => Val::Unknown,
                            Some(s) => {
                                let sign = Sign::of_bool(s.elem_signed);
                                s.elems.get(&k).map(|v| Val::Sym(*v, sign)).unwrap_or(Val::Unknown)
                            }
                            // A field inside an element: `_2[_5].0`. Same shape as
                            // the constant-index case above, with the index pinned
                            // to `k` by the subscript's own value.
                            None if p.proj.len() > i + 1 => {
                                let inner = match field_steps(&p.proj[i + 1..]) {
                                    Some(chain) if !chain.is_empty() => chain,
                                    _ => return Val::Unknown,
                                };
                                let v = *self
                                    .elem_parts
                                    .get(&(p.local, k, inner.clone()))
                                    .unwrap_or(&Val::Unknown);
                                i += inner.len();
                                v
                            }
                            None => {
                                let chain = field_steps(&p.proj[..i]).unwrap_or_default();
                                if chain.is_empty() {
                                    *self.elems.get(&(p.local, k)).unwrap_or(&Val::Unknown)
                                } else {
                                    *self
                                        .elems_path
                                        .get(&(p.local, chain, k))
                                        .unwrap_or(&Val::Unknown)
                                }
                            }
                        },
                        // A symbolic subscript: `get` takes `&self`, so it cannot
                        // create the elements the chain needs. The operand path
                        // goes through `read_indexed`, which can, and does so
                        // first; this is the fallback for a caller that did not.
                        None => Val::Unknown,
                    }
                }
                Proj::Deref => {
                    // The frontend does not track aliasing, so a dereference is
                    // only meaningful when the pointee *is* the local: `_1` is the
                    // `&Config` argument and `*_1` is the `Config` it names, which
                    // the executor already holds under `_1` because `Ty::Ref` is
                    // modelled as its referent.
                    //
                    // `i == 0` is load-bearing. A deref that follows a projection
                    // -- `*(_1.0)`, a field that is itself a reference -- is a
                    // *different* pointee, and `deref_ok` says nothing about it
                    // (it is keyed on the local, and the local's referent is not
                    // the field's). Letting that through would read the field as
                    // though it were the argument's referent, which is a wrong
                    // value rather than a missing one.
                    // A reference to a slice *element* (`slice::first`/`get`):
                    // `*_2` names the element the reference was built from, so it
                    // reads the slice's own element variable rather than a fresh
                    // one. This is checked *before* the `deref_ok` gate, because
                    // the reference is a local the call produced, not an argument,
                    // and the store is authoritative for it. `unwrap` moves the
                    // payload out and records the element under the destination
                    // local, so the lookup is by this local.
                    if i == 0 {
                        if let Some(id) = self.slice_elem_ref.get(&p.local) {
                            let read = |(sl, k): ElemRef| -> Option<Val> {
                                let s = self.indexed.get(&sl)?;
                                if s.poisoned {
                                    return Some(Val::Unknown);
                                }
                                let sign = Sign::of_bool(s.elem_signed);
                                s.elems.get(&k).map(|v| Val::Sym(*v, sign))
                            };
                            return eval_elem_id(id, &read).unwrap_or(Val::Unknown);
                        }
                        // A `Box`'s deref: `_3` was built from a box's field 0, so
                        // `*_3` is the boxed value the executor stored at `new`.
                        if let Some(&boxl) = self.box_refs.get(&p.local) {
                            return self.boxed.get(&boxl).copied().unwrap_or(Val::Unknown);
                        }
                    }
                    if i != 0 || !self.deref_ok.contains_key(&p.local) {
                        return Val::Unknown;
                    }
                    i += 1;
                    continue;
                }
                Proj::Downcast(v) => {
                    if !modelled {
                        return Val::Unknown;
                    }
                    // The downcast *and* the payload field it addresses are one
                    // step: `((_2 as Some).0)`. Both projections are consumed
                    // here, so the loop must skip the `Field(0)` as well --
                    // letting it run would look the payload up in the tuple map
                    // and replace a good value with `Unknown`. Anything other
                    // than a lone payload field is a shape the model does not
                    // produce, so it reads as unknown rather than walking on.
                    if !matches!(p.proj.get(i + 1), Some(Proj::Field(0)) | None) {
                        return Val::Unknown;
                    }
                    i += 1;
                    self.payloads.get(&(p.local, *v)).map(|(val, _)| *val).unwrap_or(Val::Unknown)
                }
            };
            i += 1;
        }
        cur
    }

    pub(super) fn set(&mut self, p: &Place, v: Val) {
        // A write through a reference (`(*_2).0 = v`) belongs to the place `_2`
        // addresses, not to `_2`; resolving here is what makes the write and the
        // read of the target meet in one store.
        let resolved = self.resolve(p);
        let p = &resolved;
        // A write through a `Box` pointer: `*b = v` lowers to `(*_b) = v`, and `*b`
        // reads `boxed[boxl]` (see the read arm above). Without this arm the write was
        // dropped and a later `*b` returned the value the box held at `new` -- a stale
        // read, so `requires: *b == 0` / `ensures: ret == 0` was proved against a body
        // that returns 7.
        if p.proj.as_slice() == [Proj::Deref] {
            if let Some(&boxl) = self.box_refs.get(&p.local) {
                // Keep the box's field-0 pointer token across the forget: `forget_parts`
                // would drop it, and the read's own null check (`(_1.0) as *const u8` ->
                // `Eq(.., 0)`) then reads `Unknown`, so the read is `unmodelled assert`.
                // The token is the box's *pointer*, not a part of the boxed value.
                // Forget the *old* boxed value's parts and value first, THEN store the
                // new one: `forget_parts` also does `boxed.remove(boxl)`, so inserting
                // before it erased the value the write just produced (`*b = 7` left the
                // box empty and a later `*b` read `Unknown`). The field-0 pointer token
                // is restored after, since `forget_parts` drops it too.
                let tok = self.fields.get(&(boxl, 0)).copied();
                self.forget_parts(boxl);
                self.boxed.insert(boxl, v);
                if let Some(t) = tok {
                    self.fields.insert((boxl, 0), t);
                }
                return;
            }
        }
        // A write to the *whole* referent through a reference -- `(*_1) = v`, how
        // `*v = 5` lowers for `v: &mut u8` -- is a whole-place write to `_1`,
        // because `Ty::Ref` is modelled as its referent (`_1` *is* the value
        // `*_1` names). Stripping the lone deref here lets it share the whole-place
        // arm below. Only a lone deref of a deref-ok local qualifies: `(*_1)[0] = v`
        // and `(*_1).0 = v` keep their projection and reach their own arms, and a
        // deref of a local with no recorded referent stays unresolved.
        //
        // This strip was missing, and its absence was a false proof: `*v = 5; *v`
        // on a `&mut u8` dropped the write, the read returned the seed, and
        // `requires: v == 0` / `ensures: ret == 0` was **proved** against a body
        // that returns 5.
        let stripped;
        let p = if p.proj.as_slice() == [Proj::Deref] && self.deref_ok.contains_key(&p.local) {
            stripped = Place { local: p.local, proj: Vec::new() };
            &stripped
        } else {
            p
        };
        if p.proj.is_empty() {
            // A whole-place assignment replaces the value *and* every part of it
            // the environment holds separately. The field, element, payload and
            // tag maps are keyed by local and are not touched by a plain
            // `locals` write, so leaving them would let a later read of `c.x`
            // return the value the argument *had* -- which is how `c = d; c.x`
            // proved `ret == c.x` against the stale `c.x`. A derived part of a
            // value that is no longer there is a wrong value, not a missing one,
            // so the parts are dropped here rather than read later.
            //
            // `Val::Agg` is the exception, and it is load-bearing: an aggregate
            // rvalue (`_0 = (a, b)`, or the `(result, overflowed)` tuple of a
            // `checked_*`) *writes its parts itself* inside `eval_rvalue` and
            // then hands back `Val::Agg` as the local's value. Clearing here
            // would delete the parts that were just written, which turns a
            // modelled tuple back into an unknown one.
            if !matches!(v, Val::Agg) {
                self.forget_parts(p.local);
            }
            self.whole_writes.insert(p.local);
            self.locals.insert(p.local, v);
            return;
        }
        match p.proj.as_slice() {
            [Proj::Field(i)] => {
                self.fields.insert((p.local, *i), v);
                self.retag_field(p.local, *i, v);
                // A write to the aggregate `o.i` makes every nested path through it
                // describe a value that is no longer there. `o.i.v` is seeded
                // separately, so leaving it would let a later read return the
                // pre-write leaf -- the same stale-part hole the whole-local write
                // closes, one level down.
                self.forget_nested_under(p.local, &[*i]);
            }
            // An element write to a slice or array argument has to land in the
            // *same* store the read consults. Writing it to `elems` -- the
            // array-literal map -- left the read looking at the seeded value, so
            // `a[0] = 0; a[i]` proved `ret == a[i]` against the pre-write `a[0]`:
            // a false contract, proved.
            [Proj::Index(i)] => self.write_elem(p.local, *i, v),
            // `_1[_2] = v` -- a symbolic subscript. Only a constant index has a
            // per-index slot; a symbolic one would have to update every element
            // the chain could select, which this store does not model, so it
            // poisons instead of guessing.
            [Proj::IndexVar(li)] | [Proj::Deref, Proj::IndexVar(li)] => match self.locals.get(li) {
                Some(Val::Sym(x, _)) => match smt::evaluate(*x, |_| None) {
                    Some(k) => self.write_elem(p.local, k, v),
                    None => self.poison_elems(p.local),
                },
                _ => self.poison_elems(p.local),
            },
            // `(*_1)[0] = v` -- how a write to a `&mut [T]` or `&mut [T; N]`
            // argument lowers. The deref is transparent for an argument, so the
            // element belongs to the same store `read_indexed` consults.
            [Proj::Deref, Proj::Index(i)] => self.write_elem(p.local, *i, v),
            // `(*_1).0 = v` -- how a write to a field through a `&mut` argument
            // lowers. `resolve` has already collapsed `(*_1).0` to `_1.0` when the
            // argument is one, so this arm is reached only for a reference *local*
            // whose target is not recorded, and the field belongs to the same
            // store the read consults.
            //
            // This arm was missing, and its absence was a false proof, not a lost
            // proof: `c.lo = 5; c.lo` on a `&mut Config` dropped the write, the
            // read returned the *seed*, and `requires: c.lo == 0` / `ensures: ret
            // == 0` was **proved** against a body that returns 5.
            [Proj::Deref, Proj::Field(i)] => {
                self.fields.insert((p.local, *i), v);
                self.retag_field(p.local, *i, v);
                self.forget_nested_under(p.local, &[*i]);
            }
            // A nested write through a reference: `((*_1).0).0 = v` falls to the
            // catch-all below, which strips the leading deref before building the
            // chain. A deref followed by something that is *not* all fields (an
            // index, a downcast) must reach that same catch-all rather than being
            // swallowed here, or an indexed local would be left stale instead of
            // poisoned.
            [Proj::Downcast(variant), Proj::Field(0)] | [Proj::Downcast(variant)] => {
                self.payloads.insert((p.local, *variant), (v, 0));
            }
            // A nested field write: `((_1.0).0) = v`. Keyed by the whole chain, so
            // it lands in the same store the nested read consults. A chain that is
            // not all field projections (an index, a downcast) is left to the
            // catch-all, which poisons an indexed local rather than guessing.
            // `a[0].v = 7` -- a leaf inside an element of a whole-local array or
            // tuple, which lowers to `(_1[_3].0: u8) = 7`. No arm above covers an
            // index followed by fields, so the write reached no store the read
            // consults and the literal's old leaf survived: the false `ret == 3`
            // was **proved** against a body returning 7. The index has to be
            // pinnable for the same reason the element arms above require it.
            [Proj::Index(k), fields @ ..] => {
                if let Some(chain) = field_steps(fields) {
                    if !chain.is_empty() {
                        self.write_elem_part(p.local, *k, &chain, v);
                        return;
                    }
                }
                self.poison_elems(p.local);
            }
            [Proj::IndexVar(li), fields @ ..] => {
                let index = match self.locals.get(li) {
                    Some(Val::Sym(x, _)) => smt::evaluate(*x, |_| None),
                    _ => None,
                };
                match index
                    .and_then(|k| field_steps(fields).filter(|c| !c.is_empty()).map(|c| (k, c)))
                {
                    Some((k, chain)) => self.write_elem_part(p.local, k, &chain, v),
                    // A symbolic subscript the run cannot pin may hit any element,
                    // so none of their leaves can be trusted afterwards.
                    None => self.poison_elems(p.local),
                }
            }
            // `(*_1)[0].v = 7` and `((*_1)[0].0).v = 7` -- the same leaf through a
            // `&mut [T; N]` argument. `resolve` has already collapsed the leading
            // deref when the argument is one, so these are reached only for a
            // reference local with no recorded target; the element and its leaf
            // still belong to this local's store, so they go to the same key.
            [Proj::Deref, Proj::Index(k), fields @ ..] => {
                if let Some(chain) = field_steps(fields) {
                    if !chain.is_empty() {
                        self.write_elem_part(p.local, *k, &chain, v);
                        return;
                    }
                }
                self.poison_elems(p.local);
            }
            [Proj::Deref, Proj::IndexVar(li), fields @ ..] => {
                let index = match self.locals.get(li) {
                    Some(Val::Sym(x, _)) => smt::evaluate(*x, |_| None),
                    _ => None,
                };
                match index
                    .and_then(|k| field_steps(fields).filter(|c| !c.is_empty()).map(|c| (k, c)))
                {
                    Some((k, chain)) => self.write_elem_part(p.local, k, &chain, v),
                    None => self.poison_elems(p.local),
                }
            }
            rest => {
                if let Some(chain) = field_chain(rest) {
                    self.forget_nested_under(p.local, &chain);
                    self.nested.insert((p.local, chain), v);
                    return;
                }
                // An element of an array reached through a field path: `(_1.0)[k] = v`. The
                // whole projection is the key, so `o.a[0]` and `o.b[0]` cannot collide. The
                // write replaces that element and leaves the siblings; the element's *type*
                // was not seeded, so a read of an element this run did not write stays
                // `Unknown` rather than inventing a value.
                if let [fields @ .., last] = rest {
                    let index = match last {
                        Proj::Index(k) => Some(*k),
                        // A symbolic subscript is only writable when the run can pin its
                        // value; otherwise the store cannot say which element changed, so the
                        // whole path is dropped rather than left stale.
                        Proj::IndexVar(li) => match self.locals.get(li) {
                            Some(Val::Sym(x, _)) => smt::evaluate(*x, |_| None),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(chain) = field_steps(fields) {
                        if !chain.is_empty() {
                            match index {
                                Some(k) => {
                                    self.write_elem_at(p.local, chain, k, v);
                                    return;
                                }
                                None => {
                                    self.elems_path.retain(|(l, c, _), _| {
                                        *l != p.local || c.as_slice() != chain.as_slice()
                                    });
                                    return;
                                }
                            }
                        }
                    }
                }
                // A shape the arms above do not cover. `*a = v` (a whole-store
                // write through a `&mut [T; N]`) would need a new store, so it is
                // dropped. For an indexed local that leaves the store describing a
                // value that is no longer there, so it is poisoned rather than left
                // stale -- and `poison_elems` records the write, so a `&mut` caller
                // sees the poison rather than its pre-call elements.
                if self.indexed.contains_key(&p.local) {
                    self.poison_elems(p.local);
                }
            }
        }
    }

    /// Drop every part of `local` the environment holds separately from the
    /// local's own value: fields, elements, payloads and the enum tag.
    ///
    /// Called when the local is overwritten as a whole, because the parts then
    /// describe a value that is no longer there. The *length* of an indexed local
    /// is kept: it is a property of the type, not of the value, so a reassigned
    /// array still has its `N`.
    /// Drop the seeded **lengths** of the fields a write replaces.
    ///
    /// A field length describes the value stored in a field, not a permanent
    /// property of the field: `x.slice = &[]` replaces the slice, so the `usize`
    /// that `x.slice.len()` was bound to describes a value that is no longer
    /// there. Leaving it was a false proof -- `if x.slice.len() == 3 { x.slice =
    /// &[]; } x.slice.len()` returned the *entry* length on both paths, so
    /// `ensures: ret == 3` was proved against a body that returns 0. The length
    /// is dropped (a refusal, `length_of` then answers unknown) rather than
    /// recomputed: a replacement's length is known only when the replacement's
    /// metadata is, and guessing is the failure this store exists to avoid.
    fn forget_field_lens(&mut self, local: u32, prefix: &[u32]) {
        self.field_lens.retain(|(l, chain), _| *l != local || !chain.starts_with(prefix));
    }

    /// Drop every nested path through `prefix` for `local`.
    ///
    /// Called when an *intermediate* aggregate is overwritten (`o.i = ...`), so the
    /// seeded leaves under it (`o.i.v`) no longer describe the value in the store.
    /// A stale part is a wrong value, not a missing one, so it is dropped rather
    /// than read later.
    fn forget_nested_under(&mut self, local: u32, prefix: &[u32]) {
        self.nested.retain(|(l, chain), _| *l != local || !chain.starts_with(prefix));
        // The elements of an array reached through this prefix describe a value that is no
        // longer there once the intermediate aggregate is overwritten, so they are dropped too.
        // A stale element is a wrong value, not a missing one.
        self.elems_path.retain(|(l, chain, _), _| *l != local || !chain.starts_with(prefix));
        // The length of a slice stored *in* this prefix is a fact about the value
        // being overwritten, so it goes with the parts above.
        self.forget_field_lens(local, prefix);
    }

    /// Replace every *part* of an aggregate local with a fresh value.
    ///
    /// A loop that writes an aggregate -- the `RangeInclusive` a `for` loop
    /// advances through `&mut`, or a struct whose field the body assigns -- leaves
    /// its parts at the values they held at entry. The loop header must instead be
    /// an *arbitrary* value of the local's type, so each part is replaced: a word
    /// part by a fresh variable of its own width and sign (so a model that reads
    /// it, a range's `start`/`end`, still resolves), and anything the store cannot
    /// represent as a word by dropping it. Dropping is the sound direction -- a
    /// stale part is a wrong value, a missing one is a refusal.
    pub(super) fn havoc_parts(&mut self, local: u32) {
        fn refresh(v: &Val) -> Option<Val> {
            match v {
                Val::Sym(x, s) => Some(Val::Sym(smt::var(smt::bits(*x)), *s)),
                Val::Bool(_) => Some(Val::Bool(smt::var(1).eq_val(1))),
                Val::Agg | Val::Unknown => None,
            }
        }
        // A loop head is an *arbitrary* value of the local's type, so a seeded
        // field tag is no longer a fact about it: the body may have replaced the
        // field. Dropping the entry makes a later `discriminant` read `Unknown` (a
        // refusal) where keeping it would send the match down the arm the field
        // held before the loop.
        self.field_tags.retain(|(l, _), _| *l != local);
        for ((l, _), v) in self.fields.iter_mut() {
            if *l == local {
                match refresh(v) {
                    Some(nv) => *v = nv,
                    None => *v = Val::Unknown,
                }
            }
        }
        for ((l, _), v) in self.nested.iter_mut() {
            if *l == local {
                match refresh(v) {
                    Some(nv) => *v = nv,
                    None => *v = Val::Unknown,
                }
            }
        }
        for ((l, _), v) in self.elems.iter_mut() {
            if *l == local {
                match refresh(v) {
                    Some(nv) => *v = nv,
                    None => *v = Val::Unknown,
                }
            }
        }
        for ((l, _, _), v) in self.elems_path.iter_mut() {
            if *l == local {
                match refresh(v) {
                    Some(nv) => *v = nv,
                    None => *v = Val::Unknown,
                }
            }
        }
        for ((l, _, _), v) in self.elem_parts.iter_mut() {
            if *l == local {
                match refresh(v) {
                    Some(nv) => *v = nv,
                    None => *v = Val::Unknown,
                }
            }
        }
        // A payload, tag or element store has no per-word refresh this run can
        // trust, so it is dropped: an aggregate the loop wrote is now an arbitrary
        // value, and a part the store cannot re-randomise must not be readable.
        self.payloads.retain(|(l, _), _| *l != local);
        self.discriminants.remove(&local);
        self.tag_widths.remove(&local);
        // A slice-iterator cursor over this local is dropped: the header is an
        // arbitrary state, so the position is no longer a concrete index, and a
        // `next` that read an arbitrary element would be a wrong value.
        self.iters.retain(|l, it| *l != local && it.base != local);
        // A mutable-length container (`Vec`) has its length refreshed to a fresh
        // `usize`, and its elements dropped. The header is an arbitrary state, so a
        // loop that pushes must not let the *exit* edge read the entry length: an
        // inductive loop that pushes three times would otherwise prove `ret == 0`
        // for the real `ret == 3`. A slice's or array's length is fixed by the
        // caller or the type, so it is left alone -- refreshing it would be a
        // needless loss of information.
        if let Some(s) = self.indexed.get_mut(&local) {
            if s.len_mutable {
                s.len = smt::var(USIZE_WIDTH);
            }
            s.elems.clear();
            s.poisoned = true;
        }
        self.elems.retain(|(l, _), v| *l != local || !matches!(v, Val::Unknown));
    }

    pub(super) fn forget_parts(&mut self, local: u32) {
        self.fields.retain(|(l, _), _| *l != local);
        // A field *tag* describes the field of the value that is being replaced,
        // so it goes with it. Keeping it let `c = d; match c.op` read `c`'s
        // pre-copy tag -- a stale discriminant, which selects a wrong arm rather
        // than refusing.
        self.field_tags.retain(|(l, _), _| *l != local);
        self.nested.retain(|(l, _), _| *l != local);
        self.elems.retain(|(l, _), _| *l != local);
        // Elements of field-path arrays under a whole-value write describe a value that is no
        // longer there; keeping them would be a stale read of the old array.
        self.elems_path.retain(|(l, _, _), _| *l != local);
        // Every seeded field length under this local describes a value that is no
        // longer there, exactly as the field and element stores above do.
        self.forget_field_lens(local, &[]);
        // Fields *inside* an element of an aggregate literal describe a value that
        // is no longer there once the local is overwritten as a whole.
        self.elem_parts.retain(|(l, _, _), _| *l != local);
        self.poisoned_elems.remove(&local);
        self.payloads.retain(|(l, _), _| *l != local);
        self.discriminants.remove(&local);
        self.tag_widths.remove(&local);
        self.strs.remove(&local);
        self.piece_sets.remove(&local);
        self.tmpl_bytes.remove(&local);
        self.boxed.remove(&local);
        self.box_refs.remove(&local);
        self.iters.remove(&local);
        // A loop head is an *arbitrary* value of the local's type, so a seeded field
        // length is no longer a fact about it: the body may have replaced the slice
        // the length described. Dropping it is the sound direction -- a stale length
        // is a wrong value, a missing one is a refusal.
        self.forget_field_lens(local, &[]);
        // A `Vec` local overwritten as a whole place is no longer the value the
        // length and elements were tracking, so the whole entry is dropped rather
        // than kept: `v = other_vec` must not leave the old length readable. A
        // slice's entry is kept but poisoned -- its length is fixed by the caller,
        // so only its elements became unknown.
        match self.indexed.get(&local) {
            Some(s) if s.len_mutable => {
                self.indexed.remove(&local);
            }
            Some(_) => {
                let s = self.indexed.get_mut(&local).expect("checked above");
                s.elems.clear();
                s.poisoned = true;
            }
            None => {}
        }
    }

    /// Record an element write in whichever store the read for `local` consults.
    ///
    /// A slice or array argument's elements live in `indexed`; an array *literal*'s
    /// live in `elems`. The read path keys on the same distinction, so the two
    /// must agree here or a write becomes invisible to the read.
    pub(super) fn write_elem(&mut self, local: u32, index: u64, v: Val) {
        // The element is replaced whole, so every leaf the old element had goes
        // with it. Leaving one would be a stale *wrong* value: a source the
        // rebase below cannot carry (`a[0] = other[1]`, whose parts are keyed
        // index-first on `other`) would then keep the destination's pre-write
        // leaf, and a contract about it could be proved against the changed array.
        self.elem_parts.retain(|(l, k, _), _| *l != local || *k != index);
        self.nested.retain(|(l, c), _| *l != local || c.first() != Some(&(index as u32)));
        match self.indexed.get_mut(&local) {
            Some(s) => match v {
                Val::Sym(x, _) => {
                    // A slice's `last()` element is one fresh variable keyed by the
                    // `LAST_INDEX` sentinel rather than by a real index, so a write
                    // to a concrete index does not reach it through
                    // `elems.insert(index, x)`: the sentinel keeps its pre-write
                    // value and a later `last()` reads it. That is a false proof --
                    // `let before = *xs.last().unwrap(); xs[0] = 1; before ==
                    // *xs.last().unwrap()` was *proved* for a one-element slice,
                    // though the write replaced the only element. The write *can*
                    // reach the last element, so the sentinel is refreshed with the
                    // exact relationship: the last element is `x` exactly when this
                    // write's index *is* the last one (`len == index + 1`), and the
                    // old element otherwise. The sentinel is created here if the
                    // write precedes any `last()` read, so the relationship holds
                    // whichever order the body uses. An array's `last()` is the
                    // concrete `N-1` (no sentinel), so this is skipped for it.
                    if s.fixed_len.is_none() && s.elem_w != 0 {
                        let old = *s.elems.entry(LAST_INDEX).or_insert_with(|| smt::var(s.elem_w));
                        if smt::bits(old) == smt::bits(x) {
                            let is_last = smt::eq_const(s.len, index.wrapping_add(1));
                            let merged = smt::ite(is_last, x, old);
                            s.elems.insert(LAST_INDEX, merged);
                        }
                    }
                    s.elems.insert(index, x);
                }
                // An aggregate element, or an unmodelled one. The element is no
                // longer the seeded input, and this store cannot hold what it is
                // now; keeping the seed would be a stale read, so it poisons.
                _ => s.poisoned = true,
            },
            None => {
                self.elems.insert((local, index), v);
            }
        }
    }

    /// Mark every element of `local` unknown, keeping the length.
    fn poison_elems(&mut self, local: u32) {
        // A field inside an element describes an element that is no longer pinned,
        // so it goes with the elements themselves -- in *both* representations.
        // `elem_parts` and `nested` are two views of the same leaf, and a symbolic
        // write that clears one and keeps the other leaves the leaf readable through
        // the store it did not clear: `a[i] = E { v: 7 }` dropped `a[0]`'s
        // `elem_parts` entry but not its `nested` mirror, so a later element *copy*
        // (`let x = a[0]`) collected the mirror and **proved** `x.v == 3` against an
        // array whose element 0 the write may have replaced. A poisoned element has
        // no readable leaf, so neither view may survive.
        self.elem_parts.retain(|(l, _, _), _| *l != local);
        // Every `nested` entry on an array-typed local is an element mirror: its
        // chain starts with the element index (`[index, field..]`), because an array
        // has no fields of its own. So the whole set goes -- dropping a leaf is a
        // missing value, keeping one is a wrong value.
        self.nested.retain(|(l, _), _| *l != local);
        // Recorded so the call boundary can tell "the callee poisoned this array"
        // from "the callee left it alone", and drop the caller's elements in the
        // first case rather than keeping pre-call leaves.
        self.poisoned_elems.insert(local);
        match self.indexed.get_mut(&local) {
            Some(s) => s.poisoned = true,
            // A literal array written through a symbolic subscript: the whole
            // literal is unmodelled now, so its elements are dropped rather than
            // left stale.
            None => self.elems.retain(|(l, _), _| *l != local),
        }
    }

    /// Record a leaf *inside* an element of a whole-local array or tuple:
    /// `a[0].v = 7`, which lowers to `(_1[_3].0: u8) = 7`.
    ///
    /// The read for this shape consults `elem_parts`, keyed index-first, so a write
    /// that reached only `elems` (the element's own value) or no store at all left
    /// the literal's old leaf in place -- a stale *wrong* value, not a missing one,
    /// so `a[0].v = 7; a[0].v` could prove a contract about the pre-write `3`. Both
    /// keys are written, like [`Self::rebase_elem_parts`]: `elem_parts` for the
    /// `Index` spelling and `nested` for the `Field` spelling of a tuple component.
    fn write_elem_part(&mut self, local: u32, index: u64, chain: &[u32], v: Val) {
        // A leaf the write replaces makes every path *through* it stale, so those go
        // with it: keeping one would be the same wrong value this store exists to
        // avoid.
        self.elem_parts.retain(|(l, k, c), _| *l != local || *k != index || !c.starts_with(chain));
        let mut prefix = Vec::with_capacity(chain.len() + 1);
        prefix.push(index as u32);
        prefix.extend_from_slice(chain);
        self.nested.retain(|(l, c), _| *l != local || !c.starts_with(&prefix));
        self.elem_parts.insert((local, index, chain.to_vec()), v);
        self.nested.insert((local, prefix), v);
    }

    /// Mark every element of the array at `chain` under `local` unknown.
    ///
    /// A write through a returned reference whose index the run cannot pin may land
    /// on *any* element, so none of them can be trusted afterwards. Which store
    /// holds them depends on the shape: an array reached through a field path
    /// (`x.a[0]`, the field chain *before* the index) is in `elems_path`, a
    /// whole-local literal array is in `elems`, and a whole-local array *argument*
    /// is in `indexed`. All three are cleared under the path, and a whole-local
    /// array keeps its length.
    pub(super) fn poison_array_under(&mut self, local: u32, chain: &[u32]) {
        if chain.is_empty() {
            self.poison_elems(local);
        } else {
            self.elems_path.retain(|(l, c, _), _| *l != local || !c.starts_with(chain));
        }
    }

    /// Record an element of an array reached through a field path, `o.a[k] = v`.
    ///
    /// The whole path is the key, so `o.a[0]` and `o.b[0]` cannot collide. Any
    /// previous value at that element is replaced; siblings are untouched.
    fn write_elem_at(&mut self, local: u32, chain: Vec<u32>, index: u64, v: Val) {
        self.elems_path.retain(|(l, c, k), _| *l != local || *c != chain || *k != index);
        self.elems_path.insert((local, chain, index), v);
    }

    /// Re-root the parts of an aggregate operand onto one element of an array or
    /// tuple literal: `[o.i, o.j]` moves element 0's `v` leaf to `(dest, 0, [0])`.
    /// The literal path used to store only the element's own value, so a field of
    /// that element read `Unknown` and `[o.i, o.j][0].v` stayed `incomplete` --
    /// even for `[Inner { v: 3 }, Inner { v: 4 }]`, where the parts are right there.
    /// This is [`Self::rebase_parts`] for the index-first shape, and it writes two
    /// keys because the model reads the two spellings of a tuple component
    /// differently: `Proj::Field` consults `nested`, while `Proj::Index` consults
    /// `elem_parts` (a real array index does not go through `nested`).
    ///
    /// A *whole-local* source only: a nested source's parts are already keyed by a
    /// path this cannot re-key without the same order problem, and leaving those
    /// `Unknown` is a coverage gap, never a wrong value.
    /// A source that is itself an element of a whole-local array or tuple
    /// (`a[0] = other[1]`) is the same re-root, one level down: `other[1]`'s leaves
    /// are keyed index-first on `other`, and they have to move to `dest[index]`.
    /// Without it the destination kept the leaf it had before the write -- the
    /// stale value [`Self::write_elem`] now clears -- so the assignment was a
    /// missing *write* rather than a missing read.
    pub(super) fn rebase_elem_parts(&mut self, src: &Place, dest: u32, index: u64) -> bool {
        let src = self.resolve(src);
        // A whole-local source, or an element of one. The latter's parts are keyed
        // by the source's own index, which is what makes them re-keyable here.
        if src.proj.len() == 1 || matches!(src.proj.as_slice(), [Proj::Deref, _]) {
            if let Some(sk) = self.elem_index_of(&src.proj) {
                let s = src.local;
                let leaves: Vec<(Vec<u32>, Val)> = self
                    .elem_parts
                    .iter()
                    .filter(|((l, k, _), _)| *l == s && *k == sk)
                    .map(|((_, _, c), v)| (c.clone(), *v))
                    .collect();
                let nested: Vec<(Vec<u32>, Val)> = self
                    .nested
                    .iter()
                    .filter(|((l, c), _)| *l == s && c.first() == Some(&(sk as u32)))
                    .map(|((_, c), v)| (c[1..].to_vec(), *v))
                    .collect();
                let moved = !leaves.is_empty() || !nested.is_empty();
                // The element being written replaces whatever leaf it had: a leaf
                // the new source does not carry must not survive from the old one,
                // which would be a stale *wrong* value rather than a missing one.
                self.elem_parts.retain(|(l, k, _), _| *l != dest || *k != index);
                self.nested.retain(|(l, c), _| *l != dest || c.first() != Some(&(index as u32)));
                for (chain, v) in leaves.into_iter().chain(nested) {
                    self.elem_parts.insert((dest, index, chain.clone()), v);
                    let mut prefix = vec![index as u32];
                    prefix.extend_from_slice(&chain);
                    self.nested.insert((dest, prefix), v);
                }
                return moved;
            }
        }
        if !src.proj.is_empty() {
            return false;
        }
        let s = src.local;
        // The element being written replaces whatever leaf it had: a leaf the new
        // source does not carry must not survive from the old one, which would be a
        // stale *wrong* value rather than a missing one.
        self.elem_parts.retain(|(l, k, _), _| *l != dest || *k != index);
        self.nested.retain(|(l, chain), _| *l != dest || chain.first() != Some(&(index as u32)));
        let mut moved = false;
        let fields: Vec<(u32, Val)> =
            self.fields.iter().filter(|((l, _), _)| *l == s).map(|((_, k), v)| (*k, *v)).collect();
        for (k, v) in fields {
            self.elem_parts.insert((dest, index, vec![k]), v);
            self.nested.insert((dest, vec![index as u32, k]), v);
            moved = true;
        }
        let nested: Vec<(Vec<u32>, Val)> = self
            .nested
            .iter()
            .filter(|((l, _), _)| *l == s)
            .map(|((_, chain), v)| (chain.clone(), *v))
            .collect();
        for (chain, v) in nested {
            let mut key = vec![index as u32];
            key.extend(chain.iter().copied());
            self.elem_parts.insert((dest, index, chain), v);
            self.nested.insert((dest, key), v);
            moved = true;
        }
        moved
    }

    /// Record the payload of a modelled `Option`, with its width.
    ///
    /// The width is what `discriminant` and the payload read are sized by. It is
    /// the operand width, because `checked_add` on a `u8` produces a `u8`
    /// payload: sizing it from the destination would size it from the
    /// `Option<u8>` local.
    /// The seeded tag of an *enum-typed field* a place denotes, if any.
    ///
    /// The place must resolve to `(local, [Field(i)])` -- one field of one local,
    /// after the transparent `(*_1)` of a reference argument is stripped, the same
    /// rule `length_of` and `get` apply. A longer projection is refused rather
    /// than answered with the outer field's tag: `((_1.0).1)` is a different enum,
    /// and reading the outer tag there sent a nested `match` down the wrong arm.
    pub(super) fn field_tag(&self, p: &Place) -> Option<(Var, u8)> {
        let mut p = self.resolve(p);
        if matches!(p.proj.first(), Some(Proj::Deref)) && self.deref_ok.contains_key(&p.local) {
            p.proj.remove(0);
        }
        match p.proj.as_slice() {
            [Proj::Field(i)] => self.field_tags.get(&(p.local, *i)).copied(),
            _ => None,
        }
    }

    /// Keep an enum-typed field's *tag* in step with a write to the field.
    ///
    /// A struct field's value and its discriminant are two entries in this
    /// environment, and a write that updated only the value left the seeded tag
    /// behind: `c.op = Op::B; match c.op` then took the arm for the tag the field
    /// held *before* the write. That is a wrong verdict in both directions -- the
    /// true postcondition refuted and the false one proved -- because the arm a
    /// `switchInt` takes is the whole content of the function.
    ///
    /// A unit-only enum's value *is* its tag, so a written word is the new tag.
    /// Anything else (an unknown value, an aggregate) drops the entry, and a later
    /// `discriminant` read is `Unknown` -- a refusal, never a stale tag.
    fn retag_field(&mut self, local: u32, field: u32, v: Val) {
        let Some(&(_, w)) = self.field_tags.get(&(local, field)) else { return };
        match v {
            Val::Sym(x, _) => {
                self.field_tags.insert((local, field), (x, w));
            }
            _ => {
                self.field_tags.remove(&(local, field));
            }
        }
    }

    pub(super) fn set_payload(&mut self, local: u32, variant: u64, v: Val, width: u8) {
        self.payloads.insert((local, variant), (v, width));
    }

    /// The width of a modelled enum tag, when one was seeded for `local`.
    ///
    /// A seeded tag knows its own width (the discriminants'); a synthesised
    /// `Option` tag does not and falls back to the payload's width.
    pub(super) fn tag_width(&self, local: u32) -> Option<u8> {
        self.tag_widths.get(&local).copied()
    }

    /// The symbolic discriminant of a modelled enum local, when its tag is a
    /// symbol (a seeded argument's, or one a variant construction wrote).
    ///
    /// This is what an enum-returning function's `ret` is: the return place's tag,
    /// which `ret.is_ok()` and friends read. A tag that is not a `Val::Sym` -- an
    /// unmodelled enum -- yields `None`, so the postcondition refuses the method
    /// rather than testing a value it does not have.
    pub(super) fn tag_value(&self, local: u32) -> Option<Var> {
        match self.discriminants.get(&local) {
            Some(Val::Sym(v, _)) => Some(*v),
            _ => None,
        }
    }

    /// The width of a modelled `Option` local, from its payload.
    pub(super) fn option_width(&self, local: u32) -> Option<u8> {
        self.payloads.iter().find(|((l, _), _)| *l == local).map(|(_, (_, w))| *w)
    }

    /// Record an enum tag for a local.
    pub(super) fn set_discriminant(&mut self, local: u32, tag: Val) {
        // The width is taken from the tag's own value, so a seeded tag keeps the
        // discriminants' width its contract was checked at and a synthesised
        // `Option` tag keeps the operand's. Deriving it here rather than at each
        // read site is what keeps `discriminant` and the payload in one width.
        if let Val::Sym(v, _) = tag {
            self.tag_widths.insert(local, smt::bits(v));
        }
        self.discriminants.insert(local, tag);
    }
}

/// The field chain a projection run denotes, if every step is a field access.
///
/// `(((*_1).0).0)` has the projections `[Deref, Field(0), Field(0)]`; the deref
/// is transparent for an argument (its referent is the local itself), so the chain
/// is `[0, 0]`. A run that is not all fields -- an index, a downcast, a deref in
/// the middle -- returns `None`, because those name a different store and must not
/// be answered out of the nested one.
///
/// A *single* field is not a chain here: `[_1.0]` returns `None` so the
/// single-field store keeps answering it, and the two stores stay disjoint.
fn field_chain(proj: &[Proj]) -> Option<Vec<u32>> {
    let chain = field_steps(proj)?;
    if chain.len() < 2 {
        return None;
    }
    Some(chain)
}

/// A projection read as a chain of field indices, stripping one leading `Deref`.
///
/// `None` for any step that is not a field (an index, a downcast, a second deref): those
/// name a store the caller does not re-root. An empty chain is a whole place, which is
/// `Some(vec![])` -- the caller decides whether that is meaningful.
pub(super) fn field_steps(proj: &[Proj]) -> Option<Vec<u32>> {
    let steps = match proj.first() {
        Some(Proj::Deref) => &proj[1..],
        _ => proj,
    };
    let mut chain = Vec::with_capacity(steps.len());
    for s in steps {
        match s {
            Proj::Field(i) => chain.push(*i),
            _ => return None,
        }
    }
    Some(chain)
}
