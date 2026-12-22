//! Which body or contract a printed call name denotes.

use crate::mir::exec::loops::successors;
use crate::mir::parse::{MirFn, MirProgram, Ty};
use crate::mir::spec;
use std::collections::{BTreeMap, BTreeSet};

/// The contract of one callee, in the form the executor needs to assume it.
///
/// This is the modular half of the call story. A callee *inside* the dump is
/// inlined, so its body is executed and no assumption is made; a callee whose
/// body the dump does not contain has nothing to execute, and without a contract
/// the honest answer is `unknown`. With one, the call becomes the two obligations
/// every modular verifier uses -- prove the precondition of the arguments, assume
/// the postcondition of the result -- which is what lets a caller be verified
/// without its callee's body, and what keeps the proof from being circular: the
/// precondition is *proved*, not assumed, so assuming the postcondition is an
/// induction hypothesis rather than a restatement of the goal.
///
/// `ensures` is `None` when the callee declared no postcondition. That is not the
/// same as `ensures true`: with no postcondition there is nothing to assume, so
/// the call's result stays unknown and the path is reported rather than guessed.
/// The distinction is the difference between "the callee promises nothing" and
/// "the callee promises everything", and only the first is what an absent clause
/// means.
#[derive(Clone, Debug, Default)]
pub struct CalleeContract {
    /// The declared `requires` clauses, as source text.
    pub requires: Vec<String>,
    /// The declared `ensures` clauses, as source text.
    pub ensures: Vec<String>,
    /// The callee's parameter names, in declaration order.
    ///
    /// A callee outside the dump has no MIR, so its `debug` bindings -- the place
    /// the executor usually reads a parameter's source name from -- do not exist.
    /// The names come from the *source* signature instead, and they have to line
    /// up positionally with the call's argument list, because that is the only
    /// thing tying `requires: n <= 10` to the first argument. A callee whose
    /// signature the scanner could not read is refused rather than bound
    /// positionally to nothing, which would make every precondition vacuously
    /// true.
    pub params: Vec<String>,
    /// Whether the callee's signature was read *whole*.
    ///
    /// A signature that was not read whole cannot be bound positionally, and the
    /// return type it would have given is exactly what a `ret` clause needs to be
    /// signed correctly. A wrapped return type (`fn ext() ->` then `i8;`) leaves the
    /// return unreadable, and treating that as unsigned let a caller test
    /// `ext() < 0`, take the unsigned branch, and verify a postcondition that does
    /// not hold. Refusing the call is the only answer that does not guess.
    pub sig_readable: bool,
    /// The parameter names whose types are signed, for comparison signedness.
    pub signed: BTreeSet<String>,
    /// Whether the return type is signed, for a postcondition comparison.
    pub ret_signed: bool,
}

/// The contracts of the callees a function may call.
///
/// Resolution is delegated to [`spec::Specs::resolve`], so a contract keyed by an
/// `impl`'s location and one keyed by a source path are both found by the same
/// rule the frontend already uses to attach a contract to its function. A name
/// that resolves to a function the dump *does* contain is answered `None`: the
/// body is there, and inlining it is strictly more precise than assuming a
/// contract about it.
pub struct CalleeEnv<'a> {
    /// The dump, consulted only to tell "has a body here" from "does not".
    pub(super) prog: &'a MirProgram,
    /// The contracts read from the source.
    specs: &'a spec::Specs,
    /// For each function index, a map from each block that holds a back edge (a
    /// jump to a block that appears no later in layout order) to the *header* that
    /// edge returns to.
    ///
    /// The unwind bound counts *these* rather than raw block entries. Counting
    /// entries to the loop header counts it once more than the loop runs (the last
    /// entry evaluates the guard and exits), so `unwind: N` rejected a loop that
    /// runs exactly `N` times. The latch is executed once per iteration, which is
    /// the quantity the bound is about. Precomputed because it is consulted on
    /// every state and `is_latch` is a hot path.
    ///
    /// The value is the *header*, not just a flag, so the counter can be keyed by
    /// the loop rather than by the source block. A loop whose body branches can
    /// reach its header from two different latches (two `continue`s, or an `if`
    /// whose arms both loop); counting each block separately lets the combined
    /// iteration count exceed a declared bound while neither block's own count
    /// does. Keying by the header merges them, so `unwind: N` means `N` iterations
    /// of the *loop*, however the body reaches the back edge.
    latches: BTreeMap<usize, BTreeMap<usize, usize>>,
}

impl<'a> CalleeEnv<'a> {
    /// Build for one program and its specs.
    pub fn new(prog: &'a MirProgram, specs: &'a spec::Specs) -> Self {
        let mut latches: BTreeMap<usize, BTreeMap<usize, usize>> = BTreeMap::new();
        for (i, f) in prog.fns.iter().enumerate() {
            let position: BTreeMap<usize, usize> =
                f.blocks.iter().enumerate().map(|(k, b)| (b.id, k)).collect();
            let mut set = BTreeMap::new();
            for b in &f.blocks {
                let Some(&from) = position.get(&b.id) else { continue };
                // The earliest backward target is the loop header, matching
                // `detect_loop`'s choice so the two agree on which loop a latch
                // belongs to.
                let mut header: Option<usize> = None;
                for t in successors(&b.term) {
                    if position.get(&t).is_some_and(|&to| to <= from) {
                        match header {
                            Some(h) if position[&h] <= position[&t] => {}
                            _ => header = Some(t),
                        }
                    }
                }
                if let Some(h) = header {
                    set.insert(b.id, h);
                }
            }
            latches.insert(i, set);
        }
        CalleeEnv { prog, specs, latches }
    }

    /// The loop header `block` of `func` returns to, if `block` holds a back edge.
    pub(super) fn latch_header(&self, func: usize, block: usize) -> Option<usize> {
        self.latches.get(&func).and_then(|m| m.get(&block)).copied()
    }

    /// The contract for a call, or `None` when there is none to assume.
    ///
    /// `None` covers three different situations and the caller does not need to
    /// tell them apart, because each has the same right answer: the callee's body
    /// is in the dump (inline it), the callee has no contract (report the call as
    /// unmodelled), or the name resolves to nothing at all (the same).
    pub fn get(&self, name: &str) -> Option<CalleeContract> {
        if resolve_callee(self.prog, name).is_some() {
            return None;
        }
        let c = self.specs.resolve(name)?;
        Some(CalleeContract {
            requires: c.requires.clone(),
            ensures: c.ensures.clone(),
            sig_readable: c.slots.is_some(),
            params: c.params.iter().map(|(n, _)| n.clone()).collect(),
            signed: c
                .params
                .iter()
                .filter(|(_, t)| t.is_signed())
                .map(|(n, _)| n.clone())
                .collect(),
            ret_signed: c.ret.as_ref().map(|t| t.is_signed()).unwrap_or(false),
        })
    }

    /// The declared struct layouts, read from the same source as the contracts.
    ///
    /// The `drop` handler needs these to decide whether an aggregate has drop glue
    /// in a field: the MIR carries no field types for a `drop` terminator, so the
    /// layout has to come from the source, exactly as a contract's field access
    /// does.
    pub fn structs(&self) -> &BTreeMap<String, spec::StructDef> {
        &self.specs.structs
    }
}

/// The base type name of a path segment, with generic arguments and an
/// `impl`-projection wrapper stripped: `Vec2` → `Vec2`, `G::<T>` → `G`,
/// `<S2 as T2>` → `S2`, `core::num::<impl u8>` → `u8`.
///
/// rustc prints a method's *definition* with the type it is implemented for
/// wrapped in `<impl …>` and a *call* with that type bare, so the two have to be
/// cut to the same shape before they can be compared.
/// A call's *trailing* generic arguments, removed: `V::bad::<u8>` -> `V::bad`.
///
/// Only the trailing group is stripped, and only when it is balanced. A projection
/// like `value::de::<impl Value>::invalid_type` carries a `<…>` in the *middle*,
/// which is part of the receiver, so a plain `split("::<")` would cut the name at
/// the projection instead of at the arguments.
fn strip_trailing_generics(s: &str) -> &str {
    let s = s.trim_end();
    if !s.ends_with('>') {
        return s;
    }
    let mut depth = 0i32;
    for (i, c) in s.char_indices().rev() {
        match c {
            '>' => depth += 1,
            '<' => {
                depth -= 1;
                if depth == 0 {
                    let head = &s[..i];
                    return head.strip_suffix("::").unwrap_or(head);
                }
            }
            _ => {}
        }
    }
    s
}

pub(super) fn base_type(s: &str) -> String {
    let s = s.trim();
    if let Some(rest) = s.split("<impl ").nth(1) {
        return rest.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
    }
    let s = match s.strip_prefix('<') {
        Some(rest) => rest.split(" as ").next().unwrap_or(rest),
        None => s,
    };
    let s = s.split("::<").next().unwrap_or(s);
    let s = s.split('<').next().unwrap_or(s);
    s.rsplit("::").next().unwrap_or(s).trim().to_string()
}

/// The type a method call is made on: `Vec2` in `Vec2::push`, `G` in
/// `G::<T>::walk`, `S2` in `<S2 as T2>::go`.
pub(super) fn call_type(name: &str) -> Option<String> {
    // The receiver is what precedes the *method*, so the arguments have to go first:
    // `V::bad::<u8>` splits at the last `::` as `V::bad`, whose last segment is
    // `bad` -- the method, not the receiver -- and every turbofish call to a local
    // method then resolved to no candidate at all.
    Some(base_type(strip_trailing_generics(name).rsplit_once("::")?.0))
}

/// The `self` type of an *instance* method, read from its receiver's declared
/// type.
///
/// rustc prints a method's *definition* as `<impl at FILE:L:C: L:C>::m`, which
/// names no type, but an instance method's receiver is the first argument and its
/// `debug` binding is literally `self`, so that local's declared type names the
/// type the method is implemented for (`&Vec2` gives `Vec2`).
///
/// A *static* associated function has no `self`, so it has no `debug self`
/// binding and this returns `None`. The distinction matters: a static
/// `Foo::m(x: Vec2)`'s first parameter is an ordinary argument, and reading it as
/// a receiver would let a call to an *external* `Vec2::m` resolve to `Foo::m` --
/// answering a call from the wrong body, which is a false proof. A free function
/// has no `self` either and is also `None`, so callers distinguish the two by the
/// definition name (see [`impl_self_loc`]).
fn method_self_type(f: &MirFn) -> Option<String> {
    let self_local =
        f.debug_bindings.iter().find_map(|(n, l)| (n == "self").then_some(*l).flatten())?;
    let ty = f.locals.get(&self_local)?;
    let inner = match ty {
        Ty::Ref(inner) => inner.as_ref(),
        other => other,
    };
    match inner {
        Ty::Other(s) => Some(base_type(s)),
        _ => None,
    }
}

/// The `(line, column)` of the `impl` block a method belongs to, from its
/// definition name `<impl at FILE:L:C: L:C>::m`, or `None` for a free function.
///
/// This is the identity rustc gives a method that is *not* its `self` type: a
/// static associated function's receiver is absent, so the only thing tying it to
/// a type is the `impl` block it was written in, and that block is named by
/// location. See [`method_owner_type`].
fn impl_self_loc(f: &MirFn) -> Option<(usize, usize)> {
    if !f.name.contains("<impl at") {
        return None;
    }
    // The *snapshot* line: `impl_owners`/`impl_traits` are keyed by it, and for a
    // crate with module files that is not the line rustc printed. See
    // [`MirFn::impl_snap`].
    f.impl_snap
}

/// The owner type of a method's `impl`, read from the source via the location in
/// its definition name, or `None` when that cannot be established.
///
/// An instance method's `self` type already names the type it is implemented for,
/// but a *static* associated function has no `self` to read, so its owner is only
/// known from the `impl` block's own source line. `None` here means the call
/// cannot be matched to this method by type, so the safe direction is to refuse
/// the call rather than answer it from a body that may not be the one named.
fn method_owner_type(prog: &MirProgram, f: &MirFn) -> Option<String> {
    let loc = impl_self_loc(f)?;
    prog.impl_owners.get(&loc).cloned()
}

/// The trait a *call* names, as the path between `as` and `>`, or `None` when the
/// call is not a trait call.
///
/// `Some("std::convert::From")` for `<u16 as std::convert::From<u8>>::from`,
/// `Some("From")` for `<u16 as From<u8>>::from`, and `None` for an inherent call
/// like `Vec2::push` or `<impl at …>::m`. The ` as `-delimited projection is what
/// rustc prints for a trait method call, so the trait path is read there and
/// nowhere else -- a bare `Type::m` has no trait to compare.
pub(super) fn call_trait_path(name: &str) -> Option<String> {
    let after = name.rsplit_once(" as ")?.1;
    let (trait_ty, _) = after.split_once(">::")?;
    Some(trait_ty.split_once('<').map(|(t, _)| t).unwrap_or(trait_ty).trim().to_string())
}

/// The trait *arguments* a call instantiates, as written: `u8` for
/// `<u16 as From<u8>>::from`, `Option<u8>` for `<W as Wrap<Option<u8>>>::get`, and
/// `None` for a call with no generic arguments (`<Foo as Trait>::m`) or one that is
/// not a trait call.
///
/// A `From<Local>` impl and the library's `From<u8>` impl share both the trait path
/// (`From`) and the owner (`u16`), so the *argument* is the only thing separating
/// them, and it is what a call to the wrong one would answer from. Returning the
/// whole list (`From<u8, u8>` gives `u8, u8`) keeps the identity exact rather than
/// sampling the first parameter. See [`trait_candidate_admits`].
///
/// The argument is read with [`crate::mir::spec::angle_inner`], the same balanced
/// reader the `impl` side uses, so the two spellings are compared as written. A
/// "strip trailing `>`" reading would cut *every* closing bracket off a nested
/// argument (`Wrap<Option<u8>>` -> `Option<u8`), which no impl's balanced reading
/// equals, so a call to such a trait would be refused -- a lost proof.
pub(super) fn call_trait_args(name: &str) -> Option<String> {
    let after = name.rsplit_once(" as ")?.1;
    // `after` is `TRAIT<…>>::method`; the first `>::` closes the trait's own
    // argument list and the projection, so the text before it is the trait as
    // written. See [`crate::mir::spec::angle_inner`] for the balanced read.
    let (trait_ty, _) = after.split_once(">::")?;
    let inner = crate::mir::spec::angle_inner(trait_ty)?;
    (!inner.is_empty()).then(|| inner.to_string())
}

/// Whether a local method candidate may answer a *trait* call.
///
/// `want` is the trait path the call names (`std::convert::From`); `have` is the
/// path the candidate's own `impl` block implements, read from the source, or
/// `None` for an inherent `impl`. `want_args`/`have_args` are the two sides'
/// generic arguments as written (`u8` for both sides of `<u16 as From<u8>>::from`
/// against `impl From<u8> for u16`), or `None` when a side names none.
///
/// The rule is an identity match, not a suffix match. rustc prints a trait in a
/// call as its *shortest crate-unique* path, so a bare `Trait` in the dump names
/// this crate's crate-root trait only when the crate declares one; when it does
/// not, the bare name is the shortening of the crate's *only* trait of that name
/// (or an external trait), and the candidate's module-qualified path is what
/// tells which. A suffix match would accept the unrelated `m::Trait` for a bare
/// `Trait` call -- a false proof -- so the two spellings are reconciled exactly:
///
/// * identical paths match (`std::convert::From` vs `std::convert::From`);
/// * a bare `want` (`From`) matches the candidate when the crate declares no
///   trait of that name at all, or declares exactly one, and `have` is it -- the
///   compiler would have printed that trait bare, so the candidate is the one the
///   call named;
/// * a bare `have` (`From`) matches a qualified `want` (`std::convert::From`)
///   only when the crate declares no local trait of that name, so the bare name
///   can only be the library trait -- and it is a `::`-aligned tail of `want`, so
///   the two name the same trait.
///
/// Every name match is then held to the *instantiation*. A generic trait's
/// identity is not its path alone: `impl From<Local> for u16` and the library's
/// `impl From<u8> for u16` share path, owner and method, and differ only in the
/// trait's argument, so a call to one answered from the other's body is a false
/// proof. Two written forms are compared when both sides name arguments: they must
/// be *equal*. An unknown side (`None`) is refused rather than waved through,
/// because a candidate whose arguments could not be read might be the very impl
/// the call did not name.
///
/// Everything else is refused. An inherent candidate (`have` is `None`) can never
/// answer a trait call: its method is not the trait's. That is what closes the
/// `impl MyFrom<u8> for u16` case, where the impl's *trait* differs from the
/// call's even though the method tail (`from`) matches.
///
/// A trait call with no candidate to compare against is the caller's business; an
/// exact-name match is handled before this is reached.
fn trait_candidate_admits(
    prog: &MirProgram,
    want: &str,
    have: Option<&str>,
    want_args: Option<&str>,
    have_args: Option<&str>,
) -> bool {
    let Some(have) = have else {
        return false;
    };
    let names_match = if have == want {
        true
    } else if want.contains("::") {
        // `want` is qualified, so it is not the crate-root trait. `have` may be the
        // bare tail rustc prints for the crate's *unique* trait of that name, which
        // is this same trait only when it is that one.
        crate::mir::spec::is_path_suffix(want, have)
            && local_traits_named(prog, want).is_some_and(|only| only.len() == 1 && only[0] == have)
    } else {
        // `want` is bare. rustc prints it that way for the crate's unique trait of
        // that name, or for the crate-root trait when several share the name, or for
        // an external trait it could not shorten further.
        match local_traits_named(prog, want) {
            // No local trait of that name: the bare name is an external trait. A
            // local `impl` of it is still this crate's impl of *that* trait, so it
            // may answer the call -- the instantiation check below is what keeps it
            // from answering a call to a *different* instantiation of the trait.
            None => true,
            // The crate's only trait of that name -- the one rustc prints bare.
            Some(only) if only.len() == 1 => only[0] == have,
            // Several share the name: rustc prints the crate-root one bare, and that
            // is the `have == want` case handled above.
            Some(_) => false,
        }
    };
    if !names_match {
        return false;
    }
    // The instantiation. Both sides must name the same arguments; an unreadable side
    // is refused, since it could be the impl the call did not name.
    match (want_args, have_args) {
        (Some(w), Some(h)) => args_match(w, h),
        (None, None) => true,
        _ => false,
    }
}

/// Whether a call's trait argument and a candidate `impl`'s own name the same
/// instantiation.
///
/// The two come from different places: the call's from the MIR dump, the impl's from
/// the source, and rustc prints a type with its *shortest crate-unique* path. So a
/// source `impl From<crate::Local> for u16` prints its call's argument as the bare
/// `Local`, and comparing the written forms would refuse the impl's own call. A
/// *bare* dump argument names a type unique in the crate, so a module-qualified
/// source spelling of it is that same type; a *qualified* dump argument is compared
/// exactly, so an `impl From<a::Local> for u16` cannot answer a call naming
/// `b::Local`. See [`trait_candidate_admits`].
fn args_match(want: &str, have: &str) -> bool {
    want == have || (!want.contains("::") && have.rsplit("::").next() == Some(want))
}

/// The local traits declared with the last segment `name`, as their
/// module-qualified paths; `None` when the crate declares none.
///
/// rustc prints a trait in a call as its shortest crate-unique path, so this set
/// is exactly what decides whether a bare call name is this crate's trait (and
/// which one) or must be an external trait. See [`trait_candidate_admits`].
fn local_traits_named(prog: &MirProgram, name: &str) -> Option<Vec<String>> {
    let bare = name.rsplit("::").next().unwrap_or(name);
    let hits: Vec<String> = prog
        .declared_traits
        .iter()
        .filter(|t| t.rsplit("::").next() == Some(bare))
        .cloned()
        .collect();
    (!hits.is_empty()).then_some(hits)
}

/// Whether a call's self type, method and *trait path* name a method some local
/// trait `impl` declares.
///
/// rustc prints a trait call with the trait path (`<W as From<u8>>::from`), not
/// the `impl` location, so [`resolve_callee`] cannot match it by location. The two
/// still name the same method exactly when the call's self type is the impl's
/// owner, the call's method tail is a method that impl declares, and the call's
/// trait is the impl's own trait under the identity rule of
/// [`trait_candidate_admits`] -- an unrelated same-owner trait must not match. This
/// keeps a *local* trait method from being answered by the model even when the
/// trait's name is not declared in this crate: `use std::convert::From;` plus a
/// local `impl From<u8> for W` prints its call `<W as From<u8>>::from`, whose tail
/// `from` would otherwise be modelled as `core`'s conversion -- a false proof. A
/// local `impl conv_shim::From for u16`, by contrast, does not name the call's
/// `std::convert::From`, so the library conversion is still modelled. See
/// [`try_intrinsic`].
pub(super) fn local_impl_declares(
    prog: &MirProgram,
    self_ty: &str,
    method_tail: &str,
    want: &str,
    want_args: Option<&str>,
) -> bool {
    prog.fns.iter().any(|g| {
        let Some(loc) = impl_self_loc(g) else {
            return false;
        };
        let Some(have_trait) = prog.impl_traits.get(&loc).map(String::as_str) else {
            return false;
        };
        let have_args = prog.impl_trait_args.get(&loc).map(String::as_str);
        g.name.rsplit("::").next() == Some(method_tail)
            && method_owner_type(prog, g).is_some_and(|owner| owner == self_ty)
            && trait_candidate_admits(prog, want, Some(have_trait), want_args, have_args)
    })
}

/// Resolve a call name to the function in the dump it names.
///
/// An exact match is the free-function case: rustc prints a same-crate free
/// function's call and its definition by the same bare name. Otherwise the name
/// is a qualified call (`Type::m`) whose *definition* rustc prints as
/// `<impl at …>::m`, so only the tail is shared.
///
/// The tail alone is not enough. `Vec2::push` and `Vec::<u8>::push`, or a free
/// `wrapping_add` and `core::num::<impl u8>::wrapping_add`, share a tail while
/// naming different functions, and answering such a call from the wrong body is a
/// false proof. Three guards keep that from happening:
///
/// * A call name that still carries an `impl` projection (`…::<impl u8>::…`) is a
///   `core`/`std` callee. rustc prints a *local* method call with its concrete
///   type (`Vec2::push`, `<S as T>::m`), never with `<impl`, so such a name is
///   never a same-dump call and is refused outright.
/// * A surviving candidate must be the method for the same type: an instance
///   method's `self` type must equal the call's type, and a *static* associated
///   function -- which has no `self` to read -- must have an `impl` whose owner
///   type equals the call's type. The owner is read from the source; when it
///   cannot be established the candidate is refused, because a static method's
///   tail is otherwise shared by any type (`<u16 as From<u8>>::from` would answer
///   a local `impl Foo { fn from }`, a false proof).
/// * A *trait* call must agree on the trait. The owner type is not enough: a local
///   `impl From<u8> for u16` and the standard library's `impl From<u8> for u16`
///   share both the tail `from` and the owner `u16`, so owner-matching alone let
///   the local body answer `<u16 as std::convert::From<u8>>::from`, a false proof
///   of a call the compiler resolved to the library. The call's trait path must
///   name the candidate `impl`'s own trait, and the two must instantiate it the
///   same way (see [`trait_candidate_admits`]), which the source records. An
///   *inherent* candidate never answers a trait call.
/// * A free function never matches a qualified call, because rustc prints a
///   same-crate free function's call bare -- the exact-match case above.
///
/// `None` means the call is not modelled, which the caller reports rather than
/// guesses at.
pub(super) fn resolve_callee(prog: &MirProgram, name: &str) -> Option<usize> {
    if let Some(i) = prog.fns.iter().position(|g| g.name == name) {
        return Some(i);
    }
    // A call that names an `<impl …>` projection is a *method* call, and rustc
    // prints a local method's call with the projection too:
    // `value::de::<impl Value>::invalid_type::<error::Error>`. The module path is
    // there, the type is there, and the *location* is not -- so the projection alone
    // cannot mean "a `core` callee". Refusing it left 38 of `serde_json`'s functions
    // incomplete on one unresolvable local call. What separates a local method from a
    // `core` intrinsic is the module *prefix*, which a local definition prints
    // identically (`value::de::<impl at src/value/de.rs:1385:1: 1385:13>::invalid_type`).
    // A `core` call (`core::num::<impl u8>::wrapping_add`) then finds no candidate
    // whose prefix matches and is refused exactly as before; a user crate cannot
    // declare `mod core { mod num { … } }` with an *inherent* impl of `u8` (E0116), and
    // a trait impl there prints `<u8 as core::num::T>::m` instead, so the prefix match
    // cannot hand a `core` call a local body.
    let want_prefix = name.contains("<impl ").then(|| name.split("<impl ").next().unwrap_or(""));
    // The call's method tail carries its generic arguments (`invalid_type::<error::Error>`);
    // a definition's tail never does, so they are stripped before the match.
    let tail = strip_trailing_generics(name).rsplit("::").next()?;
    let want_ty = call_type(name)?;
    // A call whose receiver is literally `Self` is made from inside a trait's
    // *default* body, where the concrete type is not known. Resolving it to the
    // right body would need the `Self` type the enclosing call was made with,
    // which this resolver does not carry; resolving it to the *default* method
    // would be a false proof whenever an impl overrides it. So it is refused
    // rather than guessed. This is the `range_shim` hole: a user trait's default
    // `into_iter` that calls `self.set(42)`, with `set` overridden by the impl,
    // had the *default* (no-op) `set` inlined, so a caller's contract about the
    // override's effect was *proved* against a body that does nothing.
    if want_ty == "Self" {
        return None;
    }
    // The trait the call names, when it is a trait call (`<T as Trait<..>>::m`).
    // `None` for a bare `Type::m`, which rustc prints for both an inherent method
    // and a trait method in scope, so no trait check applies there.
    let want_trait = call_trait_path(name);
    let want_args = call_trait_args(name);
    let mut hits = prog.fns.iter().enumerate().filter(|(_, g)| {
        if g.name.rsplit("::").next() != Some(tail) {
            return false;
        }
        if let Some(p) = want_prefix {
            if g.name.split("<impl ").next() != Some(p) {
                return false;
            }
            // An `<impl Type>::m` call is an **inherent** method call: rustc prints a
            // trait method as `<T as Trait>::m`. So a candidate that came from a
            // `trait` impl must not answer it. Without this a local `impl Ext for u8`
            // declared in a module whose path also prefixes a `core` call
            // (`core::num::<impl u8>::wrapping_add`) matched on prefix + owner + tail
            // and its body was inlined *for the `core` call*, which would prove a
            // contract the real method violates. A bare `Type::m` -- no projection --
            // keeps the permissive rule below, because rustc prints an in-scope trait
            // method exactly that way.
            if impl_self_loc(g).and_then(|loc| prog.impl_traits.get(&loc)).is_some() {
                return false;
            }
        }
        let self_matches = match method_self_type(g) {
            Some(self_ty) => self_ty == want_ty,
            None => match method_owner_type(prog, g) {
                Some(owner_ty) => owner_ty == want_ty,
                None => false,
            },
        };
        if !self_matches {
            return false;
        }
        // The candidate's own trait, from its `impl` block's location.
        let have_trait =
            impl_self_loc(g).and_then(|loc| prog.impl_traits.get(&loc)).map(String::as_str);
        let have_args =
            impl_self_loc(g).and_then(|loc| prog.impl_trait_args.get(&loc)).map(String::as_str);
        match want_trait.as_deref() {
            Some(want) => {
                trait_candidate_admits(prog, want, have_trait, want_args.as_deref(), have_args)
            }
            // An inherent-looking call (`MyType::from`, with no ` as ` projection).
            // rustc prints both an inherent method and a trait method in scope this
            // way, so the candidate is *not* required to be inherent -- a bare
            // `MyType::from` that resolves to a trait impl is legitimate. The owner
            // match alone is as strong as it was before the trait check existed, and
            // the ambiguity that would make it unsafe (two `from`s in scope, so
            // rustc could not pick one) does not compile.
            None => true,
        }
    });
    let first = hits.next();
    let second = hits.next();
    if let (Some((i, _)), None) = (first, second) {
        return Some(i);
    }
    // Reaching here means the search found no *single* impl candidate. Two or more
    // hits are ambiguous, so the call is refused rather than guessed at -- and
    // crucially not answered from the trait's default, which would verify a contract
    // against a body an override replaced (a false proof). The default is the body
    // Rust calls only when *no* impl candidate exists at all: an impl that does not
    // override the method emits no `<impl at …>::m`, so the search finds nothing and
    // the default is the only body. See the default branch below.
    if first.is_some() {
        return None;
    }
    // A trait's *default* method has no `impl` block in the dump: rustc prints its
    // definition as `Trait::m` -- the trait's path, with no `<impl at` -- so the
    // location lookup above cannot find it and its `self` type is the trait's
    // `Self`. Match it by the trait path the call names and the method tail, and
    // only when the two trait paths are *equal*: a default method is the only body
    // for its trait, so the definition and the call print the same path for it,
    // whereas admitting a bare local trait for a qualified call
    // (`<u8 as std::cmp::Ord>::min` against a crate-root `Ord::min`) would be a
    // false proof. See [`trait_candidate_admits`].
    if let Some(want) = want_trait.as_deref() {
        let owner = |g: &MirFn| {
            let prefix = g.name.strip_suffix(tail)?;
            let prefix = prefix.strip_suffix("::")?;
            (!prefix.is_empty()).then(|| prefix.to_string())
        };
        if let Some(i) = prog.fns.iter().position(|g| {
            g.impl_loc.is_none()
                && g.name.rsplit("::").next() == Some(tail)
                && owner(g).is_some_and(|have| have == want)
        }) {
            return Some(i);
        }
    }
    None
}

/// The last segment of a path, with any generic arguments stripped.
///
/// The dump spells a call with its generics (`Arguments::<'_>::new_const::<1>`,
/// `new_v1::<1, 1>`, `rt::Argument::<'_>::new_display::<T>`,
/// `std::rt::panic_display::<u8>`), so the bare last segment is `<1>`/`<T>`/`<u8>`
/// rather than the name. The `::<…>` groups are skipped as *balanced* brackets --
/// a group can nest (`Argument::<&'_ str>`) -- and the last `::`-segment of what is
/// left is the name. A path with no generics (`std::rt::panic_fmt`) is returned
/// unchanged. Both the `core::fmt` model's dispatch and a panic report's fallback
/// name go through this, so a name is never reported as its type arguments.
pub(super) fn path_tail(name: &str) -> &str {
    // The last `::` at generic-depth zero that is not the `::` of a `::<…>`
    // bracket, so the method name is what follows it up to the first `<`.
    let b = name.as_bytes();
    let mut depth = 0i32;
    let mut last_sep: Option<usize> = None;
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'<' => depth += 1,
            b'>' => depth -= 1,
            b':' if depth == 0
                && i + 1 < b.len()
                && b[i + 1] == b':'
                && b.get(i + 2) != Some(&b'<') =>
            {
                last_sep = Some(i + 2);
                i += 2;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    let rest = match last_sep {
        Some(k) => &name[k..],
        None => name,
    };
    let head = match rest.find('<') {
        Some(k) => &rest[..k],
        None => rest,
    };
    // `new_const::<1>` leaves `new_const::` once the `<…>` is cut, so the
    // separator that introduced the generic goes with it.
    head.strip_suffix("::").unwrap_or(head)
}

/// The `i`-th argument of the last `::<…>` group in a path, parsed as a `usize`.
///
/// `Arguments::<'_>::new_v1::<2, 1>` has `("_", "2", "1")` as its groups, so index
/// `1` is the argument count. A missing or non-numeric item returns `None`, which
/// the caller turns into "unmodelled" -- a printer change is refused rather than
/// guessed at.
pub(super) fn generic_arg(name: &str, i: usize) -> Option<usize> {
    let open = name.rfind("::<")?;
    let rest = &name[open + 3..];
    let close = rest.find('>')?;
    let item = rest[..close].split(',').nth(i)?;
    item.trim().parse().ok()
}
