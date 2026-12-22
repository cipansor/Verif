//! `const` items: collection, scope and folding.

use crate::mir::parse::const_items::const_mentions;
use crate::mir::parse::ir::{Const, Ty};
use crate::mir::parse::program::{parse_program, parse_program_scoped};
use std::collections::BTreeMap;

/// A named `const` item's literal body is collected, and only a literal.
///
/// The dump prints the item's body separately from its use, so the value has
/// to be gathered before it can be inlined. An item whose body is an
/// expression, or a qualified associated constant, must *not* enter the table:
/// the first has no literal to read, and the second is never referred to by
/// the plain name.
///
/// A bare definition is kept only when the name is *used* bare somewhere. The
/// dump prints a crate-level item's use site by its bare name and a
/// function-local item's by a qualified path, but both definitions look alike,
/// so a bare definition with no bare use site is a function-local item (or an
/// unused one) and must not become a program-wide key -- see
/// [`const_mentions`] and [`a_local_const_does_not_leak_to_another_function`].
#[test]
fn named_const_items_are_collected_only_when_literal() {
    let dump = "const K: u8 = const 5_u8;\n\
                    const NEG: i8 = const -1_i8;\n\
                    const B: bool = const true;\n\
                    const UNUSED: u8 = const 9_u8;\n\
                    const EXPR: u8 = {\n    let mut _0: u8;\n\n    bb0: {\n        \
                    _0 = const 1_u8;\n        return;\n    }\n}\n\
                    const ARR::{constant#0}: usize = const 3_usize;\n\
                    fn uses() -> u8 {\n    let mut _0: u8;\n\n    bb0: {\n        \
                    _0 = const K;\n        _0 = const NEG;\n        _0 = const B;\n        \
                    return;\n    }\n}\n";
    let prog = parse_program(dump);
    assert_eq!(prog.consts.get("K"), Some(&Const::UInt(5, Some(Ty::U8))));
    assert_eq!(prog.consts.get("NEG"), Some(&Const::UInt(0xff, Some(Ty::I8))));
    assert_eq!(prog.consts.get("B"), Some(&Const::Bool(true)));
    assert!(!prog.consts.contains_key("UNUSED"), "a bare definition with no bare use is not kept");
    assert!(!prog.consts.contains_key("EXPR"), "an expression body is not a literal");
    assert!(!prog.consts.contains_key("ARR"), "a qualified name is not collected");
}

/// A promoted constant's *definition* is read even when its name carries the
/// `<impl at FILE:L:C: L:C>` marker, whose `: ` must not be mistaken for the
/// name/type separator.
///
/// On the MSRV (1.85) a `panic!` inside a trait default body defines
/// `const a::Custom::into_iter::promoted[0]: &[&str; 1] = { … }`; the marker is
/// not there, but a promoted constant inside an `impl` block is named
/// `const NAME::<impl at FILE:L:C: L:C>::m::promoted[0]: …`, and a first-`: `
/// split cut the name at the marker's own `: `. The item was then dropped and
/// the `Arguments::new_const` call that reads it was unmodelled.
#[test]
fn a_promoted_const_definition_survives_an_impl_location() {
    let dump = "const range_shim::<impl at /tmp/x.rs:4:5: 4:30>::m::promoted[0]: &[&str; 1] = {\n\
                    \x20   let mut _0: &[&str; 1];\n    let mut _1: [&str; 1];\n\n    bb0: {\n        \
                    _1 = [const \"boom\"];\n        _0 = &_1;\n        return;\n    }\n}\n";
    let prog = parse_program(dump);
    assert_eq!(
        prog.promoted_strs.get("range_shim::<impl at /tmp/x.rs:4:5: 4:30>::m::promoted[0]"),
        Some(&vec!["boom".to_string()])
    );
}

/// A *scalar* promoted constant is collected as a `const`, so a comparison
/// against a literal operand resolves.
///
/// In unoptimised MIR `x.eq(&5)` promotes the literal `5` to its own item
/// (`const F::promoted[0]: &u8 = { _1 = const 5_u8; _0 = &_1; }`) and the call
/// passes a reference to it. The use site reads `const F::promoted[0]`, so the
/// value has to be in the `const` table for the operand to fold; without it
/// the reference's referent is unknown and the call is unmodelled. An array
/// body (the `&[&str]` case) has no single word, so it is recorded only in
/// `promoted_strs`, never as a scalar.
#[test]
fn a_scalar_promoted_constant_is_collected_as_a_const() {
    let dump = "const f::promoted[0]: &u8 = {\n\
                    \x20   let mut _0: &u8;\n    let mut _1: u8;\n\n    bb0: {\n        \
                    _1 = const 5_u8;\n        _0 = &_1;\n        return;\n    }\n}\n\
                    const g::promoted[0]: &[&str; 1] = {\n\
                    \x20   let mut _0: &[&str; 1];\n    let mut _1: [&str; 1];\n\n    bb0: {\n        \
                    _1 = [const \"boom\"];\n        _0 = &_1;\n        return;\n    }\n}\n";
    let prog = parse_program(dump);
    assert_eq!(
        prog.consts.get("f::promoted[0]"),
        Some(&Const::UInt(5, Some(Ty::U8))),
        "a scalar promoted constant must be a `const`"
    );
    assert!(
        !prog.consts.contains_key("g::promoted[0]"),
        "an array body has no single word and must not become a scalar `const`"
    );
    assert_eq!(
        prog.promoted_strs.get("g::promoted[0]"),
        Some(&vec!["boom".to_string()]),
        "the array body is still recorded as string pieces"
    );
}

/// A function-local `const`'s definition must not become a bare program-wide
/// key, or another function's contract could name it.
///
/// `const L: u8 = const 3_u8;` is printed the same way for a crate-level item
/// and a function-local one; the use site is the only tell -- a crate item is
/// used bare (`const L`), a local one qualified (`const f::L`). Here `L` is
/// used only qualified, so it is a local of `f` and must not enter the table
/// under the bare key. With the bare key present, `g`'s contract could write
/// `requires: L == 3` and be *proved* against a name `g` cannot see.
#[test]
fn a_local_const_does_not_leak_to_another_function() {
    let dump = "fn f() -> u8 {\n    let mut _0: u8;\n\n    bb0: {\n        \
                    _0 = const f::L;\n        return;\n    }\n}\n\
                    const L: u8 = const 3_u8;\n\
                    fn g() -> u8 {\n    let mut _0: u8;\n\n    bb0: {\n        \
                    _0 = const 3_u8;\n        return;\n    }\n}\n";
    let prog = parse_program(dump);
    assert!(!prog.consts.contains_key("L"), "a local const must not get a bare key");
}

/// A `const NAME` inside a string literal or an `alloc` block is *data*, not a
/// use, and must not make `NAME` look crate-level.
///
/// The bare-use scan is the only in-dump tell between a crate-level `const`
/// and a function-local one, so a false positive here hands a function-local
/// item a program-wide key -- the false proof
/// [`a_local_const_does_not_leak_to_another_function`] guards, reopened through
/// a string. A `debug s => const "const L";` binding and the `alloc` block
/// behind the string both spell `const L` as text. The `alloc` data line is the
/// real dump shape -- a gutter and a right-hand column that spells the bytes out
/// -- so it is *not* a `//` comment and the comment skip does not cover it.
#[test]
fn a_string_literal_is_not_a_const_use() {
    let uses = const_mentions(
        "    debug s => const \"const L\";\n\
             alloc12 (size: 7, align: 1) {\n\
             \x20   63 6f 6e 73 74 20 4c 4b                       │ const L\n}\n\
             \x20   _0 = const L;\n",
    )
    .bare_uses;
    assert!(uses.contains("L"), "the real use site is still read: {uses:?}");
    let only_string = const_mentions("    debug s => const \"const M\";\n").bare_uses;
    assert!(
        only_string.is_empty(),
        "a `const NAME` inside a string literal is not a use: {only_string:?}"
    );
    let only_alloc = const_mentions(
        "alloc4 (size: 4, align: 1) {\n\
             \x20   1u8, 1u8, 1u8, 1u8,\n\
             alloc7 (size: 7, align: 1) {\n\
             \x20   63 6f 6e 73 74 20 4e 4f 4e                       │ const NON\n}\n",
    )
    .bare_uses;
    assert!(only_alloc.is_empty(), "an `alloc` data block is not a use: {only_alloc:?}");
}

/// A crate-level `const` a contract names but no body uses keeps its bare key,
/// because the source says the item is module-scoped.
///
/// The bare-use test is silent for a constant with no use site at all, so the
/// definition would be dropped and the contract left unreadable -- a lost
/// proof. The `crate_consts` set is the source's word on the item's scope.
#[test]
fn a_crate_level_const_with_no_use_site_is_kept() {
    let dump = "const ONLY: u8 = const 7_u8;\n\
                    fn g() -> u8 {\n    let mut _0: u8;\n\n    bb0: {\n        \
                    _0 = const 3_u8;\n        return;\n    }\n}\n";
    // Without the source's word, the bare definition is dropped.
    assert!(!parse_program(dump).consts.contains_key("ONLY"));
    // With it, the definition is kept so a contract can name it.
    let mut scoped = std::collections::BTreeSet::new();
    scoped.insert("ONLY".to_string());
    let prog = parse_program_scoped(
        dump,
        &BTreeMap::new(),
        &scoped,
        &std::collections::BTreeSet::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        &std::collections::BTreeSet::new(),
    );
    assert_eq!(prog.consts.get("ONLY"), Some(&Const::UInt(7, Some(Ty::U8))));
    // The tell must not resurrect a name the source did *not* declare: a
    // function-local `L` (used qualified) stays out of the table.
    let dump2 = "fn f() -> u8 {\n    let mut _0: u8;\n\n    bb0: {\n        \
                     _0 = const f::L;\n        return;\n    }\n}\n\
                     const L: u8 = const 3_u8;\n";
    let prog2 = parse_program_scoped(
        dump2,
        &BTreeMap::new(),
        &scoped,
        &std::collections::BTreeSet::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        &std::collections::BTreeSet::new(),
    );
    assert!(!prog2.consts.contains_key("L"), "a name not in the source's set stays out");
}

/// A bare definition whose tail name is used only *qualified* is a
/// function-local item, and must not keep a bare key even when the source
/// calls the name crate-level.
///
/// A `#[cfg]`-disabled `const K` is in the source set but not in the dump, so
/// the only `K` is a local's -- and rustc prints that local's definition bare
/// (`const K: u8 = const 3_u8;`) with a qualified use (`const owner::K`). The
/// source's word alone would then record `K = 3` as a crate constant, and a
/// contract on another function could name it. The qualified-use/qualified-def
/// mismatch is the in-dump tell that the bare definition is that local.
#[test]
fn a_qualified_only_use_keeps_its_bare_definition_out() {
    // The local's definition is bare; its use is qualified, with no qualified
    // definition anywhere. `crate_consts` claims `K` (the source saw a
    // `#[cfg]`-disabled item), and that must not be enough.
    let dump = "fn owner() -> u8 {\n    let mut _0: u8;\n\n    bb0: {\n        \
                    _0 = const owner::K;\n        return;\n    }\n}\n\
                    const K: u8 = const 3_u8;\n";
    let mut scoped = std::collections::BTreeSet::new();
    scoped.insert("K".to_string());
    let prog = parse_program_scoped(
        dump,
        &BTreeMap::new(),
        &scoped,
        &std::collections::BTreeSet::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        &std::collections::BTreeSet::new(),
    );
    assert!(
        !prog.consts.contains_key("K"),
        "a qualified-only use means the bare definition is that local: {:?}",
        prog.consts
    );
    // The control: a real module constant defines *and* uses its path
    // qualified, so its bare spelling is not a local's and the module path is
    // recorded under its own key.
    let module = "fn g() -> u8 {\n    let mut _0: u8;\n\n    bb0: {\n        \
                      _0 = const a::K;\n        return;\n    }\n}\n\
                      const a::K: u8 = const 5_u8;\n";
    let prog = parse_program(module);
    assert_eq!(prog.consts.get("a::K"), Some(&Const::UInt(5, Some(Ty::U8))));
}

/// An *associated* constant's use must not claim a bare definition, or a
/// compiled crate constant of the same name is discarded.
///
/// rustc uses an associated constant as `const Foo::K` but defines it as
/// `const <impl at …>::K`, so the use path has no matching definition -- the
/// same shape a function-local whose crate twin was `#[cfg]`-disabled has. The
/// tell that separates them is the prefix: `owner::K` names a *function*, so
/// the bare `K` is that local; `Foo::K` names an associated item, so the bare
/// `K` is the compiled crate constant and must be kept.
#[test]
fn an_associated_use_does_not_claim_a_crate_const() {
    let dump = "const K: u8 = const 7_u8;\n\
                    const <impl at file.rs:3:1: 3:9>::K: u8 = const 3_u8;\n\
                    fn uses_assoc() -> u8 {\n    let mut _0: u8;\n\n    bb0: {\n        \
                    _0 = const Foo::K;\n        return;\n    }\n}\n";
    let mut scoped = std::collections::BTreeSet::new();
    scoped.insert("K".to_string());
    let prog = parse_program_scoped(
        dump,
        &BTreeMap::new(),
        &scoped,
        &std::collections::BTreeSet::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        &std::collections::BTreeSet::new(),
    );
    assert_eq!(
        prog.consts.get("K"),
        Some(&Const::UInt(7, Some(Ty::U8))),
        "the compiled crate `K` must survive an associated `Foo::K`: {:?}",
        prog.consts
    );
}

/// A function-local `const` inside a *method* or a *nested* function must still
/// be refused, even though its use path has more than one `::`.
///
/// `Foo::method::L` and `outer::inner::M` are locals, and the owning function is
/// the path's last `::` segment -- not the whole prefix. Reading the whole
/// prefix would let both leak back in as program-wide names.
#[test]
fn a_method_or_nested_local_use_still_claims_its_bare_definition() {
    // A `#[cfg]`-disabled crate `L`/`M` is gone from the dump, so each local's
    // definition prints *bare* while its use stays qualified -- exactly the
    // shape that would otherwise take the crate key.
    let dump = "fn <impl at file.rs:2:1: 2:9>::method(_1: &Foo) -> u8 {\n    \
                    let mut _0: u8;\n\n    bb0: {\n        _0 = const Foo::method::L;\n        \
                    return;\n    }\n}\n\
                    const L: u8 = const 4_u8;\n\
                    fn outer() -> u8 {\n    let mut _0: u8;\n\n    bb0: {\n        \
                    _0 = const 0_u8;\n        return;\n    }\n}\n\
                    fn inner() -> u8 {\n    let mut _0: u8;\n\n    bb0: {\n        \
                    _0 = const outer::inner::M;\n        return;\n    }\n}\n\
                    const M: u8 = const 1_u8;\n";
    let mut scoped = std::collections::BTreeSet::new();
    scoped.insert("L".to_string());
    scoped.insert("M".to_string());
    let prog = parse_program_scoped(
        dump,
        &BTreeMap::new(),
        &scoped,
        &std::collections::BTreeSet::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        &std::collections::BTreeSet::new(),
    );
    assert!(
        !prog.consts.contains_key("L"),
        "a method-local `L` must not get a bare key: {:?}",
        prog.consts
    );
    assert!(
        !prog.consts.contains_key("M"),
        "a nested-fn-local `M` must not get a bare key: {:?}",
        prog.consts
    );
}

/// A `const` whose body rustc prints as a CTFE brace-block must still fold to
/// its value.
///
/// On rustc 1.85 (the MSRV floor) a constant that folds to a literal prints as
/// `const K: u8 = { … _0 = const 7_u8; … }` rather than the inline
/// `const K: u8 = const 7_u8;` the current stable prints. The literal is the
/// assignment to the return place `_0`, and reading it keeps the item so a
/// contract that names it resolves -- otherwise the same contract is readable
/// on stable and unreadable on the MSRV, which is the kind of toolchain-shaped
/// gap this front end exists to avoid.
#[test]
fn a_ctfe_brace_block_const_folds_to_its_literal() {
    let dump = "const K: u8 = {\n    let mut _0: u8;\n\n    bb0: {\n        \
                    _0 = const 7_u8;\n        return;\n    }\n}\n\
                    fn reads() -> u8 {\n    let mut _0: u8;\n\n    bb0: {\n        \
                    _0 = const K;\n        return;\n    }\n}\n";
    let prog = parse_program(dump);
    assert_eq!(
        prog.consts.get("K"),
        Some(&Const::UInt(7, Some(Ty::U8))),
        "a CTFE brace-block `const` must fold to its `_0` literal: {:?}",
        prog.consts
    );
    // A block that *computes* its value is now interpreted concretely: the
    // checked add folds to `3 + 4`, and the item is recorded rather than
    // dropped, so a contract that names it decides. The value is the folded
    // result, not a guess -- the body's own `assert(!overflow)` is checked.
    let computed = "const C: u8 = {\n    let mut _0: u8;\n    let mut _1: (u8, bool);\n\n    \
                        bb0: {\n        _1 = AddWithOverflow(const 3_u8, const 4_u8);\n        \
                        assert(!move (_1.1: bool), \"x\", const 3_u8, const 4_u8) -> \
                        [success: bb1, unwind continue];\n    }\n\n    bb1: {\n        \
                        _0 = move (_1.0: u8);\n        return;\n    }\n}\n\
                        fn reads() -> u8 {\n    let mut _0: u8;\n\n    bb0: {\n        \
                        _0 = const C;\n        return;\n    }\n}\n";
    let prog = parse_program(computed);
    assert_eq!(
        prog.consts.get("C"),
        Some(&Const::UInt(7, Some(Ty::U8))),
        "a computed const body folds to its value: {:?}",
        prog.consts
    );
    // A *branching* body must fold to the **taken** arm, not the first arm in
    // textual order. `if false { 7 } else { 8 }` is 8, and bb1 (which holds 7)
    // prints first: folding the first arm would store 7 and certify a claim
    // about a value the constant never has. Following the `switchInt` on the
    // discriminant's actual value is what keeps this honest.
    let branching = "const K: u8 = {\n    let mut _0: u8;\n    let mut _1: bool;\n\n    \
                         bb0: {\n        _1 = const false;\n        switchInt(move _1) -> [0: bb2, \
                         otherwise: bb1];\n    }\n\n    bb1: {\n        _0 = const 7_u8;\n        \
                         goto -> bb3;\n    }\n\n    bb2: {\n        _0 = const 8_u8;\n        \
                         goto -> bb3;\n    }\n\n    bb3: {\n        return;\n    }\n}\n\
                         fn reads() -> u8 {\n    let mut _0: u8;\n\n    bb0: {\n        \
                         _0 = const K;\n        return;\n    }\n}\n";
    let prog = parse_program(branching);
    assert_eq!(
        prog.consts.get("K"),
        Some(&Const::UInt(8, Some(Ty::U8))),
        "a branching const body folds to the taken arm: {:?}",
        prog.consts
    );
}

/// The folder refuses every shape it cannot interpret exactly, and each
/// refusal leaves the item out of the table (an unreadable name at a use
/// site), never a guessed value.
///
/// This is the soundness half of [`a_ctfe_brace_block_const_folds_to_its_literal`]:
/// the folder *does* fold expressions, so what it must not do is fold one it
/// did not fully understand. A call, a non-literal operand, a place with a
/// subscript, and a failed `assert` are the four ways a `const` body can leave
/// the modelled subset, and each is asserted here.
#[test]
fn a_const_body_outside_the_modelled_subset_is_refused_not_guessed() {
    let reads = "fn reads() -> u8 {\n    let mut _0: u8;\n\n    bb0: {\n        \
                     _0 = const C;\n        return;\n    }\n}\n";
    // A call in the body: the callee's value is not a literal here, so the
    // item cannot be folded.
    let call = format!(
        "const C: u8 = {{\n    let mut _0: u8;\n\n    bb0: {{\n        \
             _0 = helper(const 1_u8) -> [return: bb1, unwind continue];\n    }}\n\n    \
             bb1: {{\n        return;\n    }}\n}}\n{reads}"
    );
    assert!(!parse_program(&call).consts.contains_key("C"), "a call body is refused");

    // A path the folder has not resolved, used as an operand of an operation:
    // the operand is not a literal, so the item is refused. (A bare
    // `_0 = const OTHER` is read by the older literal path, not the folder, so
    // the path is put inside an operation to reach the folder.)
    let unknown = format!(
        "const C: u8 = {{\n    let mut _0: u8;\n\n    bb0: {{\n        \
             _0 = Add(const OTHER, const 1_u8);\n        return;\n    }}\n}}\n{reads}"
    );
    assert!(
        !parse_program(&unknown).consts.contains_key("C"),
        "an unresolved path operand is refused"
    );

    // A place with a *subscript* has no key in the folder's store, so the read
    // is refused rather than taken from the wrong slot.
    let subscript = format!(
        "const C: u8 = {{\n    let mut _0: u8;\n    let mut _1: [u8; 2];\n\n    bb0: {{\n        \
             _0 = _1[0];\n        return;\n    }}\n}}\n{reads}"
    );
    assert!(!parse_program(&subscript).consts.contains_key("C"), "a subscripted read is refused");

    // A failed `assert`: rustc would not emit a const whose check fails, so a
    // failure means the body is not the shape the folder understands. Folding
    // past it would store a value the constant never had.
    let failing_assert = format!(
        "const C: u8 = {{\n    let mut _0: u8;\n\n    bb0: {{\n        \
             _0 = const 3_u8;\n        assert(const false, \"x\") -> [success: bb1, unwind continue];\n    }}\n\n    \
             bb1: {{\n        return;\n    }}\n}}\n{reads}"
    );
    assert!(!parse_program(&failing_assert).consts.contains_key("C"), "a failed assert is refused");

    // The control: the same shape with a *satisfied* assert folds, so the
    // refusals above are about the shapes and not about the harness.
    let ok = format!(
        "const C: u8 = {{\n    let mut _0: u8;\n\n    bb0: {{\n        \
             _0 = const 3_u8;\n        assert(const true, \"x\") -> [success: bb1, unwind continue];\n    }}\n\n    \
             bb1: {{\n        return;\n    }}\n}}\n{reads}"
    );
    assert_eq!(
        parse_program(&ok).consts.get("C"),
        Some(&Const::UInt(3, Some(Ty::U8))),
        "a satisfied assert folds"
    );
}
