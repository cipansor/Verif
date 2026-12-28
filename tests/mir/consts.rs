//! `const` items, their scope and their values.

use crate::support::{none_is_proved, outcome, sorted, told_apart, verify_realistic, verify_src};
use verif::mir::verify::FnOutcome;

/// A named `const` item's value is inlined at the use site.
///
/// rustc const-evaluates a `const` item and prints its *body* separately
/// (`const LIMIT: u8 = const 10_u8;`) while referring to it by name at the use
/// site (`_0 = const LIMIT`). Reading only the name left the use site an
/// unreadable path constant, so a contract that mentioned the constant was lost.
/// The true directions must decide, and each false twin -- whose postcondition is
/// false on *every* input -- must be refuted, which is what a regression that
/// guessed the value would fail.
#[test]
fn a_named_const_item_is_inlined_at_its_use_site() {
    let Some(report) = verify_realistic(&[
        "named_const_is_read",
        "named_const_is_read_cannot_prove_this",
        "named_const_keeps_its_width",
        "named_const_keeps_its_width_cannot_prove_this",
        "named_bool_const_selects",
        "named_bool_const_selects_cannot_prove_this",
        "named_const_bounds_a_comparison",
        "named_const_bounds_a_comparison_cannot_prove_this",
        "named_const_matches_an_equality",
        "named_const_matches_an_equality_cannot_prove_this",
        "named_negative_const_is_signed",
        "named_negative_const_is_signed_cannot_prove_this",
        "nested_module_const_is_read",
        "nested_module_const_is_read_cannot_prove_this",
    ]) else {
        return;
    };
    for name in [
        "named_const_is_read",
        "named_const_keeps_its_width",
        "named_bool_const_selects",
        "named_const_bounds_a_comparison",
        "named_const_matches_an_equality",
        "named_negative_const_is_signed",
        "nested_module_const_is_read",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a named const must fold at its use site; got: {o}");
    }
    for name in [
        "named_const_is_read_cannot_prove_this",
        "named_const_keeps_its_width_cannot_prove_this",
        "named_bool_const_selects_cannot_prove_this",
        "named_const_bounds_a_comparison_cannot_prove_this",
        "named_const_matches_an_equality_cannot_prove_this",
        "named_negative_const_is_signed_cannot_prove_this",
        "nested_module_const_is_read_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a wrong inlined const value must not prove this; got: {o}"
        );
    }
}

/// A contract may name a top-level `const` the way the body does.
///
/// The reader resolves a bare name against the arguments first, then against the
/// program's own `const` table -- the *same* table the executor folds a body's
/// `const LIMIT` from, so the two cannot disagree. The true directions must decide,
/// and each false twin must be refuted; a name that resolved to nothing (or to a
/// wrong value) would leave the twin unproved or, worse, prove it.
///
/// The case that is a *refusal* rather than a proof is checked separately: a
/// misspelled name is not an argument and must be `Skipped`, never `verified`.
/// (An expression-bodied constant used to be the other refusal; it is folded now,
/// and its resolution is asserted in the body of this test.)
#[test]
fn a_contract_may_name_a_const_item() {
    let Some(report) = verify_realistic(&[
        "a_contract_names_a_const",
        "a_contract_names_a_const_cannot_prove_this",
        "a_contract_names_a_negative_const",
        "a_contract_names_a_bool_const",
        "a_contract_names_a_qualified_const",
        "a_contract_names_a_qualified_const_cannot_prove_this",
        "a_contract_names_an_expression_const",
        "a_misspelled_const_is_refused",
    ]) else {
        return;
    };
    for name in [
        "a_contract_names_a_const",
        "a_contract_names_a_negative_const",
        "a_contract_names_a_bool_const",
        "a_contract_names_a_qualified_const",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "a contract must resolve a named const; got: {o}");
    }
    for name in [
        "a_contract_names_a_const_cannot_prove_this",
        "a_contract_names_a_qualified_const_cannot_prove_this",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "a wrong const value must not prove this; got: {o}"
        );
    }
    // An *expression* const now resolves: the item is folded once, into the
    // program's const table, so a contract naming it reads the same value the
    // body's use site does.
    let expr = outcome(&report, "a_contract_names_an_expression_const");
    assert!(
        expr.is_verified(),
        "a contract must resolve an expression const now that it is folded; got: {expr}"
    );
    // A *misspelled* name is still refused, not guessed: folding must not turn an
    // unknown name into a value.
    let misspelled = outcome(&report, "a_misspelled_const_is_refused");
    assert!(
        matches!(misspelled, FnOutcome::Skipped { .. }),
        "an unresolvable const name must be refused, not guessed; got: {misspelled}"
    );
}

/// A `const` whose body is an *expression* is inlined, in both directions.
///
/// rustc prints such an item with its own locals and blocks (`const NEXT: u8 = {
/// let mut _0: u8; ... _1 = AddWithOverflow(const LIMIT, const 1_u8); ... }`)
/// rather than as a single literal, so the value lives in the body. The folder
/// interprets that body concretely -- every operand is a literal, so the checked
/// add folds and the body's own `assert(!overflow)` is checked -- and records the
/// result in the program's const table. Both the body's use site and a contract
/// that names the item then read the same value.
///
/// The false twin is the pin that matters: a *guessed* or mis-folded value would
/// prove `ret == 10`, which is wrong. It must be refuted.
#[test]
fn an_expression_const_is_inlined_in_both_directions() {
    let Some(report) = verify_realistic(&[
        "named_const_of_an_expression_is_inlined",
        "named_const_of_an_expression_is_inlined_cannot_prove_this",
        "an_expression_const_keeps_its_width",
    ]) else {
        return;
    };
    let true_direction = outcome(&report, "named_const_of_an_expression_is_inlined");
    assert!(
        true_direction.is_verified(),
        "an expression const must fold to its value; got: {true_direction}"
    );
    let false_direction =
        outcome(&report, "named_const_of_an_expression_is_inlined_cannot_prove_this");
    assert!(
        matches!(false_direction, FnOutcome::Failed { .. }),
        "`NEXT` is 11, so `ret == 10` must be refuted, not proved; got: {false_direction}"
    );
    // The folded value must keep the item's own width: a folder that dropped to
    // `u8` would truncate `BIG == 300` and the contract would not decide.
    let width = outcome(&report, "an_expression_const_keeps_its_width");
    assert!(width.is_verified(), "an expression const keeps its width; got: {width}");
}

/// A comparison folded in a *constant* is read at its operands' type, not at the
/// `bool` destination's.
///
/// rustc prints `const LESS: bool = -1i8 < 0i8` as `_0 = Lt(const -1_i8, const
/// 0_i8)`: the return place is `bool`, but the operands are `i8`. Taking the width
/// and signedness from the destination made the folder compare the `-1i8` pattern,
/// 255, as *unsigned* -- so `-1i8 < 0i8` folded to `false`, and a contract claiming
/// `ret == false` was *proved* from a wrong value. That is a false proof, not a lost
/// one, which is why the false twin here is the load-bearing assertion.
#[test]
fn a_signed_comparison_const_uses_the_operand_type() {
    let Some(report) = verify_realistic(&[
        "a_signed_comparison_const_is_read",
        "a_signed_comparison_const_is_read_cannot_prove_this",
        "an_unsigned_comparison_const_is_read",
    ]) else {
        return;
    };
    let signed = outcome(&report, "a_signed_comparison_const_is_read");
    assert!(
        signed.is_verified(),
        "`-1i8 < 0i8` is true and the contract must prove it; got: {signed}"
    );
    let false_direction = outcome(&report, "a_signed_comparison_const_is_read_cannot_prove_this");
    assert!(
        matches!(false_direction, FnOutcome::Failed { .. }),
        "`LESS` is true, so `ret == false` must be refuted -- reading the operands \
         as unsigned proves it from a wrong value; got: {false_direction}"
    );
    // The unsigned control folds the same way under either reading, so it pins
    // that the fix did not simply invert every comparison.
    let unsigned = outcome(&report, "an_unsigned_comparison_const_is_read");
    assert!(unsigned.is_verified(), "`200u8 > 100u8` is true; got: {unsigned}");
}

/// A constant may name one the dump prints *after* it.
///
/// rustc keeps source declaration order, so `FWD_NEXT`'s expression body is printed
/// before `FWD_LIMIT`'s literal. A single in-order pass folds `FWD_NEXT` while
/// `FWD_LIMIT` is still unresolved and leaves the item unmodelled -- its contracts
/// undecided. The fold runs to a fixpoint, so a later constant is seen. The false
/// twin pins that the value is real: a guess would prove `ret == 12`.
#[test]
fn a_forward_referenced_const_is_resolved() {
    let Some(report) = verify_realistic(&[
        "a_forward_referenced_const_is_read",
        "a_forward_referenced_const_is_read_cannot_prove_this",
    ]) else {
        return;
    };
    let resolved = outcome(&report, "a_forward_referenced_const_is_read");
    assert!(
        resolved.is_verified(),
        "a constant may name a later one; the fold must reach a fixpoint; got: {resolved}"
    );
    let false_direction = outcome(&report, "a_forward_referenced_const_is_read_cannot_prove_this");
    assert!(
        matches!(false_direction, FnOutcome::Failed { .. }),
        "`FWD_NEXT` is 11, so `ret == 12` must be refuted; got: {false_direction}"
    );
}

/// A file that declares an *unused* 128-bit expression constant still verifies its
/// smaller functions.
///
/// The parser reads every `const` definition when it loads a dump, including ones no
/// target names. rustc prints an expression-bodied `i128` as an `AddWithOverflow` at
/// width 128, and the folder's exact overflow test negates `1i128 << 127` --
/// `i128::MIN` -- which panics in a debug build, taking the whole run down for an
/// item nobody asked about. The width is refused, so the item is simply unmodelled
/// and the verdicts still arrive.
#[test]
fn an_unused_i128_expression_const_does_not_abort_the_run() {
    let Some(report) = verify_realistic(&["a_file_with_an_unused_i128_const_still_verifies"])
    else {
        return;
    };
    let o = outcome(&report, "a_file_with_an_unused_i128_const_still_verifies");
    assert!(o.is_verified(), "an unused i128 const must not abort the parse; got: {o}");
}

/// A function-local `const` is not in scope in another function.
///
/// `a_local_const_owner` declares `const L: u8 = 3;` in its body; the dump prints
/// that definition bare (`const L: u8 = const 3_u8;`) -- the same spelling a
/// crate-level `const` gets -- while its *use* is qualified (`const
/// a_local_const_owner::L`). A bare program-wide key for the definition let the
/// other function's `requires: L == 3` resolve to a name its own source could not
/// write, so the function was *proved* from a foreign body: a wrong proof, not a
/// lost one. The name must resolve to nothing here, leaving the function `Skipped`
/// (unreadable `requires`), never `Verified`.
///
/// The crate-level constant path stays covered by
/// [`a_contract_may_name_a_const_item`], so this pins that the scope rule did not
/// also drop the in-scope names.
#[test]
fn a_local_const_is_not_in_scope_in_another_function() {
    let Some(report) = verify_realistic(&[
        "a_local_const_owner",
        "a_local_const_is_not_in_scope_in_another_function",
    ]) else {
        return;
    };
    let owner = outcome(&report, "a_local_const_owner");
    assert!(owner.is_verified(), "the owner reads its own local const; got: {owner}");
    let other = outcome(&report, "a_local_const_is_not_in_scope_in_another_function");
    assert!(
        !other.is_verified(),
        "a contract must not resolve another function's local const -- that is a \
         wrong proof; got: {other}"
    );
}

/// F4: a recursive call evaluates the callee's contract with the entry `const`
/// table, so a contract naming a constant resolves at the self-call.
///
/// `a_recursive_contract_naming_a_const_is_resolved` names `LIMIT` in both its
/// `requires` and its `ensures`. The recursive call rebuilt the contract
/// environment from `FieldEnv::default()`, whose `const` table is empty, so the
/// `requires` was unreadable *at the self-call* and the whole function came back
/// `Skipped` -- a lost proof. The call site now carries the entry constants.
#[test]
fn a_recursive_contract_naming_a_const_is_resolved() {
    let Some(report) = verify_realistic(&["a_recursive_contract_naming_a_const_is_resolved"])
    else {
        return;
    };
    let o = outcome(&report, "a_recursive_contract_naming_a_const_is_resolved");
    assert!(
        o.is_verified(),
        "a recursive contract naming a crate-level const must resolve at the self-call; got: {o}"
    );
}

/// F3: a crate-level `const` a *contract* names but no body uses is kept.
///
/// The dump's bare-use test is silent for a constant with no use site at all, so
/// the definition was dropped and the contract went unreadable -- a lost proof.
/// The source says the item is module-scoped, and `spec::crate_level_consts`
/// carries that to the parser.
#[test]
fn a_contract_only_const_is_resolved() {
    let Some(report) = verify_realistic(&["a_contract_only_const_is_resolved"]) else { return };
    let o = outcome(&report, "a_contract_only_const_is_resolved");
    assert!(o.is_verified(), "a crate-level const named only by a contract must resolve; got: {o}");
}

/// F2: a string literal that spells `const NAME` must not leak a function-local
/// `const` into the program-wide table.
///
/// The bare-use scan reads `const NAME` out of the dump to tell a crate-level
/// constant from a function-local one. A `debug s => const "const LEAKY";`
/// binding and the `alloc` block behind the string spell those letters as *data*,
/// so a scan of the raw line saw a use and gave the local `LEAKY` a program-wide
/// key -- reopening the exact false proof
/// `a_local_const_is_not_in_scope_in_another_function` guards. The scan now drops
/// string literals and skips `alloc` blocks, so the contract's `LEAKY` resolves to
/// nothing and the function is `Skipped`, never `Verified`.
///
/// The local name is *unique* among the file's locals, which is what makes rustc
/// print its definition bare (`const LEAKY`) -- the spelling that collides with a
/// crate-level item. A name shared by two locals is printed qualified and does not
/// reproduce the shape.
#[test]
fn a_string_literal_does_not_leak_a_local_const() {
    let Some(report) = verify_realistic(&["a_string_literal_must_not_leak_a_unique_local_const"])
    else {
        return;
    };
    let o = outcome(&report, "a_string_literal_must_not_leak_a_unique_local_const");
    assert!(
        !o.is_verified(),
        "a string literal must not leak a function-local const into a contract; got: {o}"
    );
}

/// A `const` generic parameter must not make a function-local `const` of the same
/// name look crate-level.
///
/// A const-generic's *uses* print as a bare `const N`, the same spelling a
/// crate-level item's use site gets, so the whole-crate bare-use test kept a
/// function-local `const N` under a bare program-wide key. A contract on an
/// unrelated function could then name `N` and resolve it to that local's value --
/// a false proof (or a spurious vacuous-precondition failure). The name is not an
/// item at all, so it must be ignored.
#[test]
fn a_const_generic_does_not_leak_a_local_const() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub fn cg<const N: usize>() -> u8 { N as u8 }\npub fn owner() -> u8 { const N: u8 = 3; N }\nspec! {\n    requires: N == 3,\n    ensures: ret == N,\n}\npub fn reads() -> u8 { 3 }\n";
    let o = verify_src("reads", src).expect("reads must be present");
    assert!(
        matches!(o, FnOutcome::Skipped { .. }),
        "a contract naming the leaked local `N` must be refused, not decided, got: {o}"
    );
}

/// The same leak with the parameter list split across lines.
#[test]
fn a_split_const_generic_does_not_leak_a_local_const() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub fn cg<\n    const N: usize,\n>() -> u8 { N as u8 }\npub fn owner() -> u8 { const N: u8 = 3; N }\nspec! {\n    requires: N == 3,\n    ensures: ret == N,\n}\npub fn reads() -> u8 { 3 }\n";
    let o = verify_src("reads", src).expect("reads must be present");
    assert!(
        matches!(o, FnOutcome::Skipped { .. }),
        "a contract naming the leaked local `N` must be refused, not decided, got: {o}"
    );
}

/// The same leak when a newline, tab or comment sits between `const` and the name.
///
/// All three are legal Rust for the same parameter, but the scan once matched a
/// literal `"const "`, so `const\n    N: usize` and `const/*c*/N: usize` were not
/// recognized. The name then stayed out of `const_generics`, its bare use made a
/// function-local `const N` look crate-level, and a contract naming `N` resolved
/// to that local's value -- a false proof.
#[test]
fn a_const_generic_after_whitespace_or_a_comment_does_not_leak_a_local_const() {
    for header in ["const\n    N: usize", "const\tN: usize", "const/*c*/N: usize"] {
        let src = format!(
            "pub fn cg<{header}>() -> u8 {{ N as u8 }}\n\
             pub fn owner() -> u8 {{ const N: u8 = 3; N }}\n\
             /// requires: N == 3\n/// ensures: ret == N\npub fn reads() -> u8 {{ 3 }}\n"
        );
        let o = verify_src("reads", &src).expect("reads must be present");
        assert!(
            matches!(o, FnOutcome::Skipped { .. }),
            "a contract naming the leaked local `N` must be refused, not decided, got: {o}"
        );
    }
}

/// A `{` inside an `impl` header's generic arguments must not be taken for the
/// body brace.
///
/// `impl Foo<{ 1 }>` writes a const expression in the header. Counting that brace
/// as the body marked the `impl` opened and popped it before the real body, so the
/// method lost its `impl` location, its contract was keyed as a free function's,
/// and it was reported *missing* -- a contracted function dropped from the check
/// set. The real body brace is the one reached with no `<` open.
#[test]
fn a_const_expression_in_an_impl_header_does_not_hide_its_method() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub struct Foo<const N: usize>;\nimpl Foo<{ 1 }>\n{\n    spec! {\n        ensures: ret == 9,\n    }\n    pub fn m(&self) -> u8 { 7 }\n}\n";
    let o = verify_src("m", src).expect("m must be present");
    let FnOutcome::Failed { kind, .. } = o else {
        panic!("a method with a false postcondition must be refuted, got: {o}");
    };
    assert_eq!(kind, "postcondition", "the failure must be the postcondition, got `{kind}`");
}

/// The scan must still read a genuine crate-level `const` that shares a name with
/// a const-generic parameter elsewhere, so the fix is a narrowing, not a blanket
/// refusal of the name.
#[test]
fn a_crate_level_const_is_still_read_beside_a_const_generic() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub const N: u8 = 5;\npub fn cg<const N: usize>() -> usize { N }\nspec! {\n    ensures: ret == N,\n}\npub fn reads() -> u8 { 5 }\n";
    let o = verify_src("reads", src).expect("reads must be present");
    assert!(o.is_verified(), "`ret == N` with crate `N == 5` must verify, got: {o}");
}

/// A function-local `const` of the same name as a crate-level one must not shadow
/// it in a contract on a *different* function.
///
/// With both items compiled, rustc prints the local's definition and use site
/// qualified (`const owner::K`), so the crate `const K` keeps its own value and
/// `reads` returning `3` can never be *proved* against it. This is the control for
/// [`a_cfg_disabled_crate_const_does_not_let_a_local_shadow_it`]: the same shape,
/// but the crate item is compiled. The property asserted is the soundness one --
/// the local's `3` must never be mistaken for the crate's `7` -- because on an
/// older compiler a crate-level constant prints a block body the parser does not
/// fold, leaving the name unresolved rather than decided.
#[test]
fn a_local_const_does_not_shadow_a_crate_const_in_another_contract() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub const K: u8 = 7;\npub fn owner() -> u8 { const K: u8 = 3; K }\nspec! {\n    ensures: ret == K,\n}\npub fn reads() -> u8 { 3 }\n";
    let o = verify_src("reads", src).expect("reads must be present");
    assert!(
        !o.is_verified(),
        "`K` is the crate's 7, so `ret == K` with ret 3 must not be proved against \
         `owner`'s local 3, got: {o}"
    );
    if let FnOutcome::Failed { kind, .. } = o {
        assert_eq!(kind, "postcondition", "the failure must be the postcondition, got `{kind}`");
    }
}

/// A `#[cfg]`-disabled crate-level `const` must not let a function-local `const`
/// of the same name become a program-wide name.
///
/// The source scanner still sees the disabled item, so it reports `K` as
/// crate-level. The compiler removed it, so the dump has no crate `const K`; the
/// only `K` is `owner`'s local, whose *definition* prints bare (`const K: u8 =
/// const 3_u8;`) while its *use* stays qualified (`const owner::K`). Recording
/// that bare definition under the crate key let an unrelated contract write
/// `ret == K` and be *proved* against another function's local -- a false proof
/// on a claim the function could not have written.
#[test]
fn a_cfg_disabled_crate_const_does_not_let_a_local_shadow_it() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\n#[cfg(any())]\npub const K: u8 = 7;\npub fn owner() -> u8 { const K: u8 = 3; K }\nspec! {\n    ensures: ret == K,\n}\npub fn reads() -> u8 { 3 }\n";
    let o = verify_src("reads", src).expect("reads must be present");
    assert!(
        matches!(o, FnOutcome::Skipped { .. }),
        "`K` is not a crate-level name here, so the contract must be refused, got: {o}"
    );
}

/// The `#[cfg]` case's neighbour: a `#[cfg]`-disabled `const` with no local twin
/// must also be refused, because the name is still not a crate-level one.
#[test]
fn a_cfg_disabled_crate_const_alone_is_not_a_program_wide_name() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\n#[cfg(any())]\npub const K: u8 = 7;\nspec! {\n    ensures: ret == K,\n}\npub fn reads() -> u8 { 3 }\n";
    let o = verify_src("reads", src).expect("reads must be present");
    assert!(
        matches!(o, FnOutcome::Skipped { .. }),
        "a disabled item is not a name the compiled crate has, got: {o}"
    );
}

/// A local `const` no crate-level item shares must not be readable by name: there
/// is no program-wide `K`, so the contract is refused rather than resolved to the
/// local's value.
#[test]
fn a_local_const_alone_is_not_a_program_wide_name() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub fn owner() -> u8 { const K: u8 = 3; K }\nspec! {\n    ensures: ret == K,\n}\npub fn reads() -> u8 { 3 }\n";
    let o = verify_src("reads", src).expect("reads must be present");
    assert!(
        matches!(o, FnOutcome::Skipped { .. }),
        "a name only a function-local `const` carries must be refused, not decided, got: {o}"
    );
}

/// An *associated* constant must not hide a compiled crate-level constant of the
/// same name.
///
/// rustc uses an associated constant's path (`const Foo::K`) but defines it by
/// its impl location (`const <impl at …>::K`), so the use path has no matching
/// definition. Reading that mismatch as "a function-local definition" -- as the
/// `#[cfg]`-disabled case needs -- also claims the bare tail of a perfectly good
/// associated use, and then discards the compiled crate `const K`, leaving a
/// contract that names it unreadable. The claim must be limited to uses whose
/// path prefix is a *function*.
#[test]
fn an_associated_const_does_not_hide_a_crate_const() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nconst K: u8 = 7;\npub struct Foo;\nimpl Foo { pub const K: u8 = 3; }\npub fn uses_assoc() -> u8 { Foo::K }\nspec! {\n    ensures: ret == K,\n}\npub fn reads() -> u8 { 7 }\n";
    let o = verify_src("reads", src).expect("reads must be present");
    assert!(
        o.is_verified(),
        "`K` is the compiled crate constant (7), so `ret == K` must be proved \
         despite the associated `Foo::K`, got: {o}"
    );
}

/// A constant declared inside a method or a nested function is not the one a contract
/// elsewhere means by its name. The crate has an `L` and an `M` of its own, so a mix-up
/// proves `ret == L` of a function that returns the local's value.
#[test]
fn a_nested_or_method_local_const_is_not_a_program_wide_name() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub const L: u8 = 40;\npub const M: u8 = 10;\npub struct Foo;\nimpl Foo { pub fn method(&self) -> u8 { const L: u8 = 4; L } }\npub fn outer() -> u8 { fn inner() -> u8 { const M: u8 = 1; M } inner() }\nspec! {\n    ensures: ret == L,\n}\npub fn reads_l() -> u8 { 4 }\nspec! {\n    ensures: ret == M,\n}\npub fn reads_m() -> u8 { 1 }\n";
    for (name, local) in [("reads_l", "L"), ("reads_m", "M")] {
        let o = verify_src(name, src).expect("contracted function must be present");
        assert!(
            matches!(&o, FnOutcome::Failed { kind, .. } if kind == "postcondition"),
            "`{local}` in `{name}`'s contract is the crate's, got: {o}"
        );
    }
}

/// A `const` whose body branches between two literal returns must not fold to the
/// first arm.
///
/// `K = if false { 7 } else { 8 }` is `8`, and rustc prints a CTFE body with one
/// `_0` arm per branch (`bb1: _0 = const 7_u8`, `bb2: _0 = const 8_u8`). Folding
/// the first arm stores `K = 7`, so `ensures: ret == 7` on a function that returns
/// `K` is reported **verified** -- a false proof about a value the constant never
/// has -- while the true claim `ret == 8` is refused. The folder instead follows
/// the `switchInt` on the discriminant's actual value, so it takes `bb2` and
/// stores `K = 8`: the true claim decides and the false one is refuted. (An
/// earlier fix refused a branching body outright; resolving the branch by value is
/// strictly more coverage with the same soundness.)
///
/// This is the *reachable* form of the bug: rustc emits a brace-block for an
/// `if`-based constant on **current stable** as well as on 1.85, so the hole was
/// not confined to the MSRV the earlier fix was written for.
#[test]
fn a_branching_const_does_not_fold_to_its_first_arm() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub const K: u8 = if false { 7 } else { 8 };\nspec! {\n    ensures: ret == 8,\n}\npub fn true_claim() -> u8 { K }\nspec! {\n    ensures: ret == 7,\n}\npub fn false_claim() -> u8 { K }\n";
    let true_claim = verify_src("true_claim", src).expect("true_claim must be present");
    let false_claim = verify_src("false_claim", src).expect("false_claim must be present");
    assert!(
        !false_claim.is_verified(),
        "`K` is 8, so `ret == 7` must not be reported verified, got: {false_claim}"
    );
    assert!(
        true_claim.is_verified(),
        "a branching const body folds to the *taken* arm, so `ret == 8` decides; \
         got: {true_claim}"
    );
}

/// The front end must not panic on a source that ends inside an unclosed block
/// comment.
///
/// `verify_file` scans the source for contracts *before* it runs rustc, so a
/// malformed file reaches `const_generic_params`. A `const` generic parameter
/// followed by an unterminated `/*` runs the comment skip to end-of-file; if the
/// skip then steps past the buffer, the slice panics. Malformed source is rustc's
/// error to report, not a crash here.
#[test]
fn an_unclosed_block_comment_after_const_is_not_a_panic() {
    use verif::mir::spec;
    for src in [
        "fn f<const /*",
        "fn f<const /*x",
        "fn f<const /* ",
        "fn f<const /*/",
        "fn f<const /*x*",
        "fn f<const /*x*/",
        "fn f<const /*\n",
    ] {
        // The property is "does not panic", so the call itself is the assertion.
        let _ = spec::extract(src);
    }
}

/// A `&[..]` of constants is lifted out of the function, under the name of its `impl`.
#[test]
fn what_is_lifted_out_of_a_method_is_found() {
    told_apart(
        r#"
fn at(a: &[u8; 2]) -> u8 { a[1] }
pub struct Few(u8);
pub trait Tr { fn m(&self) -> u8; fn n_cannot_prove_this(&self) -> u8; }
impl Tr for Few {
    spec! { ensures: ret == 4 }
    fn m(&self) -> u8 { at(&[3, 4]) }
    spec! { ensures: ret == 4 }
    fn n_cannot_prove_this(&self) -> u8 { at(&[4, 3]) }
}
impl Few {
    spec! { ensures: ret == 6 }
    pub fn own(&self) -> u8 { at(&[5, 6]) }
}
"#,
    );
}

/// rustc works out a constant for every size that the function is used with, and the program
/// does not compile where that panics. So a size with which it would is none to fail for, where
/// the constant is read.
#[test]
fn a_constant_that_panics_rules_a_size_out() {
    told_apart(
        r#"
pub struct Buf<const N: usize>([u8; N]);
impl<const N: usize> Buf<N> {
    const OK: () = assert!(N > 0);
    const LAST: usize = { let () = Self::OK; assert!(N <= 64); N - 1 };
    const MASK: usize = { assert!(N.is_power_of_two()); N - 1 };
    const MOST: usize = if N > 3 { N } else { 3 };

    /// ensures: ret == self.0[0]
    pub fn named(&self) -> u8 { let _ = Self::OK; self.0[0] }
    /// ensures: ret == self.0[0]
    pub fn named_cannot_prove_this(&self) -> u8 { self.0[0] }

    /// ensures: ret == self.0[0]
    pub fn block(&self) -> u8 { const { assert!(N > 0, "it is empty") }; self.0[0] }
    /// ensures: ret == self.0[1]
    pub fn block_cannot_prove_this(&self) -> u8 { const { assert!(N > 0) }; self.0[1] }

    /// ensures: !x || N > 2
    pub fn on_one_way(&self, x: bool) -> u8 { if x { const { assert!(N > 2) }; self.0[2] } else { 0 } }
    /// ensures: x || N > 2
    pub fn on_one_way_cannot_prove_this(&self, x: bool) -> u8 {
        if x { const { assert!(N > 2) }; self.0[2] } else { 0 }
    }

    /// ensures: ret < 64 && ret == N - 1
    pub fn of_another(&self) -> usize { Self::LAST }
    /// ensures: ret < 63
    pub fn of_another_cannot_prove_this(&self) -> usize { Self::LAST }

    /// ensures: ret == self.0[i & (N - 1)]
    pub fn a_mask(&self, i: usize) -> u8 { self.0[i & Self::MASK] }
    /// ensures: true
    pub fn a_mask_cannot_prove_this(&self, i: usize) -> u8 { self.0[i & (N - 1)] }

    /// ensures: ret >= 3 && ret >= N
    pub fn of_two_ways(&self) -> usize { Self::MOST }
    /// ensures: ret == N
    pub fn of_two_ways_cannot_prove_this(&self) -> usize { Self::MOST }

    /// ensures: N > 0
    pub fn in_what_it_calls(&self) { needs::<N>() }
    /// ensures: N > 1
    pub fn in_what_it_calls_cannot_prove_this(&self) { needs::<N>() }

    /// ensures: ret == Self::LAST
    pub fn in_the_contract(&self) -> usize { Self::LAST }
}
fn needs<const M: usize>() { const { assert!(M > 0) } }

pub struct Of<T>(T);
impl<T> Of<T> {
    const SOME: () = assert!(std::mem::size_of::<T>() != 0);
    /// ensures: ret > 0
    pub fn size(&self) -> usize { let _ = Self::SOME; std::mem::size_of::<T>() }
    /// ensures: ret > 0
    pub fn size_cannot_prove_this(&self) -> usize { std::mem::size_of::<T>() }
}
"#,
    );
    // A clause has no value either where such a constant has none, and that has to be shown.
    none_is_proved(
        r#"
pub struct Buf<const N: usize>([u8; N]);
impl<const N: usize> Buf<N> {
    const LAST: usize = { assert!(N > 0); N - 1 };
    /// ensures: ret == Self::LAST
    pub fn in_an_ensures(&self) -> usize { N.wrapping_sub(1) }
    /// requires: i <= Self::LAST
    /// ensures: ret == self.0[i]
    pub fn in_a_requires(&self, i: usize) -> u8 { self.0[i] }
}
"#,
    );
}

/// What a constant does with a size can be more than is followed. Then it is not known whether
/// there is such a program.
#[test]
fn a_size_that_may_not_compile_is_not_shown_to_fail() {
    let src = r#"
pub struct Buf<const N: usize>([u8; N]);
impl<const N: usize> Buf<N> {
    const OK: () = { let mut i = 0; while i < N { i += 1; } assert!(i > 0) };
    /// ensures: ret == self.0[0]
    pub fn first(&self) -> u8 { let _ = Self::OK; self.0[0] }
}
"#;
    let Some(o) = verify_src("first", src) else { return };
    assert!(matches!(o, FnOutcome::Incomplete { .. }), "{o}");
}

/// A constant in the body of a method goes by the name of the method, `S::m::K`, and its
/// definition by the `impl` that this is in. Two of one name in one function print alike.
#[test]
fn a_constant_in_the_body_of_a_method_is_its_own() {
    told_apart(
        r#"
pub struct S;
macro_rules! sized {
    ($t:ty) => {{ const SIZE: usize = core::mem::size_of::<$t>(); SIZE }};
}
impl S {
    /// ensures: ret == 5
    pub fn of_m(&self) -> usize { const K: usize = 5; K }
    /// ensures: ret == 6
    pub fn of_n(&self) -> usize { const K: usize = 2 * 3; K }
    /// ensures: ret == 5
    pub fn of_n_cannot_prove_this(&self) -> usize { const K: usize = 2 * 3; K }
}
pub trait Tr {
    const K: usize;
    /// ensures: ret == 9
    fn provided(&self) -> usize { const K: usize = 9; K }
    fn taken(a: &[u8], n: usize) -> usize;
}
pub enum Two {}
pub enum Four {}
impl Tr for Two {
    const K: usize = 11;
    /// requires: n < 10
    /// ensures: ret == a.len() / 2 + n
    fn taken(a: &[u8], n: usize) -> usize { a.len() / sized!(u16) + n }
}
impl Tr for Four {
    const K: usize = 12;
    /// requires: n < 10
    /// ensures: ret == a.len() / 4 + n
    fn taken(a: &[u8], n: usize) -> usize { a.len() / sized!(u32) + n }
}
pub struct G<const N: usize>;
impl<const N: usize> G<N> {
    /// requires: N < 9
    /// ensures: ret == N * 2
    pub fn doubled(&self) -> usize { const TWO: usize = 2; N * TWO }
    /// ensures: ret == 8
    pub fn of_four(&self) -> usize { G::<4>.doubled() }
    /// ensures: ret == 10
    pub fn of_four_cannot_prove_this(&self) -> usize { G::<4>.doubled() }
}
"#,
    );
    let src = r#"
pub struct S;
impl S {
    /// ensures: ret == 14
    pub fn shadowed(&self) -> usize { const K: usize = 5; { const K: usize = 7; K + K } }
}
"#;
    let Some(o) = verify_src("shadowed", src) else { return };
    assert!(o.to_string().contains("incomplete"), "{o}");
}

/// A table is lifted out of the constant that names it, and so stands under the name that is
/// printed over that constant. It is used by the whole path.
#[test]
fn what_is_lifted_out_of_a_constant_is_found() {
    told_apart(
        r#"
pub mod tables {
    pub const SMALL: &[u8] = &[1, 2, 3];
    pub static LARGE: &[(char, char)] = &[('a', 'c'), ('e', 'f'), ('x', 'z')];
    pub const NESTED: &[&[u8]] = &[&[1], &[4, 5]];
    pub struct S;
    impl S { pub const OWN: &'static [u16] = &[7, 8]; }
}
pub mod others { pub const SMALL: &[u8] = &[9]; }
spec! { ensures: ret == 12 }
pub fn of_each() -> u8 { tables::SMALL[2] + others::SMALL[0] }
spec! { ensures: ret == 6 }
pub fn of_each_cannot_prove_this() -> u8 { tables::SMALL[2] + others::SMALL[0] }
spec! { ensures: ret == 13 }
pub fn within() -> u16 { tables::NESTED[1][1] as u16 + tables::S::OWN[1] }
spec! { ensures: ret == 12 }
pub fn within_cannot_prove_this() -> u16 { tables::NESTED[1][1] as u16 + tables::S::OWN[1] }

fn is_in(c: char, r: &'static [(char, char)]) -> bool {
    use std::cmp::Ordering::*;
    let at = |&(lo, hi): &(char, char)| {
        if lo <= c && c <= hi { Equal } else if hi < c { Less } else { Greater }
    };
    r.binary_search_by(at).is_ok()
}
spec! { ensures: ret == matches!(c, 'a'..='c' | 'e' | 'f' | 'x'..='z') }
pub fn search(c: char) -> bool { is_in(c, tables::LARGE) }
spec! { ensures: ret == matches!(c, 'a'..='c' | 'e' | 'f' | 'x'..='y') }
pub fn search_cannot_prove_this(c: char) -> bool { is_in(c, tables::LARGE) }
"#,
    );
}

/// What `rustc` lifts out of a function in a module stands under the name of the function alone,
/// where no other has that name, and is used by its whole path.
#[test]
fn what_is_lifted_out_of_a_function_in_a_module_is_found() {
    let source = r#"
pub mod m {
    /// ensures: ret == 90
    pub fn plain() -> u8 { let x: &'static u8 = &b'Z'; *x }
    /// ensures: ret == 91
    pub fn plain_cannot_prove_this() -> u8 { let x: &'static u8 = &b'Z'; *x }
    /// ensures: ret == 90
    pub fn in_a_closure() -> u8 { let f = || { let x: &'static u8 = &b'Z'; *x }; f() }
    /// ensures: ret == 91
    pub fn in_a_closure_cannot_prove_this() -> u8 { let f = || { let x: &'static u8 = &b'Z'; *x }; f() }
    pub fn generic<T>() -> usize { let x: &'static usize = &(3 + 4); *x + const { 5 } }
    /// ensures: ret == 12
    pub fn of_a_generic() -> usize { generic::<u8>() }
    /// ensures: ret == 13
    pub fn of_a_generic_cannot_prove_this() -> usize { generic::<u8>() }
    /// ensures: ret == 7
    pub fn its_own() -> u8 { const K: &u8 = &(3 + 4); *K }
    /// ensures: ret == 8
    pub fn its_own_cannot_prove_this() -> u8 { const K: &u8 = &(3 + 4); *K }
    pub const K: &[u8] = &[1, 2, 3];
    /// ensures: ret == 2
    pub fn an_item() -> u8 { K[1] }
    /// ensures: ret == 3
    pub fn an_item_cannot_prove_this() -> u8 { K[1] }
    pub static L: &[u8] = &[1, 2, 3];
    /// ensures: ret == 2
    pub fn a_static() -> u8 { L[1] }
    /// ensures: ret == 3
    pub fn a_static_cannot_prove_this() -> u8 { L[1] }
    /// ensures: ret == 90
    pub fn a_block() -> u8 { *const { &b'Z' } }
    /// ensures: ret == 91
    pub fn a_block_cannot_prove_this() -> u8 { *const { &b'Z' } }
    pub trait Tr { fn d(&self) -> u8 { let x: &'static u8 = &b'Z'; *x } }
    pub struct S;
    impl Tr for S {}
    /// ensures: ret == 90
    pub fn a_default() -> u8 { S.d() }
    /// ensures: ret == 91
    pub fn a_default_cannot_prove_this() -> u8 { S.d() }
    pub mod inner {
        /// ensures: ret == 90
        pub fn deeper() -> u8 { let x: &'static u8 = &b'Z'; *x }
        /// ensures: ret == 91
        pub fn deeper_cannot_prove_this() -> u8 { let x: &'static u8 = &b'Z'; *x }
    }
    /// ensures: ret == 90
    pub fn nested() -> u8 { fn g() -> u8 { let x: &'static u8 = &b'Z'; *x } g() }
    /// ensures: ret == 91
    pub fn nested_cannot_prove_this() -> u8 { fn g() -> u8 { let x: &'static u8 = &b'Z'; *x } g() }
}
/// ensures: ret == (b.len() > 0 && b[b.len() - 1] == 90)
pub fn at_the_root(b: &[u8]) -> bool { b.last() == Some(&b'Z') }
/// ensures: ret == (b.len() > 0 && b[b.len() - 1] == 91)
pub fn at_the_root_cannot_prove_this(b: &[u8]) -> bool { b.last() == Some(&b'Z') }
pub mod one { pub fn alike(x: Option<&u8>) -> bool { x == Some(&1) } }
pub mod two { pub fn alike(x: Option<&u8>) -> bool { x == Some(&2) } }
/// ensures: !ret
pub fn both(x: Option<&u8>) -> bool { one::alike(x) && two::alike(x) }
/// ensures: !ret
pub fn either_cannot_prove_this(x: Option<&u8>) -> bool { one::alike(x) || two::alike(x) }
"#;
    sorted(source);
}

/// A module can be called like a type, and what is in it is not what the type has: `u8::BITS` is
/// the constant of the module, in a body, in a contract and in the length of an array.
#[test]
fn a_module_that_is_called_like_a_type_has_constants_of_its_own() {
    sorted(
        r#"
pub mod u8 { pub const MIN: u32 = 9; pub const BITS: u32 = 3; }
pub mod f64 { pub const EPSILON: core::primitive::f64 = 3.0; }
pub mod m {
pub mod u16 { pub const BITS: u32 = 3; } pub use u16 as i64;
pub mod n {
/// ensures: ret == u16::BITS
pub fn n1() -> u32 { 16 }
/// ensures: ret == super::u16::BITS
pub fn n2() -> u32 { 3 }
/// ensures: ret == super::u16::BITS
pub fn n2_cannot_prove_this() -> u32 { 16 }
}
/// ensures: ret == u16::BITS
pub fn n3() -> u32 { 3 }
/// ensures: ret == u16::BITS
pub fn n3_cannot_prove_this() -> u32 { 16 }
/// ensures: ret == i64::BITS
pub fn n4() -> u32 { 3 }
/// ensures: ret == i64::BITS
pub fn n4_cannot_prove_this() -> u32 { 64 }
}
/// ensures: ret == u8::BITS
pub fn a() -> u32 { 3 }
/// ensures: ret == u8::BITS
pub fn a_cannot_prove_this() -> u32 { 8 }
pub mod char { pub const MIN: u32 = 5; }
/// ensures: ret == 9
pub fn low() -> u32 { u8::MIN }
/// ensures: ret == 0
pub fn low_cannot_prove_this() -> u32 { u8::MIN }
/// ensures: ret == 3
pub fn b() -> u32 { u8::BITS }
/// ensures: ret == 8
pub fn b_cannot_prove_this() -> u32 { u8::BITS }
/// ensures: ret == 5
pub fn first() -> u32 { char::MIN }
/// ensures: ret == 0
pub fn first_cannot_prove_this() -> u32 { char::MIN }
/// ensures: ret == f64::EPSILON
pub fn c() -> core::primitive::f64 { 3.0 }
/// ensures: ret == f64::EPSILON
pub fn c_cannot_prove_this() -> core::primitive::f64 { core::f64::EPSILON }
/// ensures: ret == u8::BITS as u8
pub fn d() -> core::primitive::u8 { 3 }
pub struct A { x: [core::primitive::u8; u8::BITS as usize] }
/// ensures: ret == 3
pub fn e(a: &A) -> usize { a.x.len() }
/// ensures: ret == 8
pub fn e_cannot_prove_this(a: &A) -> usize { a.x.len() }
pub mod i32 { pub fn wrapping_add(x: u32, _: u32) -> u32 { x } pub fn from(_: u32) -> u32 { 7 } }
/// ensures: ret == i32::wrapping_add(x, y)
pub fn g(x: u32, y: u32) -> u32 { x }
/// ensures: ret == i32::wrapping_add(x, y)
pub fn g_cannot_prove_this(x: u32, y: u32) -> u32 { x.wrapping_add(y) }
/// ensures: ret == i32::from(x)
pub fn h(x: u32) -> u32 { 7 }
/// ensures: ret == i32::from(x)
pub fn h_cannot_prove_this(x: u32) -> u32 { x }
/// ensures: ret == u32::MAX
pub fn j() -> u32 { 4294967295 }
pub enum E { A = u8::BITS as isize, B }
/// ensures: ret == 4
pub fn k() -> isize { E::B as isize }
/// ensures: ret == 9
pub fn k_cannot_prove_this() -> isize { E::B as isize }
"#,
    );
    // Whether there is one in it is not known.
    none_is_proved(
        r#"
macro_rules! more { () => { pub const LOW: u32 = 3; } }
pub mod usize { more!(); }
/// ensures: ret == usize::BITS
pub fn bits() -> u32 { 64 }
"#,
    );
}

/// `core::usize::MAX` is in a module of the library, as all of them were before 1.43.
#[test]
fn the_old_constants_of_the_library_have_a_value() {
    sorted(
        r#"
/// ensures: ret == usize::MAX
pub fn a() -> usize { core::usize::MAX }
/// ensures: ret == i32::MIN
pub fn b() -> i32 { std::i32::MIN }
/// ensures: ret == u128::MAX
pub fn c() -> u128 { core::u128::MAX }
/// ensures: ret > 3.1 && ret < 3.2
pub fn d() -> f64 { core::f64::consts::PI }
/// ensures: ret > 0.0 && ret < 0.001
pub fn e() -> f32 { std::f32::EPSILON }
/// ensures: ret > 1000000.0
pub fn f() -> f64 { std::f64::MAX }
/// ensures: ret > 2.7 && ret < 2.8
pub fn g() -> f64 { std::f64::consts::E }
/// ensures: ret != ret
pub fn h() -> f64 { std::f64::NAN }
/// ensures: ret > 1000000.0
pub fn i() -> f64 { std::f64::INFINITY }
/// ensures: ret == 8
pub fn j() -> u32 { core::f32::DIGITS + core::f32::RADIX }
/// ensures: ret == '\u{fffd}'
pub fn l() -> char { core::char::REPLACEMENT_CHARACTER }
/// ensures: ret > 0.0
pub fn n() -> f64 { f64::MIN_POSITIVE }
/// ensures: ret == usize::MAX - 1
pub fn a_cannot_prove_this() -> usize { core::usize::MAX }
/// ensures: ret == 0
pub fn b_cannot_prove_this() -> i32 { std::i32::MIN }
/// ensures: ret == char::MAX && ret == '\u{10ffff}' && c >= char::MIN
pub fn k(c: char) -> char { if c > core::char::MAX { c } else { core::char::MAX } }
/// ensures: ret == ' '
pub fn l_cannot_prove_this() -> char { char::REPLACEMENT_CHARACTER }
pub fn room(n: usize) -> usize { if n > core::usize::MAX / 2 { core::usize::MAX } else { n * 2 } }
pub fn room_cannot_prove_this(n: usize) -> usize { if n > core::usize::MAX / 2 + 1 { 0 } else { n * 2 } }
"#,
    );
}

/// rustc prints `u8::MAX` for the number 255, and for the `MAX` of a module `u8` too.
#[test]
fn a_constant_that_prints_like_a_number_is_not_taken_for_one() {
    for source in [
        "mod i8 { pub const MIN: i32 = 5; }\n/// ensures: ret == -128\n\
         pub fn f() -> i32 { i8::MIN }\n",
        "mod u8 { pub const MAX: u32 = 5; }\n/// ensures: ret == 255\n\
         pub fn f() -> u32 { u8::MAX }\n",
        "fn u16() -> u32 { const MAX: u32 = 5; MAX }\n/// ensures: ret == 65535\n\
         pub fn f() -> u32 { u16() }\n",
    ] {
        none_is_proved(source);
    }
}
