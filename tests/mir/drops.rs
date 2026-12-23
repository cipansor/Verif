//! Destructors, diverging calls and panic messages.

use crate::support::{outcome, verify_realistic, verify_src};
use verif::mir::verify::FnOutcome;

/// A user function returning `!` is reported as a diverging call, not a panic.
///
/// `die() -> ! { loop {} }` never returns, so a reachable call to it is a
/// reachable failure -- but the failure is an infinite loop, not a panic. The
/// report used to say `panic: die`, naming an event that never occurs. The kind is
/// read from the callee's name, and an unrecognised `!`-returning function is
/// `diverges`, which is the honest label.
#[test]
fn a_non_panicking_diverging_call_is_not_labelled_a_panic() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub fn die() -> ! { loop {} }\nspec! {\n    requires: true,\n    ensures: ret == 1,\n}\npub fn f(x: u8) -> u8 { if x == 0 { die(); } 1 }\n";
    let Some(o) = verify_src("f", src) else { return };
    match o {
        FnOutcome::Failed { kind, .. } => {
            assert!(
                kind.contains("diverges"),
                "a user `!`-returning function must be labelled `diverges`, not `panic`: got `{kind}`"
            );
            assert!(
                !kind.contains("panic"),
                "a non-panicking diverging call must not be labelled a panic: got `{kind}`"
            );
        }
        other => panic!("a reachable call to a `!` function must fail, got: {other}"),
    }
}

/// A real panic *is* labelled a panic, so the label still distinguishes the two.
///
/// The companion to the test above: the fix must not flatten every diverging call
/// to `diverges`. An `assert!` is a panic, and the report says so.
#[test]
fn a_panicking_diverging_call_is_labelled_a_panic() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    ensures: ret == 1,\n}\npub fn f(x: u8) -> u8 { if x == 0 { panic!(\"boom\"); } 1 }\n";
    let Some(o) = verify_src("f", src) else { return };
    match o {
        FnOutcome::Failed { kind, .. } => {
            assert!(kind.contains("panic"), "a real panic must be labelled `panic`: got `{kind}`")
        }
        other => panic!("an unguarded panic must fail, got: {other}"),
    }
}

/// `assert!` is a promise, and the frontend now checks it instead of dropping it.
///
/// `assert!(x <= 200)` lowers to a `switchInt` that routes the *failing* case into
/// a diverging call to `core::panicking::panic`, with no `[return: bbN]` arm. The
/// parser only recognised the `[return:` shape, so the terminator came back
/// `Unknown("missing")`, the path was reported unmodelled, and the whole function
/// was `Incomplete` -- the assert, the most ordinary safety guard in Rust, was
/// never checked at all. Both halves are pinned here: the guard is *discharged*
/// under a precondition that implies it, and *refuted* with a real counterexample
/// when it is not.
#[test]
fn an_assert_is_checked_and_discharged_under_its_precondition() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: x <= 200,\n    ensures: ret == 1,\n}\npub fn f(x: u8) -> u8 { assert!(x <= 200); 1 }\n";
    let o = verify_src("f", src).expect("f must be in the report");
    assert!(
        o.is_verified(),
        "the guard follows from the precondition, so the assert cannot fire: {o}"
    );
}

/// The teeth: with no precondition the assert is a real panic, and it is reported.
///
/// The counterexample is a value above 200, which is exactly the input the assert
/// exists to reject. Reading the diverging call as a harmless drop would instead
/// have left the function `Incomplete`, which is a lost proof of nothing -- this
/// makes the missing precondition a *failure*, the sound direction.
#[test]
fn an_unproved_assert_is_refuted_with_a_counterexample() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    ensures: ret == 1,\n}\npub fn f(x: u8) -> u8 { assert!(x <= 200); 1 }\n";
    let o = verify_src("f", src).expect("f must be in the report");
    match o {
        FnOutcome::Failed { kind, detail, .. } => {
            assert!(
                kind.contains("assertion failed: x <= 200"),
                "the report should name the failed assertion, got `{kind}`"
            );
            assert!(!detail.is_empty(), "a failure must carry a counterexample");
        }
        other => panic!("an assert with no guard must fail, got: {other}"),
    }
}

/// An assert is *assumed* on the fall-through path, so the code after it can rely
/// on the guard -- the same rule the `assert` terminator already had.
///
/// Without this the guard would be checked and then thrown away, so `x + 1` after
/// `assert!(x <= 200)` would be reported as a possible overflow even though the
/// assert rules it out. The postcondition `ret == x + 1` is what makes the
/// assumption load-bearing: it only holds if the guard is carried forward.
#[test]
fn an_assert_guard_is_assumed_by_the_code_after_it() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: x <= 200,\n    ensures: ret == x + 1,\n}\npub fn f(x: u8) -> u8 { assert!(x <= 200); x + 1 }\n";
    let o = verify_src("f", src).expect("f must be in the report");
    assert!(o.is_verified(), "the assert must be assumed on the fall-through path: {o}");
}

/// `debug_assert!` lowers the same way, so it is checked and assumed too.
#[test]
fn a_debug_assert_is_checked_like_an_assert() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: x <= 200,\n    ensures: ret == 1,\n}\npub fn f(x: u8) -> u8 { debug_assert!(x <= 200); 1 }\n";
    let o = verify_src("f", src).expect("f must be in the report");
    assert!(o.is_verified(), "a debug_assert is the same terminator as an assert: {o}");
}

/// `panic!` is a reachable failure, so an unguarded one is refuted, and a guarded
/// one is proved unreachable.
///
/// The message is carried from the string literal the dump passes, so the report
/// names the panic rather than the mangled callee path.
#[test]
fn a_panic_is_refuted_unless_its_guard_excludes_it() {
    let unguarded = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    ensures: ret == 1,\n}\npub fn f(x: u8) -> u8 { if x == 0 { panic!(\"zero\"); } 1 }\n";
    let o = verify_src("f", unguarded).expect("f must be in the report");
    match o {
        FnOutcome::Failed { kind, .. } => {
            assert!(kind.contains("zero"), "the report should name the panic, got `{kind}`");
        }
        other => panic!("an unguarded panic must fail, got: {other}"),
    }
    let guarded = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: x != 0,\n    ensures: ret == 1,\n}\npub fn f(x: u8) -> u8 { if x == 0 { panic!(\"zero\"); } 1 }\n";
    let o = verify_src("f", guarded).expect("f must be in the report");
    assert!(o.is_verified(), "the precondition excludes the panic: {o}");
}

/// A *formatted* panic message is recovered from the `core::fmt` chain, not from
/// a literal operand.
///
/// Edition 2024 never puts `panic!("bad {}", x)` in the MIR as one string: the
/// pieces are a promoted `&[&str]` and the placeholders are separate `rt::Argument`
/// values, assembled by `Arguments::new_v1` on 1.85 and by
/// `Arguments::new::<LEN, _>` (a single encoded byte template) on stable. Both
/// spellings have to be read, and this test is what pins that -- it runs on
/// whichever toolchain `VERIF_RUSTC` names, so the two shapes are covered by the
/// same assertion on the two toolchains the gate uses.
#[test]
fn a_formatted_panic_message_is_recovered_from_the_fmt_chain() {
    let unguarded = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    ensures: ret == 1,\n}\npub fn f(x: u8) -> u8 { if x == 0 { panic!(\"bad {}\", x); } 1 }\n";
    let Some(o) = verify_src("f", unguarded) else { return };
    match o {
        FnOutcome::Failed { kind, .. } => {
            assert!(
                kind.contains("bad {}"),
                "the report should name the panic's pieces, got `{kind}`"
            );
        }
        other => panic!("a formatted panic with no guard must fail, got: {other}"),
    }
    // A formatted `assert!` is the same chain with the guard in front of it.
    let guarded = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: x <= 100,\n    ensures: ret == 1,\n}\npub fn f(x: u8) -> u8 { assert!(x <= 100, \"bad {}\", x); 1 }\n";
    let o = verify_src("f", guarded).expect("f must be in the report");
    assert!(o.is_verified(), "the precondition implies the formatted assert: {o}");
    let misguarded = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    ensures: ret == 1,\n}\npub fn f(x: u8) -> u8 { assert!(x <= 100, \"bad {}\", x); 1 }\n";
    let o = verify_src("f", misguarded).expect("f must be in the report");
    match o {
        FnOutcome::Failed { kind, .. } => assert!(
            kind.contains("bad {}"),
            "the formatted assert should be named by its pieces, got `{kind}`"
        ),
        other => panic!("an unguarded formatted assert must fail, got: {other}"),
    }
    // `panic!("{}", x)` has no literal piece at all -- it lowers to a
    // `panic_display::<u8>` / `panic_cold_display::<u8>` call -- so there is no
    // message to recover and the callee's own name is the fallback. It must be the
    // *name*, read through the generics, and not the type arguments: the report
    // used to read `<u8>`, which is a mangled path rather than a fallback. The
    // two toolchains spell the callee differently, so only the shape is pinned.
    let no_pieces = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    ensures: ret == 1,\n}\npub fn f(x: u8) -> u8 { if x == 0 { panic!(\"{}\", x); } 1 }\n";
    let o = verify_src("f", no_pieces).expect("f must be in the report");
    match o {
        FnOutcome::Failed { kind, .. } => assert!(
            kind.contains("display") && !kind.contains('<'),
            "the fallback should be the callee's name, not its generics, got `{kind}`"
        ),
        other => panic!("an unguarded panic must fail, got: {other}"),
    }
}

/// The other two panicking macros name their own message too.
///
/// `unreachable!()` and `todo!()` pass a *literal*, so they take the
/// `core::panicking::panic(const "…")` / `Arguments::from_str` path rather than the
/// `core::fmt` chain, and the report should carry the text the programmer wrote --
/// not the mangled callee. They are here because a fix aimed at the formatted case
/// must not regress the plain one.
#[test]
fn a_literal_panic_macro_names_its_message() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    ensures: ret == 1,\n}\npub fn f(x: u8) -> u8 { if x == 0 { unreachable!(); } 1 }\n";
    let Some(o) = verify_src("f", src) else { return };
    match o {
        FnOutcome::Failed { kind, .. } => assert!(
            kind.contains("entered unreachable code"),
            "the report should carry the macro's text, got `{kind}`"
        ),
        other => panic!("an unguarded `unreachable!` must fail, got: {other}"),
    }
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    ensures: ret == 1,\n}\npub fn f(x: u8) -> u8 { if x == 0 { todo!(); } 1 }\n";
    let o = verify_src("f", src).expect("f must be in the report");
    match o {
        FnOutcome::Failed { kind, .. } => assert!(
            kind.contains("not yet implemented"),
            "the report should carry the macro's text, got `{kind}`"
        ),
        other => panic!("an unguarded `todo!` must fail, got: {other}"),
    }
}

/// The bounds check rustc inserts for `xs[0]` is a diverging call too, and it is
/// proved unreachable from the length precondition.
///
/// This is the shape an ordinary slice access lowers to, so the check is what
/// makes a `&[T]` argument safe to reason about at all.
#[test]
fn an_index_bounds_check_is_proved_unreachable() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: xs.len() >= 1,\n    ensures: ret == 0,\n}\npub fn f(xs: &[u8]) -> u8 { xs[0] * 0 }\n";
    let o = verify_src("f", src).expect("f must be in the report");
    assert!(o.is_verified(), "the length precondition rules the bounds check out: {o}");
}

/// A diverging call in its *cleanup* form is recognised too (review C1b).
///
/// With a live `Drop` local, rustc prints the diverging call's single successor as
/// its cleanup edge (`_4 = core::panicking::panic(…) -> bb4`, with `bb4 (cleanup)`)
/// rather than the `-> unwind continue` arm the parser first recognised. That line
/// matched neither the `-> [return:` nor the `-> unwind` shape, so the whole path
/// was still dropped -- an `assert!` in any function with a live RAII local (`Vec`,
/// `String`, `Box`, a lock guard) was never checked. The parser now combines the
/// `!`-typed destination with the `(cleanup)` marker and reads it as a diverging
/// call, so the assert is a real failure again.
///
/// The `drop(_2)` line is still unmodelled (review C1), so a *guarded* version is
/// `incomplete` for that reason -- but the *unguarded* one is a definite `FAILED`
/// with the counterexample, which is the sound direction: a missing precondition
/// is a failure, not a silently dropped check.
#[test]
fn a_diverging_call_in_a_function_with_a_drop_local_is_checked() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub struct Guard(pub u8);\nimpl Drop for Guard {\n    fn drop(&mut self) {}\n}\nspec! {\n    ensures: ret == 1,\n}\npub fn f(x: u8) -> u8 { let _g = Guard(0); assert!(x < 200); 1 }\n";
    let o = verify_src("f", src).expect("f must be in the report");
    match o {
        FnOutcome::Failed { kind, detail, .. } => {
            assert!(
                kind.contains("assertion failed: x < 200"),
                "the cleanup-form assert must be named, got `{kind}`"
            );
            assert!(!detail.is_empty(), "a failure must carry a counterexample");
        }
        other => panic!(
            "an unguarded assert with a live Drop local must be a failure, not a \
             dropped path, got: {other}"
        ),
    }
}

/// C1: a `drop` terminator is modelled, not dropped.
///
/// The review's exit criterion for C1 was a `guarded`/`misguarded` pair on a
/// function holding a live `Drop` local: the first verifies, the second is
/// refuted. It runs here on inline source so the shape is pinned even if the
/// corpus is edited, and it asserts the *verdict*, not merely "not incomplete" --
/// a fix that refused every `drop` would pass the second and fail the first.
#[test]
fn a_drop_terminator_is_modelled_and_its_destructor_runs() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub struct Guard(pub u8);
impl Drop for Guard {
    fn drop(&mut self) {}
}

spec! {
    requires: x < 200,
    ensures: ret == 1,
}
pub fn guarded(x: u8) -> u8 {
    let _g = Guard(0);
    assert!(x < 200);
    1
}

spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn misguarded(x: u8) -> u8 {
    let _g = Guard(0);
    assert!(x < 200);
    1
}
"#;
    let Some(g) = verify_src("guarded", src) else { return };
    assert!(
        g.is_verified(),
        "a function holding a live `Drop` local with a satisfied assert must verify, got: {g}"
    );
    let Some(m) = verify_src("misguarded", src) else { return };
    match m {
        FnOutcome::Failed { kind, .. } => assert!(
            kind.starts_with("panic"),
            "the misguarded assert must be refuted as a panic, got `{kind}`"
        ),
        other => panic!("the misguarded assert is reachable and must be refuted, got: {other}"),
    }
}

/// C1 soundness: a destructor's *body* is executed, so its panic is an obligation.
///
/// This is the direction that makes the model safe. Treating every `drop` as a
/// no-op -- the tempting way to make RAII locals decide -- would report the
/// unguarded function `verified`, but the destructor panics for `x >= 10`. The
/// guarded companion is the positive control: refusing every `drop` would leave
/// it undecided, so the pair pins both that the destructor runs and that the tool
/// is not merely refusing the shape.
#[test]
fn a_destructor_body_is_executed_and_its_panic_is_an_obligation() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub struct PanicGuard { pub v: u8 }
impl Drop for PanicGuard {
    fn drop(&mut self) {
        assert!(self.v < 10);
    }
}

spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn unguarded(x: u8) -> u8 {
    let _p = PanicGuard { v: x };
    1
}

spec! {
    requires: x < 10,
    ensures: ret == 1,
}
pub fn guarded(x: u8) -> u8 {
    let _p = PanicGuard { v: x };
    1
}
"#;
    let Some(u) = verify_src("unguarded", src) else { return };
    match u {
        FnOutcome::Failed { kind, detail, .. } => {
            assert!(
                kind.starts_with("panic"),
                "the destructor's assert must be a refuted panic, got `{kind}`"
            );
            assert!(
                kind.contains("v < 10"),
                "the refuted obligation must be the destructor's own assert, got: `{kind}` \
                 with witness {detail}"
            );
        }
        other => panic!(
            "a destructor that panics for `x >= 10` must be refuted, got: {other} -- \
             treating the drop as a no-op would have proved it"
        ),
    }
    let Some(g) = verify_src("guarded", src) else { return };
    assert!(g.is_verified(), "the guarded destructor cannot panic, got: {g}");
}

/// C1: a container whose destructor the tool cannot represent is *refused*.
///
/// An `Rc<T>` local's destructor decrements a refcount and may free the
/// allocation, which is not a bit-vector fact. Assuming the `drop` were a no-op
/// would be a false proof whenever the destructor's effect is observable, so the
/// honest answer is a refusal -- not a verdict. This is the case the dump cannot
/// tell apart from a struct holding a user-`Drop` field (both print
/// `drop(_x) -> [return: …]`), which is why the no-op is not taken here.
/// (A `String` and a `Box<u8>` *are* glue-free, so they are no longer this
/// example; an `Rc` has no modelled field set.)
#[test]
fn an_unmodelled_drop_is_refused_not_assumed_away() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn owns_rc(r: std::rc::Rc<u8>) -> u8 {
    let _owned = r;
    1
}
"#;
    let Some(o) = verify_src("owns_rc", src) else { return };
    match o {
        FnOutcome::Incomplete { .. } | FnOutcome::Skipped { .. } => {}
        other => panic!(
            "an `Rc` drop is not representable and must be refused, got: {other} -- \
             a verdict here would be a false proof"
        ),
    }
}

/// C1, on the corpus: the `Drop` fixtures decide, and the false ones are refuted.
///
/// The review's exit criterion is stated on `guard_guarded` (verifies) and
/// `guard_misguarded` (refuted). This asserts the corpus copies of those, plus the
/// destructor-panic pair, so a regression in the corpus cannot pass unnoticed --
/// `realistic.rs` is scored by a floor, and a fixture that flipped to `incomplete`
/// would lower the score without failing the floor test.
#[test]
fn the_drop_fixtures_decide_and_the_false_ones_are_refuted() {
    let names = [
        "guard_is_dropped_cleanly",
        "guard_guarded",
        "destructor_panic_guarded",
        "guard_misguarded_cannot_prove_this",
        "destructor_panic_cannot_prove_this",
        "rc_drop_is_refused",
    ];
    let Some(report) = verify_realistic(&names) else { return };

    for name in ["guard_is_dropped_cleanly", "guard_guarded", "destructor_panic_guarded"] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    for name in ["guard_misguarded_cannot_prove_this", "destructor_panic_cannot_prove_this"] {
        let o = outcome(&report, name);
        match o {
            FnOutcome::Failed { kind, .. } => assert!(
                kind.starts_with("panic"),
                "`{name}` must be refuted as a reachable panic, got `{kind}`"
            ),
            other => panic!(
                "`{name}` has a reachable panic and must be refuted, got: {other} -- \
                 treating the `drop` as a no-op, or dropping the path at it, would hide it"
            ),
        }
    }
    // A container drop is a refusal, not a verdict.
    match outcome(&report, "rc_drop_is_refused") {
        FnOutcome::Incomplete { .. } | FnOutcome::Skipped { .. } => {}
        other => panic!("an `Rc` drop must be refused, got: {other}"),
    }
}

/// A combinator that *destroys* its unused operand must respect that operand's
/// drop glue, or it is a false proof.
///
/// `Result::unwrap_or_default` consumes the receiver and destroys the error value
/// on the `Err` branch. The model checked only that the payload and the default
/// were scalar words, so a `Result<u8, Boom>` whose `Boom` destructor panics was
/// reported panic-free -- while a real call unwinds. The same holds for
/// `unwrap_or`, `or`, and `and`, which drop the operand they do not return. Each
/// is now refused when the dropped type's glue is not representable, which is the
/// honest answer rather than an assumed no-op.
#[test]
fn a_combinator_that_destroys_a_value_respects_its_drop_glue() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub struct Boom;
impl Drop for Boom {
    fn drop(&mut self) {
        panic!("boom");
    }
}

spec! {
    requires: true,
    ensures: ret <= 255,
}
pub fn boom_default(r: Result<u8, Boom>) -> u8 {
    r.unwrap_or_default()
}

spec! {
    requires: true,
    ensures: ret <= 255,
}
pub fn boom_or(r: Result<u8, Boom>) -> u8 {
    r.unwrap_or(7)
}
"#;
    for name in ["boom_default", "boom_or"] {
        let Some(o) = verify_src(name, src) else { return };
        // Pinned as `Incomplete`, not `Incomplete | Skipped`: the contracts here
        // (`ret <= 255`) are readable, so a `Skipped` would mean the contract
        // stopped being read -- a different defect that this check should not
        // silently accept. Measured, both are `Incomplete` (the destructor's glue
        // is not representable), so the exact kind is the honest pin.
        match o {
            FnOutcome::Incomplete { .. } => {}
            other => panic!(
                "`{name}` destroys a `Boom` whose destructor panics and must be refused \
                 as `Incomplete`, got: {other} -- a `verified` here is a false proof"
            ),
        }
    }
}

/// A destructor is run like any call, so what is in it has to be modelled too: a value
/// wider than the engine's words is a reason to stop, and not to crash.
#[test]
fn a_destructor_with_a_128_bit_value_is_refused() {
    let source = "pub struct W;\nimpl Drop for W {\n    \
                  fn drop(&mut self) { let b = 1u64 as u128 * 3; let _ = b; }\n}\n\
                  /// ensures: ret == 1\npub fn f() -> u8 { let _w = W; 1 }\n";
    let Some(o) = verify_src("f", source) else { return };
    assert!(matches!(o, FnOutcome::Incomplete { .. }) && o.to_string().contains("64"), "{o}");
}
