//! Regressions grouped by the review that found them.
//!
//! Review round: field drop glue, `unwrap_or`, unwind accounting, edition
//! resolution, and rotate widths.
//!
//! Nine findings from an adversarial review, each reproduced before being fixed.
//! They fall into four families: drop glue (F1/F2/F3), unwinding (F4/F5), edition
//! resolution (F6/F7), and width/precision (F8/F9).

use crate::driver::probe_opts;
use crate::support::{rustc, verify_src};
use verif::mir::verify;
use verif::mir::verify::FnOutcome;

/// F1/F3: a struct whose field has its own destructor must not be treated as
/// fully dropped after the outer user destructor.
///
/// `Outer { inner: Inner }` with `impl Drop for Outer` and `impl Drop for
/// Inner` destroys *both*: the user body runs, then each field's glue. The
/// model ran the user body and stopped, so a panicking `Inner::drop` was never
/// seen and the function was a false `Verified`. The fix refuses the shape --
/// a field whose type has glue this tool cannot execute -- which is the honest
/// answer: the drop is unmodelled, not proved safe.
#[test]
fn a_field_with_its_own_destructor_is_refused_not_assumed_safe() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub struct Inner { pub v: u8 }
impl Drop for Inner {
    fn drop(&mut self) { assert!(self.v < 10); }
}
pub struct Outer { pub inner: Inner }
impl Drop for Outer {
    fn drop(&mut self) {}
}

spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn outer_with_panicking_field(x: u8) -> u8 {
    let _o = Outer { inner: Inner { v: x } };
    1
}

spec! {
    requires: x < 10,
    ensures: ret == 1,
}
pub fn outer_guarded(x: u8) -> u8 {
    let _o = Outer { inner: Inner { v: x } };
    1
}
"#;
    // The unguarded one must NOT be `Verified`: the field's destructor panics
    // for `x >= 10`, and the model cannot run it, so it is a refusal.
    let Some(u) = verify_src("outer_with_panicking_field", src) else { return };
    assert!(
        !u.is_verified(),
        "a struct whose field has a panicking destructor must not be `Verified`, got: {u}"
    );
    // The guarded companion is refused too (same shape), which is the point:
    // the refusal is about the *shape*, not about whether the panic is
    // reachable. It must not be a false `Verified`.
    let Some(g) = verify_src("outer_guarded", src) else { return };
    assert!(
        !g.is_verified(),
        "the guarded companion is the same unmodelled shape and must not verify, got: {g}"
    );
}

/// F2: `Result::unwrap_or` destroys the error value on the `Err` branch, so a
/// panicking error destructor must not be assumed away.
///
/// `r.unwrap_or(0)` on `Result<u8, E>` with `impl Drop for E { panic }` panics
/// on the `Err` branch, but the model treated `unwrap_or` as total (it has no
/// panic obligation for the *tag*). The fix reads the error type from the
/// receiver and refuses when its glue is unmodelled; a scalar error type still
/// decides, which is the positive control that the refusal is not blanket.
#[test]
fn unwrap_or_refuses_an_error_type_whose_drop_is_unmodelled() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub struct Boom;
impl Drop for Boom {
    fn drop(&mut self) { assert!(false); }
}

spec! {
    requires: true,
    ensures: ret <= 255,
}
pub fn unwrap_or_dropping_error(r: Result<u8, Boom>) -> u8 {
    r.unwrap_or(0)
}

spec! {
    requires: true,
    ensures: ret <= 255,
}
pub fn unwrap_or_scalar_error(r: Result<u8, u8>) -> u8 {
    r.unwrap_or(0)
}
"#;
    let Some(d) = verify_src("unwrap_or_dropping_error", src) else { return };
    assert!(
        !d.is_verified(),
        "`unwrap_or` on an error type with a panicking destructor must not verify, got: {d}"
    );
    let Some(s) = verify_src("unwrap_or_scalar_error", src) else { return };
    assert!(
        s.is_verified(),
        "`unwrap_or` on a scalar error type must still verify (positive control), got: {s}"
    );
}

/// F4/F5: the unwind bound counts *latch traversals*, not raw block entries.
///
/// A loop that runs exactly `N` iterations needs `N + 1` entries to its header
/// (the last evaluates the guard and exits), so `unwind: N` rejected it. A
/// loop-free helper called more than once from one function also tripped the
/// bound, because the counter was keyed by block without regard to *which*
/// invocation. Both are fixed by counting back-edge traversals; the bound is
/// now the number of iterations, which is what a caller means.
#[test]
fn the_unwind_bound_counts_iterations_not_header_entries() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: true,
    unwind: 3,
    ensures: ret == 3,
}
pub fn while_exact() -> u32 {
    let mut i = 0u32;
    let mut s = 0u32;
    while i < 3 { s += 1; i += 1; }
    s
}

spec! {
    requires: true,
    unwind: 3,
    ensures: ret == 3,
}
pub fn for_exact() -> u32 {
    let mut s = 0u32;
    for _i in 0..3u32 { s += 1; }
    s
}

fn helper(x: u8) -> u8 { if x == 0 { 0 } else { 1 } }

spec! {
    requires: x == 0,
    unwind: 1,
    ensures: ret == 0,
}
pub fn loop_free_helper_calls(x: u8) -> u8 {
    let a = helper(x);
    let b = helper(0);
    a + b
}
"#;
    for name in ["while_exact", "for_exact", "loop_free_helper_calls"] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(
            o.is_verified(),
            "`{name}` must verify: the bound counts iterations, so `unwind: N` \
                 admits a loop that runs `N` times, and helper calls do not consume it; got: {o}"
        );
    }
}

/// F4: a bound one short of the iterations must still fail.
///
/// The fix must not simply relax the bound: `unwind: 2` on a three-iteration
/// loop is a claim the loop violates, and it has to be refuted. Without this
/// the latch fix could pass by accepting every bound.
#[test]
fn an_unwind_bound_below_the_iterations_still_fails() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: true,
    unwind: 2,
    ensures: ret == 3,
}
pub fn for_too_few() -> u32 {
    let mut s = 0u32;
    for _i in 0..3u32 { s += 1; }
    s
}
"#;
    let Some(o) = verify_src("for_too_few", src) else { return };
    match o {
        FnOutcome::Failed { kind, .. } => assert!(
            kind.contains("unwind"),
            "a too-small bound must fail on the unwind obligation, got `{kind}`"
        ),
        other => panic!("`unwind: 2` on a 3-iteration loop must be refuted, got: {other}"),
    }
}

/// F6/F7: edition resolution reads a quoted key and an explicit workspace path.
///
/// Two spellings Cargo accepts and the reader did not: a quoted key
/// (`"edition" = "2021"`) read as *no* edition, so the 2015 default applied;
/// and `package.workspace = "../ws"` pointing at a root that is not an
/// ancestor, which the ancestor search could not find. Both are resolved from
/// the manifest text, so they are unit-tested here rather than end to end.
#[test]
fn a_quoted_edition_key_and_an_explicit_workspace_path_are_resolved() {
    let dir = std::env::temp_dir().join(format!("verif-edition-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("member")).unwrap();
    std::fs::create_dir_all(dir.join("ws")).unwrap();
    std::fs::write(
        dir.join("ws/Cargo.toml"),
        "[workspace]\n[workspace.package]\nedition = \"2021\"\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("member/Cargo.toml"),
        "[package]\nname = \"m\"\n\"edition\" = \"2024\"\n",
    )
    .unwrap();
    std::fs::write(dir.join("member/src.rs"), "").unwrap();
    let member = dir.join("member/src.rs");
    assert_eq!(
        verify::edition_from_manifest(&member),
        Some(verify::Edition::Rust2024),
        "a quoted `\"edition\"` key must be read, not defaulted to 2015"
    );

    std::fs::write(
        dir.join("member/Cargo.toml"),
        "[package]\nname = \"m\"\nworkspace = \"../ws\"\nedition.workspace = true\n",
    )
    .unwrap();
    assert_eq!(
        verify::edition_from_manifest(&member),
        Some(verify::Edition::Rust2021),
        "`package.workspace = \"../ws\"` must resolve to that root's edition"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// C3: the `for`-loop desugaring over a range is modelled, both directions.
///
/// A `for i in a..b` lowers to `Range::new`/`RangeInclusive::new`, an
/// `IntoIterator::into_iter` identity and a `next(&mut range)` loop, and all
/// three are answered from the range's struct fields. The `unwind:` bound
/// decides the loop without an invariant, and an `invariant:` that does not
/// name the loop variable decides it too (`tri_invariant`). An invariant that
/// *names* the loop variable is the one shape still refused: the element `i`
/// is a `debug` binding inside a nested `scope` block that is not live at the
/// loop header (`next` has not returned yet on entry), so `invariant_names`
/// does not resolve it -- recorded in `ROADMAP.md` C3. The false twin is the
/// evidence the range state is *read*: a model that returned a constant would
/// prove it.
///
/// The range's iterator state is written *through `&mut`*, so the loop header
/// must havoc the range local (and its parts). When it did not, the exit guard
/// folded to `false`, the exit edge was pruned as unreachable, and a false
/// postcondition came back `Verified` -- the reason `tri_invariant` now uses an
/// inductive invariant (`s = i.min(5050)`, not `s += i`) and
/// `tri_invariant_cannot_prove_this` is asserted to be refuted.
#[test]
fn the_for_loop_range_desugaring_is_modelled() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: n <= 3,
    unwind: 4,
    ensures: ret <= 6,
}
pub fn for_inclusive_sum(n: u32) -> u32 {
    let mut s = 0;
    for i in 0..=n { s += i; }
    s
}

spec! {
    requires: n <= 3,
    unwind: 4,
    ensures: ret <= 5,
}
pub fn for_inclusive_sum_cannot_prove_this(n: u32) -> u32 {
    let mut s = 0;
    for i in 0..=n { s += i; }
    s
}

spec! {
    requires: true,
    unwind: 3,
    ensures: ret == 3,
}
pub fn for_exclusive_counts() -> u32 {
    let mut s = 0;
    for _i in 0..3u32 { s += 1; }
    s
}

spec! {
    requires: n <= 100,
    invariant: s <= 5050,
    ensures: ret <= 5050,
}
pub fn tri_invariant(n: u32) -> u32 {
    let mut s = 0;
    for i in 0..=n { s = i.min(5050); }
    s
}

spec! {
    requires: n <= 100,
    invariant: s <= 5050,
    ensures: ret <= 3,
}
pub fn tri_invariant_cannot_prove_this(n: u32) -> u32 {
    let mut s = 0;
    for i in 0..=n { s = i.min(5050); }
    s
}
"#;
    for name in ["for_inclusive_sum", "for_exclusive_counts", "tri_invariant"] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(
            o.is_verified(),
            "`{name}` must verify: the range desugaring is modelled and the loop is \
                 decided by `unwind:` or by an invariant, got: {o}"
        );
    }
    let Some(f) = verify_src("for_inclusive_sum_cannot_prove_this", src) else { return };
    match f {
        FnOutcome::Failed { kind, .. } => assert!(
            kind.contains("postcondition"),
            "the false twin must fail on its postcondition, got `{kind}`"
        ),
        other => panic!(
            "the false twin claims `ret <= 5` for a sum that reaches 6 and must be \
                 refuted; a model that ignored the range state would prove it, got: {other}"
        ),
    }
    // The invariant tripwire: a `for` loop whose postcondition is false. The
    // loop's *iterator state* is written through `&mut`, so the havoc at the
    // header must reach it. When it did not, the exit guard folded to `false`,
    // the exit edge was pruned as unreachable, and this function came back
    // `Verified` -- a false proof. It must now be refuted.
    //
    // The assertion is `Failed` on the *postcondition*, not merely
    // `!is_verified()`. A refusal (`Incomplete`/`Skipped`) also satisfies
    // "not verified", so a model that gave up on the range state would pass a
    // weaker check while checking nothing -- the tripwire would be vacuous. A
    // refuted postcondition is the evidence the loop was modelled and its exit
    // state refuted the false claim.
    let Some(g) = verify_src("tri_invariant_cannot_prove_this", src) else { return };
    match g {
        FnOutcome::Failed { kind, .. } => assert!(
            kind.contains("postcondition"),
            "the invariant tripwire must fail on its postcondition, got `{kind}`"
        ),
        other => panic!(
            "a `for` loop whose postcondition is false must be refuted, not merely \
                 undecided; a model that does not havoc the iterator state proves it, and \
                 one that refuses it checks nothing, got: {other}"
        ),
    }
}

/// A loop whose body calls a *recursive* function must terminate the write-set
/// discovery, and a reference-carrying recursive callee must still have its
/// write propagated.
///
/// The write-set walk follows each resolved callee to find what it writes
/// through a reference. Before it was cycle-aware, each invocation allocated
/// its own block-visit set, which stops a CFG cycle within one function and
/// cannot stop a call cycle *between* invocations: a loop calling a
/// self-recursive function followed the self-call forever and overflowed the
/// stack, aborting the whole run. The walk now carries the set of functions on
/// the call stack, which is what terminates it. On a cycle it also includes the
/// call's reference arguments -- a conservative superset, since a callee can
/// only reach caller storage through a reference; the reference twin below pins
/// that the write still reaches the loop's havoc set, whichever mechanism
/// carries it.
#[test]
fn a_loop_that_calls_a_recursive_function_terminates_and_is_sound() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: true,
    decreases: n,
    ensures: ret == n,
}
pub fn count_down(n: u8) -> u8 {
    if n == 0 { 0 } else { count_down(n - 1) + 1 }
}

spec! {
    requires: true,
    decreases: n,
    ensures: ret == 0,
}
pub fn walk(n: u8, c: &mut u8) -> u8 {
    if n == 0 { 0 } else { *c = c.wrapping_add(1); walk(n - 1, c) }
}

spec! {
    requires: n <= 3,
    invariant: i <= 3,
    ensures: ret <= 3,
}
pub fn loop_calls_recursive(n: u8) -> u8 {
    let mut i = 0u8; let mut s = 0u8;
    while i < 3 { s = count_down(n); i += 1; }
    s
}

spec! {
    requires: n <= 3,
    invariant: i <= 3,
    ensures: ret == 0,
}
pub fn loop_calls_recursive_cannot_prove_this(n: u8) -> u8 {
    let mut i = 0u8; let mut s = 0u8;
    while i < 3 { s = count_down(n); i += 1; }
    s
}

spec! {
    requires: x == 0,
    invariant: i <= 3,
    ensures: ret <= 255,
}
/// A loop calling a *reference-carrying* recursive callee: the call cycle is
/// refused rather than followed, and the call's reference argument is added
/// directly. `x` is written through `walk`, so the exit state cannot keep `0`.
pub fn loop_calls_ref_recursive(x: &mut u8) -> u8 {
    let mut i = 0u8;
    while i < 3 { walk(1, x); i += 1; }
    *x
}

spec! {
    requires: x == 0,
    invariant: i <= 3,
    ensures: ret == 0,
}
/// The false twin: `walk` writes `x`, so `ret == 0` is false. A model that
/// dropped the reference from the cycle's havoc would prove it.
pub fn loop_calls_ref_recursive_cannot_prove_this(x: &mut u8) -> u8 {
    let mut i = 0u8;
    while i < 3 { walk(1, x); i += 1; }
    *x
}

spec! {
    requires: n <= 8,
    invariant: i <= 3,
    ensures: ret <= 1,
}
/// A *mutual* recursion cycle reached from an invariant loop: `even_w` calls
/// `odd_w` calls `even_w`. The write-set walk must terminate on the cycle
/// (`visiting` holds the functions on the stack), and neither callee writes a
/// reference, so the loop's only write is its own counter. Before the cycle
/// guard this was an unbounded recursion between *invocations* and overflowed the
/// stack, aborting the whole run.
pub fn loop_calls_mutual_recursive(n: u8) -> u8 {
    let mut i = 0u8;
    let mut s = 0u8;
    while i < 3 { s = even_w(n); i += 1; }
    s
}

spec! {
    requires: true,
    decreases: n,
    ensures: ret <= 1,
}
pub fn even_w(n: u8) -> u8 {
    if n == 0 { 1 } else { odd_w(n - 1) }
}

spec! {
    requires: true,
    decreases: n,
    ensures: ret <= 1,
}
pub fn odd_w(n: u8) -> u8 {
    if n == 0 { 0 } else { even_w(n - 1) }
}
"#;
    // The crash vehicle: a scalar-only call into a self-recursive callee. The
    // walk must *return* (a stack overflow aborts the binary, so reaching the
    // assertion at all is half the evidence), and the loop must be decided --
    // the false twin refuted on its postcondition, not skipped.
    for name in [
        "loop_calls_recursive",
        "loop_calls_recursive_cannot_prove_this",
        "loop_calls_ref_recursive",
        "loop_calls_ref_recursive_cannot_prove_this",
    ] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(
            !matches!(o, FnOutcome::Skipped { .. } | FnOutcome::Incomplete { .. }),
            "`{name}` must be decided, not refused: a cycle-aware write-set walk \
                 terminates; a refusal here means the walk gave up, got: {o}"
        );
    }
    // A loop reaching a *mutually* recursive callee. Mutual recursion has no
    // single decreasing measure here, so it is not *proved* -- but the
    // write-set walk must still terminate on the cycle (reaching this
    // assertion at all is the evidence: an unbounded walk aborts the binary),
    // and the loop must never come back `Verified`, which would be a proof of
    // an unmodelled call.
    let Some(m) = verify_src("loop_calls_mutual_recursive", src) else { return };
    assert!(
        !m.is_verified(),
        "a loop reaching a mutually recursive callee must not be *proved* (mutual \
             recursion is not modelled), got: {m}"
    );
    let Some(f) = verify_src("loop_calls_recursive_cannot_prove_this", src) else {
        return;
    };
    match f {
        FnOutcome::Failed { kind, .. } => assert!(
            kind.contains("postcondition"),
            "the false twin must fail on its postcondition, got `{kind}`"
        ),
        other => panic!(
            "the false twin claims `ret == 0` for a loop returning `n` and must be \
                 refuted, got: {other}"
        ),
    }
    // The reference-carrying twin is the assertion the earlier version of this
    // test lacked: a loop calling a *reference-carrying* recursive callee must
    // still have that reference havoced at the header, so the exit state cannot
    // keep the entry `0`. It pins the *effect* (the reference write reaches the
    // exit), not which mechanism carries it: measured, the callee's own direct
    // scan folded back positionally is what carries it for this shape, and the
    // cycle branch's reference inclusion is a conservative superset over it.
    let Some(g) = verify_src("loop_calls_ref_recursive_cannot_prove_this", src) else {
        return;
    };
    match g {
        FnOutcome::Failed { kind, .. } => assert!(
            kind.contains("postcondition"),
            "the reference twin must fail on its postcondition, got `{kind}`"
        ),
        other => panic!(
            "`walk` writes `x` through its reference argument, so `ret == 0` must be \
                 refuted; a `verified` here means the reference write did not reach the \
                 loop's havoc set, got: {other}"
        ),
    }
}

/// C3 exit criterion, second half: a loop with no contract is reported as a
/// *missing loop contract*, not as an unmodelled construct.
///
/// `tri` in `everyday.rs` declares no `invariant:` or `unwind:`, so its loop is
/// unwound to the default and the path stops. That is an honest incompleteness,
/// but the message has to point at the remedy -- the loop is understood, and the
/// tool is declining to guess an exit -- rather than reading as "the frontend
/// could not model this".
#[test]
fn a_loop_without_a_contract_names_the_missing_contract() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: true,
    ensures: true,
}
pub fn tri(n: u32) -> u32 {
    let mut s = 0;
    for i in 0..=n { s += i; }
    s
}
"#;
    let Some(o) = verify_src("tri", src) else { return };
    match o {
        FnOutcome::Incomplete { reasons, .. } => {
            let joined = reasons.join(" | ");
            assert!(
                joined.contains("missing loop contract")
                    && joined.contains("invariant:")
                    && joined.contains("unwind:"),
                "the reason must name the missing loop contract and the two ways to \
                     supply it, got: {joined}"
            );
        }
        other => panic!(
            "`tri` declares no loop contract and must be an honest incompleteness, \
                 got: {other}"
        ),
    }
}
// Regression tests for the signed-inclusive-range review (R1–R6).
//
// These live outside `review_round` because they pin a *different* surface:
// the `RangeInclusive::next` model's boundary arithmetic (R1), its state on an
// exhausted range (R4), the unwind counter's key (R2/R3), and the struct layout
// the drop-glue check reads (R5/R6). Every case was cross-checked against a real
// `rustc` execution oracle, so the expected counts are Rust's, not the model's.

/// R1/R4: a signed inclusive range's `next` must stop at the boundary and must
/// not advance an exhausted range.
///
/// The successor's overflow flag was tested only for the *unsigned* rule
/// (`succ == 0`), which never fires on a signed range: `127i8..=127i8` kept
/// yielding past `127` into `-128`, `-127`, ... until the `unwind:` bound, so a
/// true contract became a bound failure. The flag must test the *signed* `MIN`.
/// And `next` on an empty range must leave the range unchanged (Rust does not
/// advance `start` on `None`), or a later call resurrects an element.
///
/// The counts are Rust's own, read from a compiled oracle, so the assertion is
/// the language's semantics rather than the model's.
#[test]
fn a_signed_inclusive_range_stops_at_its_boundary() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: true,
    unwind: 8,
    ensures: ret == 1,
}
pub fn single_signed_incl() -> u32 {
    let mut c = 0u32;
    for _ in 127i8..=127i8 { c += 1; }
    c
}

spec! {
    requires: true,
    unwind: 8,
    ensures: ret == 2,
}
pub fn two_signed_incl() -> u32 {
    let mut c = 0u32;
    for _ in 126i8..=127i8 { c += 1; }
    c
}

spec! {
    requires: true,
    unwind: 8,
    ensures: ret == 3,
}
pub fn three_signed_incl() -> u32 {
    let mut c = 0u32;
    for _ in (-128i8)..=(-126i8) { c += 1; }
    c
}

spec! {
    requires: true,
    unwind: 4,
    ensures: ret == 1,
}
pub fn single_unsigned_incl() -> u32 {
    let mut c = 0u32;
    for _ in 255u8..=255u8 { c += 1; }
    c
}
"#;
    for (name, want) in [
        ("single_signed_incl", 1u32),
        ("two_signed_incl", 2),
        ("three_signed_incl", 3),
        ("single_unsigned_incl", 1),
    ] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(
            o.is_verified(),
            "`{name}` must verify with {want} iteration(s); a signed range whose \
                 overflow flag tests zero keeps yielding past its bound, got: {o}"
        );
    }
}

/// R4: `next` on an empty inclusive range is idempotent.
///
/// `255u8..=254u8` is empty, so both `next` calls are `None`. A model that
/// advanced `start` on the first `None` would resurrect an element on the
/// second call (`Some(0)`), turning a true contract into a refutation.
#[test]
fn an_empty_inclusive_range_stays_empty() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: true,
    ensures: ret == 0,
}
pub fn empty_incl_twice() -> u8 {
    let mut r = 255u8..=254u8;
    let _a = r.next();
    let b = r.next();
    match b { Some(_) => 1, None => 0 }
}

spec! {
    requires: true,
    ensures: ret == 0,
}
pub fn empty_excl_twice() -> u8 {
    let mut r = 255u8..255u8;
    let _a = r.next();
    let b = r.next();
    match b { Some(_) => 1, None => 0 }
}
"#;
    for name in ["empty_incl_twice", "empty_excl_twice"] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(
            o.is_verified(),
            "`{name}` must verify: `next` leaves an empty range unchanged, so the \
                 second call is `None` too, got: {o}"
        );
    }
}

/// R2/R3: the unwind bound counts iterations of the *loop*, not of one latch.
///
/// A loop body with two back-edge blocks (an `if` whose arms both reach the
/// header) had each latch counted separately, so the combined trip count could
/// exceed a declared `unwind:` while neither latch's own count did -- a
/// two-iteration loop verified under `unwind: 1`. The counter is now keyed by
/// the loop header, and a `switchInt` block no longer clears it.
#[test]
fn the_unwind_bound_counts_the_whole_loop_not_one_latch() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: n == 2,
    unwind: 1,
    ensures: ret == 2,
}
pub fn two_latches(n: u8) -> u8 {
    let mut i = 0u8;
    while i < n {
        if i == 0 { i += 1; } else { i += 1; }
    }
    i
}

spec! {
    requires: n == 1,
    unwind: 1,
    ensures: ret == 1,
}
pub fn one_latch(n: u8) -> u8 {
    let mut i = 0u8;
    while i < n {
        if i == 0 { i += 1; } else { i += 1; }
    }
    i
}
"#;
    let Some(f) = verify_src("two_latches", src) else { return };
    assert!(
        !f.is_verified(),
        "a two-iteration loop under `unwind: 1` must run off the bound, got: {f}"
    );
    let Some(o) = verify_src("one_latch", src) else { return };
    assert!(
        o.is_verified(),
        "a one-iteration loop under `unwind: 1` must verify (positive control), got: {o}"
    );
}

/// R5: two structs of the same bare name in different modules must not share a
/// layout.
///
/// The struct table was keyed by the bare name, so `m::Outer` and `n::Outer`
/// collided and the drop-glue check read whichever was recorded last. When that
/// one is glue-free, a panicking field destructor vanishes and the function is
/// a false `Verified`. The layout is now keyed by the module-qualified path.
#[test]
fn two_same_named_structs_do_not_share_a_layout() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub mod m {
    pub struct Outer { pub inner: Inner }
    pub struct Inner(pub u8);
    impl Drop for Inner {
        fn drop(&mut self) { if self.0 == 0 { panic!("inner"); } }
    }
    impl Drop for Outer { fn drop(&mut self) {} }
}
pub mod n {
    pub struct Outer { pub only: u8 }
}

spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn same_name() -> u8 {
    let _g = m::Outer { inner: m::Inner(0) };
    1
}
"#;
    let Some(o) = verify_src("same_name", src) else { return };
    assert!(
        !o.is_verified(),
        "`m::Outer` has a field with a panicking destructor; sharing a layout with \
             `n::Outer` would hide it and prove this, got: {o}"
    );
}

/// A **qualified** type name must not be answered by a *bare* layout.
///
/// The dump prints a type by its shortest crate-unique path, so a qualified
/// spelling (`m::Outer`) means rustc could **not** shorten it -- at least two
/// types share that tail. The bare key, when it exists at all, is then some
/// other type's layout, and reading it proves a contract about the wrong
/// fields. This was a false proof: with a crate-root `Outer { lo, hi }` and a
/// one-line `pub mod m { pub struct Outer { hi, lo } }` (whose inline struct
/// the line-oriented scanner never sees), the only layout recorded was the
/// crate-root one, both field projections resolved to *it*, and
/// `requires: o.hi == 5; ensures: ret == 5` on a body returning `o.lo` was
/// **verified**. Rustc's own execution returns `7` for `{ hi: 5, lo: 7 }`.
///
/// Both field directions are asserted, so the fix cannot pass by resolving
/// one projection and refusing the other. The *positive* control is the next
/// test: the same shapes with the module's struct on its own lines do verify,
/// which is what shows this is about the one-line spelling and not about
/// qualified names in general.
#[test]
fn a_qualified_type_is_not_answered_by_a_bare_layout() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub struct Outer { pub lo: u8, pub hi: u8 }
pub mod m { pub struct Outer { pub hi: u8, pub lo: u8 } }

spec! {
    requires: o.hi == 5,
    ensures: ret == 5,
}
pub fn reads_the_other_field(o: &m::Outer) -> u8 { o.lo }

spec! {
    requires: o.lo == 5,
    ensures: ret == 5,
}
pub fn reads_the_other_field_mirror(o: &m::Outer) -> u8 { o.hi }
"#;
    for name in ["reads_the_other_field", "reads_the_other_field_mirror"] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(
            !o.is_verified(),
            "`m::Outer`'s layout is not in the source the scanner read, so a contract \
                 about its fields must be refused -- proving it means the crate-root \
                 `Outer`'s fields were read instead. Got: {o}"
        );
    }
}

/// A multi-line module's struct *is* read, so the refusal above is about the
/// one-line spelling and not about modules in general. Without this control a
/// fix that simply refused every `m::`-qualified name would pass the test
/// above.
#[test]
fn a_module_struct_on_its_own_lines_still_reads_its_fields() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub struct Outer { pub lo: u8, pub hi: u8 }
pub mod m {
    pub struct Outer { pub hi: u8, pub lo: u8 }
}

spec! {
    requires: o.hi == 5,
    ensures: ret == 5,
}
pub fn reads_its_own_field(o: &m::Outer) -> u8 { o.hi }
"#;
    let Some(o) = verify_src("reads_its_own_field", src) else { return };
    assert!(
        o.is_verified(),
        "a module struct whose body is on its own lines has a real layout, so a true \
             contract about it must verify. Got: {o}"
    );
}

/// R6: a unit struct with a `Drop` impl is a zero-field layout, not an unknown
/// container.
///
/// `struct Guard;` was not read as a struct at all, so the drop-glue check saw
/// an unknown type and refused the function. A unit struct has no fields, so its
/// layout is empty and its `Drop` body is the only glue -- which runs, and a
/// panicking one must be a real obligation.
#[test]
fn a_unit_struct_runs_its_destructor() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub struct Guard;
impl Drop for Guard { fn drop(&mut self) {} }

spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn unit_drop() -> u8 {
    let _g = Guard;
    1
}

pub struct Boom;
impl Drop for Boom { fn drop(&mut self) { panic!("boom"); } }

spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn panics_on_drop() -> u8 {
    let _g = Boom;
    1
}
"#;
    let Some(o) = verify_src("unit_drop", src) else { return };
    assert!(o.is_verified(), "a unit struct with a no-op destructor must verify, got: {o}");
    let Some(p) = verify_src("panics_on_drop", src) else { return };
    assert!(!p.is_verified(), "a unit struct whose destructor panics must not verify, got: {p}");
}

#[test]
fn the_second_review_duplicate_and_const_len_findings_are_refused() {
    let Some(rustc) = rustc() else { return };
    // #3: a `const out__len` must NOT hijack a *refused* Vec length. Real `out` length
    // is 1 (one push); the postcondition is refused (Incomplete), never the constant.
    for (n, e) in [("sr_c3_0", 0u64), ("sr_c3_1", 1u64)] {
        let src = format!(
            "const out__len: usize = 0;\n/// requires: v.len() == 0 && w.len() == 1 && out.len() == 0\n/// ensures: out.len() == {e}\npub fn {n}<'a>(mut v: &'a mut Vec<u8>, w: &'a mut Vec<u8>, out: &'a mut Vec<u8>) -> u8 {{ v.push(1); v = w; out.push(1); 0 }}"
        );
        assert!(
            matches!(verify_src(n, &src), Some(FnOutcome::Incomplete { .. })),
            "`{n}`: a refused Vec length must not resolve to `const out__len`"
        );
    }
    // #2: two `#[cfg]`-alternative modules sharing a name. Rust compiles one; the
    // inliner reads both, so the contract is ambiguous -> refused (Skipped), never the
    // inactive module's claim.
    let dir = std::env::temp_dir().join(format!("verif-sr-cfg-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a_unix.rs"), "spec! { ensures: ret == 1, }\npub fn f() -> u8 { 1 }\n")
        .unwrap();
    std::fs::write(
        dir.join("a_other.rs"),
        "spec! { ensures: ret == 2, }\npub fn f() -> u8 { 2 }\n",
    )
    .unwrap();
    let lib = dir.join("lib.rs");
    std::fs::write(&lib, "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\n#[cfg(unix)]\n#[path = \"a_unix.rs\"]\npub mod platform;\n#[cfg(not(unix))]\n#[path = \"a_other.rs\"]\npub mod platform;\n").unwrap();
    let rep = verify::verify_file_with_opts(&rustc, &lib, &[], &probe_opts()).expect("verify");
    let o = rep.outcomes.iter().find(|(n, _)| n == "platform::f").map(|(_, o)| o);
    assert!(
        matches!(o, Some(FnOutcome::Skipped { .. })),
        "a cfg-alternative duplicate contract must be refused (Skipped), got {o:?}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}
#[test]
fn a_reexported_trait_contract_across_inclusions_is_refused_not_verified() {
    // One `shared.rs` included by two modules; it does `pub use super::T;` and
    // `impl self::T for Shared`. `qualify_trait` cannot follow the re-export, so the two
    // inclusions resolve `self::T` to two *unresolved* paths. The inherited contract
    // cannot be known to agree, so the shared impl must be REFUSED (never Verified), not
    // checked against an arbitrary trait's postcondition (here a violating ret==7 against
    // the re-exported T::value == 9). Control: the direct impl satisfies the contract.
    let Some(rustc) = rustc() else { return };
    let dir = std::env::temp_dir().join(format!("verif-reexport-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("lib.rs"),
        concat!(
            "pub trait T {\n    /// ensures: ret == 9\n    fn value(&self) -> u8;\n}\n",
            "pub struct Direct;\nimpl T for Direct { fn value(&self) -> u8 { 9 } }\n",
            "#[cfg(unix)]\n#[path = \"shared.rs\"]\npub mod disabled;\n",
            "#[cfg(not(unix))]\n#[path = \"shared.rs\"]\npub mod active;\n",
        ),
    )
    .unwrap();
    std::fs::write(
        dir.join("shared.rs"),
        concat!(
            "pub use super::T;\n",
            "pub struct Shared;\n",
            "impl self::T for Shared {\n",
            "    /// ensures: ret == 7\n",
            "    fn value(&self) -> u8 { 7 }\n",
            "}\n",
        ),
    )
    .unwrap();
    let rep = verify::verify_file_with_opts(&rustc, &dir.join("lib.rs"), &[], &probe_opts())
        .expect("verify");
    let _ = std::fs::remove_dir_all(&dir);
    let find = |want: &str| {
        rep.outcomes
            .iter()
            .find(|(n, _)| n.contains(want) && n.ends_with("::value"))
            .map(|(_, o)| o)
    };
    // Control: the direct impl satisfies T::value (ret == 9), so it must verify -- this
    // rules out "everything is skipped" masking a broken fixture.
    assert!(
        matches!(find("Direct"), Some(FnOutcome::Verified { .. })),
        "the direct impl must verify (control); outcomes {:?}",
        rep.outcomes
    );
    // The shared impl must be *Skipped* for the inclusion ambiguity (not Verified, and not
    // an unrelated Failed/Incomplete): the two inclusions resolve the re-exported trait to
    // unresolved paths, so no contract can be applied safely.
    assert!(
        matches!(find("Shared"), Some(FnOutcome::Skipped { .. })),
        "the shared impl must be Skipped for the inclusion ambiguity; outcomes {:?}",
        rep.outcomes
    );
}
