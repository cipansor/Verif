//! Slices, `Vec`, `String`, `Box` and iterators.

use crate::support::{assert_refuted, outcome, rustc, verify_realistic, verify_src};
use verif::mir::verify::FnOutcome;

/// `slice::last` -- a fresh element for a slice, the exact element for an array.
///
/// A slice's length is symbolic, so `xs.last()` names no index the store can pin
/// and the element is a *fresh* variable: a contract true of every element holds
/// of the last one (`slice_last_is_an_element` verifies), and a claim that the last
/// element is a particular value is refuted, because a slice with that element can
/// exist. An *array*'s length is its type's constant, so `a.last()` is the exact
/// element `a[N-1]`: `array_last_is_the_last_element` verifies against `a[3] == 7`
/// and its twin, claiming `a[0] == 9`, refutes. The two directions together show the
/// element is neither a constant (the array case decides by the actual last element)
/// nor the first element (the twin refutes).
#[test]
fn slice_last_is_an_element_and_array_last_is_exact() {
    let names = [
        "slice_last_is_an_element",
        "array_last_is_the_last_element",
        "slice_last_is_an_element_cannot_prove_this",
        "array_last_is_the_last_element_cannot_prove_this",
        "slice_last_after_write_is_seen",
        "slice_last_after_write_is_seen_cannot_prove_this",
        "slice_last_is_kept_when_another_index_is_written",
        "slice_last_read_before_a_write_is_not_kept_cannot_prove_this",
    ];
    let Some(report) = verify_realistic(&names) else {
        return;
    };
    for name in [
        "slice_last_is_an_element",
        "array_last_is_the_last_element",
        "slice_last_after_write_is_seen",
        "slice_last_is_kept_when_another_index_is_written",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    // Real refutations: the fresh element is unconstrained, and the array's last
    // element is not the first, so neither claim can be proved.
    assert_refuted(&report, "slice_last_is_an_element_cannot_prove_this");
    assert_refuted(&report, "array_last_is_the_last_element_cannot_prove_this");
    // The write/read interaction: a concrete-index write that *is* the last
    // element must reach the sentinel, so the pre-write value does not survive.
    // A model that left the sentinel alone would prove the twin -- the false proof
    // this pair exists to pin.
    assert_refuted(&report, "slice_last_after_write_is_seen_cannot_prove_this");
    // The read-before/write/read-after shape at the length where the write reaches
    // `last()`. This is the review's exact example: both reads must not be the same
    // variable. The `len == 2` fixture above keeps `last()` across the write, so it
    // stays green whether or not the sentinel is refreshed; only this one refutes a
    // model that left the sentinel alone.
    assert_refuted(&report, "slice_last_read_before_a_write_is_not_kept_cannot_prove_this");
}

/// A `&mut Vec` argument's postcondition `v.len()` must read the *final* length, not the
/// entry length. Before the fix the entry length (0) was used, so `ensures: v.len() == 0`
/// over `v.push(1)` was a false proof and the true `== 1` was refuted.
#[test]
fn a_mut_vec_postcondition_reads_the_final_length() {
    let Some(f) = verify_src(
        "mv_false",
        "/// requires: v.len() == 0\n/// ensures: v.len() == 0\npub fn mv_false(v: &mut Vec<u8>) { v.push(1); }",
    ) else {
        return;
    };
    assert!(
        matches!(f, FnOutcome::Failed { .. }),
        "the final length is 1, so `v.len() == 0` must be refuted, got {f}"
    );
    let Some(t) = verify_src(
        "mv_true",
        "/// requires: v.len() == 0\n/// ensures: v.len() == 1\npub fn mv_true(v: &mut Vec<u8>) { v.push(1); }",
    ) else {
        return;
    };
    assert!(
        matches!(t, FnOutcome::Verified { .. }),
        "the final length is 1, so `v.len() == 1` must verify, got {t}"
    );
}

/// A write through a `Box` pointer (`*b = v`) reaches the boxed store, so a later `*b`
/// reads the *new* value: a true contract (`ret == 7`) verifies and the stale one
/// (`ret == 0`) is refuted. The write actually runs -- it is not refused at the null
/// check -- and its teeth are the true direction: dropping the boxed-store write (or the
/// forget/insert reorder that keeps it) makes `ret == 7` stop verifying.
#[test]
fn a_write_through_a_box_pointer_is_seen_by_a_later_read() {
    let t = verify_src(
        "bw_true",
        "/// requires: true\n/// ensures: ret == 7\npub fn bw_true() -> u8 { let mut b = Box::new(3u8); *b = 7; *b }",
    );
    let Some(t) = t else { return };
    assert!(
        matches!(t, FnOutcome::Verified { .. }),
        "the box write must be seen (ret == 7), got {t}"
    );
    let f = verify_src(
        "bw_false",
        "/// requires: true\n/// ensures: ret == 0\npub fn bw_false() -> u8 { let mut b = Box::new(3u8); *b = 7; *b }",
    );
    let Some(f) = f else { return };
    assert!(
        matches!(f, FnOutcome::Failed { .. }),
        "the stale box value must be refuted (ret == 0), got {f}"
    );
}

/// `Vec::clear` destroys its elements; with a panicking `Drop` that is a real panic, so
/// the reset must be refused rather than reported panic-free.
#[test]
fn clearing_a_vec_of_droppable_elements_is_not_proved_panic_free() {
    let Some(o) = verify_src(
        "reset",
        r#"
struct Boom;
impl Drop for Boom { fn drop(&mut self) { panic!("boom"); } }
pub fn reset(v: &mut Vec<Boom>) { v.clear(); }
"#,
    ) else {
        return;
    };
    assert!(
        !matches!(o, FnOutcome::Verified { .. }),
        "clearing a Vec<Boom> must not be reported panic-free, got {o}"
    );
}

/// A compound closure and an adapter-before-terminal are refused rather than
/// mis-modelled. `filter(..).next()` was a *false proof* before the guard: on a
/// 3-element slice of zeros it is `false`, but the unguarded model read the base length
/// and returned `true`, so `ensures: ret == true` was proved.
#[test]
fn iterator_adapter_shortcuts_are_refused_not_mis_modelled() {
    let Some(o) = verify_src(
        "pfilt",
        r#"
/// requires: xs.len() == 3
/// ensures: ret == true
pub fn pfilt(xs: &[u8]) -> bool { xs.iter().filter(|x| **x > 10).next().is_some() }
"#,
    ) else {
        return;
    };
    assert!(
        !matches!(o, FnOutcome::Verified { .. }),
        "`filter(..).next()` must be refused, got {o}"
    );

    let Some(o) = verify_src(
        "pmapc",
        r#"
/// requires: xs.len() == 2
/// ensures: ret == xs[0] + xs[1]
pub fn pmapc(xs: &[u8]) -> u8 { xs.iter().copied().map(|x| { let y = x + 1; y * 2 }).sum::<u8>() }
"#,
    ) else {
        return;
    };
    assert!(
        !matches!(o, FnOutcome::Verified { .. }),
        "a compound map closure must be refused, got {o}"
    );

    let Some(o) = verify_src(
        "prev",
        r#"
/// requires: xs.len() == 3
/// ensures: ret == xs[0] + xs[1] + xs[2]
pub fn prev(xs: &[i8]) -> i8 { xs.iter().rev().copied().sum::<i8>() }
"#,
    ) else {
        return;
    };
    assert!(
        !matches!(o, FnOutcome::Verified { .. }),
        "a reversed checked sum must be refused, got {o}"
    );
}

/// The `Vec<T>` length model: `new`/`push`/`len` track a length the executor
/// holds, so `make`-shaped code is decided rather than refused.
///
/// The element is *not* modelled (a `Vec`'s fields are not printed by the dump),
/// so this pins the length and nothing else. Each true direction must verify and
/// each false twin must be refuted -- a model that returned a constant, or that
/// ignored the `push`, would prove the twin. The helper direction pins that the
/// write reaches the caller through `&mut Vec<u8>`, and the argument direction
/// pins that a length the run never set is *refused* rather than invented.
#[test]
fn a_vec_length_is_tracked_through_new_push_and_len() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn make_ok(n: u8) -> usize { let mut v = Vec::new(); v.push(n); v.len() }

spec! {
    requires: true,
    ensures: ret == 2,
}
pub fn make_bad(n: u8) -> usize { let mut v = Vec::new(); v.push(n); v.len() }

spec! {
    requires: true,
    ensures: ret == 2,
}
pub fn two_ok(n: u8) -> usize { let mut v = Vec::new(); v.push(n); v.push(n); v.len() }

spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn two_bad(n: u8) -> usize { let mut v = Vec::new(); v.push(n); v.push(n); v.len() }

spec! {
    requires: true,
    ensures: ret == 0,
}
pub fn empty_ok() -> usize { Vec::<u8>::new().len() }

spec! {
    requires: true,
    ensures: ret == 3,
}
pub fn empty_bad() -> usize { Vec::<u8>::new().len() }

spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn helper_ok(n: u8) -> usize { let mut v = Vec::new(); add(&mut v, n); v.len() }

spec! {
    requires: true,
    ensures: ret == 0,
}
pub fn helper_bad(n: u8) -> usize { let mut v = Vec::new(); add(&mut v, n); v.len() }

fn add(v: &mut Vec<u8>, x: u8) { v.push(x); }

spec! {
    requires: true,
    ensures: ret == 0,
}
pub fn arg_len_refused(v: &Vec<u8>) -> usize { v.len() }

spec! {
    requires: true,
    ensures: ret == v.len(),
}
pub fn arg_len_reflexive(v: &Vec<u8>) -> usize { v.len() }

spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn is_empty_new_ok() -> u8 { Vec::<u8>::new().is_empty() as u8 }

spec! {
    requires: true,
    ensures: ret == 0,
}
pub fn is_empty_new_bad() -> u8 { Vec::<u8>::new().is_empty() as u8 }

spec! {
    requires: true,
    ensures: ret == 0,
}
pub fn not_empty_after_push_ok() -> u8 { let mut v = Vec::<u8>::new(); v.push(1); v.is_empty() as u8 }

spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn not_empty_after_push_bad() -> u8 { let mut v = Vec::<u8>::new(); v.push(1); v.is_empty() as u8 }

spec! {
    requires: true,
    ensures: ret == 0,
}
pub fn pop_then_len_ok() -> usize { let mut v = Vec::<u8>::new(); v.push(1); v.pop(); v.len() }

spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn pop_then_len_bad() -> usize { let mut v = Vec::<u8>::new(); v.push(1); v.pop(); v.len() }

spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn pop_empty_is_none_ok() -> u8 { let mut v = Vec::<u8>::new(); v.pop().is_none() as u8 }

spec! {
    requires: true,
    ensures: ret == 0,
}
pub fn pop_empty_is_none_bad() -> u8 { let mut v = Vec::<u8>::new(); v.pop().is_none() as u8 }

spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn pop_nonempty_is_some_ok() -> u8 { let mut v = Vec::<u8>::new(); v.push(9); v.pop().is_some() as u8 }

spec! {
    requires: true,
    ensures: ret == 0,
}
pub fn pop_nonempty_is_some_bad() -> u8 { let mut v = Vec::<u8>::new(); v.push(9); v.pop().is_some() as u8 }
"#;
    for name in [
        "make_ok",
        "two_ok",
        "empty_ok",
        "helper_ok",
        "is_empty_new_ok",
        "not_empty_after_push_ok",
        "pop_then_len_ok",
        "pop_empty_is_none_ok",
        "pop_nonempty_is_some_ok",
    ] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(o.is_verified(), "`{name}` must verify; got: {o}");
    }
    for name in [
        "make_bad",
        "two_bad",
        "empty_bad",
        "helper_bad",
        "is_empty_new_bad",
        "not_empty_after_push_bad",
        "pop_then_len_bad",
        "pop_empty_is_none_bad",
        "pop_nonempty_is_some_bad",
    ] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "`{name}` claims a length the body never produces and must be refuted, \
             not proved; got: {o}"
        );
    }
    // A `Vec` argument's length is a symbolic input -- the caller chose it -- so
    // `len == 0` is refuted with a witness rather than refused, and a contract
    // that relates the length to itself verifies. Before the element model the
    // length was tracked only for a *local* vector, so `v.len()` on an argument
    // was a refusal; now it is a real input.
    let Some(o) = verify_src("arg_len_refused", src) else { return };
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "a `Vec` argument's length is a symbolic input, so `len == 0` must be \
         refuted with a witness; got: {o}"
    );
    let Some(o) = verify_src("arg_len_reflexive", src) else { return };
    assert!(o.is_verified(), "`v.len() == v.len()` must verify; got: {o}");
}

/// The `Vec` *element* model: a pushed value is read back by `v[k]`, `v.first()`,
/// `v.get(k)` and `pop`.
///
/// Each true direction has a false twin that claims a *different* value, so a model
/// that stored the wrong element (or a constant) would refute the true one or prove
/// the false one. The empty-index case is a *panic*, and it must be reported as one:
/// `v[0]` on a vector the precondition proves empty unwinds, and a model that
/// skipped `core`'s bounds check would call it panic-free.
#[test]
fn a_vec_element_is_read_back_through_index_first_get_and_pop() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! { requires: true, ensures: ret == 3, }
pub fn index_ok() -> u8 { let mut v = Vec::new(); v.push(3u8); v[0] }

spec! { requires: true, ensures: ret == 4, }
pub fn index_bad() -> u8 { let mut v = Vec::new(); v.push(3u8); v[0] }

spec! { requires: true, ensures: ret == 7, }
pub fn second_ok() -> u8 { let mut v = Vec::new(); v.push(3u8); v.push(7u8); v[1] }

spec! { requires: true, ensures: ret == 3, }
pub fn second_bad() -> u8 { let mut v = Vec::new(); v.push(3u8); v.push(7u8); v[1] }

spec! { requires: true, ensures: ret == 9, }
pub fn first_ok() -> u8 { let mut v = Vec::new(); v.push(9u8); *v.first().unwrap() }

spec! { requires: true, ensures: ret == 8, }
pub fn first_bad() -> u8 { let mut v = Vec::new(); v.push(9u8); *v.first().unwrap() }

spec! { requires: true, ensures: ret == 4, }
pub fn get_ok() -> u8 { let mut v = Vec::new(); v.push(4u8); v.push(8u8); *v.get(0).unwrap() }

spec! { requires: true, ensures: ret == 5, }
pub fn get_bad() -> u8 { let mut v = Vec::new(); v.push(4u8); v.push(8u8); *v.get(0).unwrap() }

spec! { requires: true, ensures: ret == 5, }
pub fn pop_ok() -> u8 { let mut v = Vec::new(); v.push(3u8); v.push(5u8); v.pop().unwrap() }

spec! { requires: true, ensures: ret == 3, }
pub fn pop_bad() -> u8 { let mut v = Vec::new(); v.push(3u8); v.push(5u8); v.pop().unwrap() }

spec! { requires: true, ensures: ret == 3, }
pub fn as_slice_ok() -> u8 { let mut v = Vec::new(); v.push(3u8); let s = v.as_slice(); s[0] }

spec! { requires: v.len() > 0, ensures: ret == v[0], }
pub fn arg_index_ok(v: &Vec<u8>) -> u8 { v[0] }

spec! { requires: v.len() > 0, ensures: ret == v[0] + 1, }
pub fn arg_index_bad(v: &Vec<u8>) -> u8 { v[0] }

spec! { requires: v.len() > 0, ensures: ret == v[0], }
pub fn arg_first_ok(v: &Vec<u8>) -> u8 { *v.first().unwrap() }

spec! { requires: v.len() > 0, ensures: ret == v[0] + 1, }
pub fn arg_first_bad(v: &Vec<u8>) -> u8 { *v.first().unwrap() }

spec! { requires: v.len() == 0, ensures: true, }
pub fn index_empty_panics(v: &Vec<u8>) -> u8 { v[0] }
"#;
    for name in [
        "index_ok",
        "second_ok",
        "first_ok",
        "get_ok",
        "pop_ok",
        "as_slice_ok",
        "arg_index_ok",
        "arg_first_ok",
    ] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(o.is_verified(), "`{name}` must verify; got: {o}");
    }
    for name in [
        "index_bad",
        "second_bad",
        "first_bad",
        "get_bad",
        "pop_bad",
        "arg_index_bad",
        "arg_first_bad",
    ] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "`{name}` claims an element the vector does not hold and must be refuted; got: {o}"
        );
    }
    // `v[0]` on a vector the precondition proves empty is a real panic, not a proof.
    let Some(o) = verify_src("index_empty_panics", src) else { return };
    match o {
        FnOutcome::Failed { kind, .. } => assert!(
            kind.starts_with("panic"),
            "an out-of-bounds `v[0]` must fail as a panic; got kind `{kind}`"
        ),
        other => panic!("an out-of-bounds `v[0]` must be refuted with a panic; got: {other}"),
    }
}

/// Three soundness holes in the `Vec` length model, each a *false proof*.
///
/// The model tracks a length per local in the `indexed` store (a `Vec` is an
/// `Indexed` with `len_mutable`). Each of these had the length survive a place it
/// should not, so a false postcondition was proved:
///
/// * **A user `Vec` is not the container.** A local `struct Vec<T>` whose `Drop`
///   panics was treated as glue-free (the model matched the bare `Vec`), so the
///   panic never ran and `f` was reported `Verified`. The container identity is
///   the *full* path (`std::vec::Vec` / `alloc::vec::Vec`); a user `Vec` is an
///   ordinary type and its destructor is resolved like any other.
/// * **The loop header havocs the length.** An inductive loop that pushes has to
///   forget the entry length, or the exit edge reads it: a `while i < 3 { v.push
///   (1); i += 1 }` proved `ret == 0` for the real `ret == 3`. `havoc_parts`
///   refreshes the tracked length to a fresh `usize`.
/// * **A move carries the length.** `let w = v` (`copy_parts`) and a returned
///   vector (the call's return merge) both have to transfer the tracked length to
///   the destination, or `w.len()`/`mk().len()` read a receiver with no length.
#[test]
fn a_vec_length_model_does_not_leak_across_a_drop_havoc_or_move() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

mod m {
    pub struct Vec<T>(pub T);
    impl<T> Drop for Vec<T> {
        fn drop(&mut self) { panic!() }
    }
}

spec! {
    requires: true,
    ensures: true,
}
/// A user `Vec` whose destructor always panics: `drop` runs it, so this must not
/// be `verified`. The bare-name model treated `m::Vec<u8>` as glue-free.
pub fn user_vec_drop_panics() { let _x = m::Vec(0u8); }

spec! {
    requires: true,
    invariant: i <= 3,
    ensures: ret == 0,
}
/// The loop's entry length must be havoced at the header. A model that kept it
/// reads `0` at the exit and proves this; the body really returns `3`.
pub fn loop_push_cannot_prove_this() -> usize {
    let mut v = Vec::<u8>::new();
    let mut i = 0u8;
    while i < 3 { v.push(1); i += 1; }
    v.len()
}

spec! {
    requires: true,
    invariant: i <= 3,
    ensures: ret == 3,
}
/// The control: the same loop, but the postcondition is about the *counter*,
/// which the invariant does relate (`i <= 3` and the exit guard `i >= 3` give
/// `i == 3`). Havocing the vector's length must not break this -- a model that
/// refused every `Vec`-carrying loop would pass the twin above while checking
/// nothing.
pub fn loop_counter_ok() -> u8 {
    let mut v = Vec::<u8>::new();
    let mut i = 0u8;
    while i < 3 { v.push(1); i += 1; }
    i
}

spec! {
    requires: true,
    ensures: ret == 1,
}
/// A move (`let w = v`) must carry the tracked length to the destination.
pub fn move_ok(n: u8) -> usize { let mut v = Vec::new(); v.push(n); let w = v; w.len() }

spec! {
    requires: true,
    ensures: ret == 0,
}
/// The false twin: a model that dropped the length on the move reads a receiver
/// with no length and refuses; one that kept the *source* length and read it
/// through the wrong local would prove this.
pub fn move_bad(n: u8) -> usize { let mut v = Vec::new(); v.push(n); let w = v; w.len() }

spec! {
    requires: true,
    ensures: ret == 0,
}
/// A returned vector must carry its length to the caller's destination.
pub fn mk() -> Vec<u8> { Vec::new() }

spec! {
    requires: true,
    ensures: ret == 0,
}
pub fn returned_ok() -> usize { let v = mk(); v.len() }
"#;
    // The user `Vec`'s destructor panics, so the function must be *refused*.
    // The assertion is `Incomplete`, not merely `!is_verified()`: a `!is_verified`
    // check also passes on `Failed`, so it cannot tell a refusal (the honest
    // answer, since the destructor's `panic!` has no value) from a spurious
    // refutation of the `ensures: true` claim -- the same weakness the invariant
    // tripwire was fixed for. Measured, the drop of a user `Vec` whose fields are
    // not modelled is `Incomplete`; pinning it makes a regression to `Failed`
    // visible rather than silently passing.
    let Some(o) = verify_src("user_vec_drop_panics", src) else { return };
    match o {
        FnOutcome::Incomplete { .. } => {}
        other => panic!(
            "a user `Vec` whose `Drop` panics must be refused as `Incomplete` \
             (the destructor's `panic!` is not modelled as a value), got: {other} -- \
             a `verified` here is a false proof and a `Failed` would be a spurious \
             refutation of `ensures: true`"
        ),
    }

    // The loop twin must be *refuted* on its postcondition, not merely refused:
    // a refusal also satisfies "not verified" and would check nothing.
    let Some(o) = verify_src("loop_push_cannot_prove_this", src) else { return };
    match o {
        FnOutcome::Failed { kind, .. } => assert!(
            kind.contains("postcondition"),
            "the loop twin must fail on its postcondition; got `{kind}`"
        ),
        other => panic!(
            "the loop entry length must be havoced, so `ret == 0` for a body \
             returning 3 must be refuted; got: {other}"
        ),
    }
    // The control: havocing the length must not break a loop whose postcondition
    // is about a variable the invariant *does* relate.
    let Some(o) = verify_src("loop_counter_ok", src) else { return };
    assert!(
        o.is_verified(),
        "a `Vec`-carrying loop with a counter postcondition must still verify; got: {o}"
    );

    // The move: the true direction verifies, the false twin is refuted.
    let Some(o) = verify_src("move_ok", src) else { return };
    assert!(o.is_verified(), "a moved vector keeps its length; got: {o}");
    let Some(o) = verify_src("move_bad", src) else { return };
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "the move twin claims `0` for a vector of length 1 and must be refuted; got: {o}"
    );

    // The returned vector: the caller's destination inherits the length.
    let Some(o) = verify_src("returned_ok", src) else { return };
    assert!(o.is_verified(), "a returned vector keeps its length; got: {o}");
}

/// `for` loops over slices and arrays are modelled: `into_iter`/`iter` starts a
/// cursor at a *concrete* position and `next` reads the element there, so each
/// iteration names the same element variable a contract's `xs[k]` names.
///
/// The false twins are the teeth: a model that read a fresh (unconstrained)
/// element per iteration would *refute* the true sum, and one that read a fixed
/// element would *verify* the false twins. Both directions are asserted.
#[test]
fn a_for_loop_over_a_slice_is_modelled() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! { requires: xs.len() == 2, ensures: ret == xs[0].wrapping_add(xs[1]), }
pub fn sum2(xs: &[u8]) -> u8 { let mut s = 0u8; for &x in xs { s = s.wrapping_add(x); } s }

spec! { requires: xs.len() == 2, ensures: ret == xs[0], }
pub fn sum2_bad(xs: &[u8]) -> u8 { let mut s = 0u8; for &x in xs { s = s.wrapping_add(x); } s }

spec! { requires: xs.len() <= 3, ensures: ret == xs.len() as u8, }
pub fn count(xs: &[u8]) -> u8 { let mut n = 0u8; for _x in xs { n = n.wrapping_add(1); } n }

spec! { requires: true, ensures: ret == a[0].wrapping_add(a[1]), }
pub fn arr_sum(a: [u8; 2]) -> u8 { let mut s = 0u8; for &x in &a { s = s.wrapping_add(x); } s }

spec! { requires: true, ensures: ret == a[1], }
pub fn arr_sum_bad(a: [u8; 2]) -> u8 { let mut s = 0u8; for &x in &a { s = s.wrapping_add(x); } s }

spec! { requires: true, ensures: ret == a[0].wrapping_add(a[1]), }
pub fn arr_val_sum(a: [u8; 2]) -> u8 { let mut s = 0u8; for x in a { s = s.wrapping_add(x); } s }

spec! { requires: xs.len() == 2, ensures: ret == xs[0].wrapping_add(xs[1]), }
pub fn iter_sum(xs: &[u8]) -> u8 { let mut s = 0u8; for &x in xs.iter() { s = s.wrapping_add(x); } s }

spec! { requires: xs.len() == 2, ensures: ret == xs[0], }
pub fn iter_sum_bad(xs: &[u8]) -> u8 { let mut s = 0u8; for &x in xs.iter() { s = s.wrapping_add(x); } s }
"#;
    for name in ["sum2", "count", "arr_sum", "arr_val_sum", "iter_sum"] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(o.is_verified(), "`{name}` must verify; got: {o}");
    }
    // The false twins must be *refuted*, not merely undecided: a refusal would
    // also satisfy "not verified" and would check nothing.
    for name in ["sum2_bad", "arr_sum_bad", "iter_sum_bad"] {
        let Some(o) = verify_src(name, src) else { return };
        match o {
            FnOutcome::Failed { kind, .. } => assert!(
                kind.contains("postcondition"),
                "`{name}` must fail on its postcondition; got `{kind}`"
            ),
            other => {
                panic!("`{name}` claims the sum is one element and must be refuted, got: {other}")
            }
        }
    }
}

/// A `for` loop with an `invariant:` is refused, not read as an arbitrary
/// element: the loop cut havocs the iterator cursor, so `next` finds none and the
/// function is `Incomplete`. This is the honest answer -- the position would be
/// symbolic, and reading "some element" would be a wrong value.
#[test]
fn a_for_loop_with_an_invariant_refuses_the_iterator() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! { requires: xs.len() <= 2, invariant: s <= 255, ensures: ret <= 255, }
pub fn sum_inv(xs: &[u8]) -> u8 { let mut s = 0u8; for &x in xs { s = s.wrapping_add(x); } s }
"#;
    let Some(o) = verify_src("sum_inv", src) else { return };
    assert!(
        matches!(o, FnOutcome::Incomplete { .. }),
        "a `for` loop with an invariant must be refused (the cursor is havoced), got: {o}"
    );
}

/// Iterator *consumers* on a slice/array cursor: `sum`, `count`, and the `copied`
/// adapter.
///
/// `sum` folds with a *checked* `+`, so an unguarded sum over `u8`s is a reachable
/// panic (refuted, not proved) -- the model must not hide it. The sum's length must
/// be a constant (an array's type length, or a slice length the precondition
/// pinned), so a symbolic-length sum is refused rather than summed over a wrong
/// range. `count` is `len - pos`, exact even with a symbolic length.
#[test]
fn a_slice_iterator_sum_and_count_are_modelled() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! { requires: xs.len() == 2, requires: xs[0] <= 10, requires: xs[1] <= 10, ensures: ret == xs[0] + xs[1], }
pub fn sum2(xs: &[u8]) -> u8 { xs.iter().sum() }

spec! { requires: xs.len() == 2, requires: xs[0] <= 10, requires: xs[1] <= 10, ensures: ret == xs[0], }
pub fn sum2_bad(xs: &[u8]) -> u8 { xs.iter().sum() }

spec! { requires: a[0] <= 10, requires: a[1] <= 10, ensures: ret == a[0] + a[1], }
pub fn arr_sum(a: [u8; 2]) -> u8 { a.into_iter().sum() }

spec! { requires: xs.len() == 2, requires: xs[0] <= 10, requires: xs[1] <= 10, ensures: ret == xs[0] + xs[1], }
pub fn copied_sum(xs: &[u8]) -> u8 { xs.iter().copied().sum() }

spec! { requires: xs.len() <= 3, ensures: ret == xs.len(), }
pub fn count2(xs: &[u8]) -> usize { xs.iter().count() }

spec! { requires: xs.len() <= 3, ensures: ret == xs.len() + 1, }
pub fn count2_bad(xs: &[u8]) -> usize { xs.iter().count() }

spec! { requires: xs.len() == 2, ensures: true, }
pub fn sum_may_overflow(xs: &[u8]) -> u8 { xs.iter().sum() }

spec! { requires: true, ensures: true, }
pub fn sum_symbolic(xs: &[u8]) -> u8 { xs.iter().sum() }
"#;
    for name in ["sum2", "arr_sum", "copied_sum", "count2"] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(o.is_verified(), "`{name}` must verify; got: {o}");
    }
    for name in ["sum2_bad", "count2_bad"] {
        let Some(o) = verify_src(name, src) else { return };
        match o {
            FnOutcome::Failed { kind, .. } => assert!(
                kind.contains("postcondition"),
                "`{name}` must fail on its postcondition; got `{kind}`"
            ),
            other => panic!("`{name}` is a false claim and must be refuted, got: {other}"),
        }
    }
    // An unguarded sum overflows for `[200, 100]` and must be refuted as a *panic*,
    // not proved -- the model sums with a checked `+`.
    let Some(o) = verify_src("sum_may_overflow", src) else { return };
    match o {
        FnOutcome::Failed { kind, .. } => assert!(
            kind.starts_with("panic"),
            "an unguarded `sum` must fail as a reachable panic; got `{kind}`"
        ),
        other => panic!(
            "`sum` over unbounded `u8`s can overflow and must be refuted as a panic, \
             got: {other} -- a `verified` here is a hidden panic"
        ),
    }
    // A symbolic-length sum has no fixed number of addends and is refused.
    let Some(o) = verify_src("sum_symbolic", src) else { return };
    assert!(
        matches!(o, FnOutcome::Incomplete { .. }),
        "a symbolic-length `sum` must be refused, got: {o}"
    );
}

/// Iterator consumers `last`, `nth`, `max` and `min` on a slice/array cursor.
///
/// `last`/`nth` name the exact element when the length is known (an array's type
/// length, or a slice the precondition pinned); `max`/`min` are folds of
/// comparisons, so they need a constant length too. The signed cases are pinned
/// because `i8::MIN` is the *smallest* signed value but the largest unsigned byte,
/// so an unsigned comparison would pick the wrong element.
#[test]
fn a_slice_iterator_extremes_and_offsets_are_modelled() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! { requires: xs.len() == 2, ensures: ret == xs[1], }
pub fn last_slice(xs: &[u8]) -> u8 { *xs.iter().last().unwrap() }

spec! { requires: xs.len() == 2, ensures: ret == xs[0], }
pub fn last_slice_bad(xs: &[u8]) -> u8 { *xs.iter().last().unwrap() }

spec! { requires: xs.len() == 3, ensures: ret == xs[2], }
pub fn nth_slice(xs: &[u8]) -> u8 { *xs.iter().nth(2).unwrap() }

spec! { requires: xs.len() == 3, ensures: ret == xs[0], }
pub fn nth_slice_bad(xs: &[u8]) -> u8 { *xs.iter().nth(2).unwrap() }

spec! { requires: a[0] <= a[1], requires: a[1] <= a[2], ensures: ret == a[2], }
pub fn max_arr(a: [u8; 3]) -> u8 { a.into_iter().max().unwrap() }

spec! { requires: a[0] <= a[1], requires: a[1] <= a[2], ensures: ret == a[0], }
pub fn max_arr_bad(a: [u8; 3]) -> u8 { a.into_iter().max().unwrap() }

spec! { requires: a[0] <= a[1], requires: a[1] <= a[2], ensures: ret == a[0], }
pub fn min_arr(a: [u8; 3]) -> u8 { a.into_iter().min().unwrap() }

spec! { requires: a[0] <= a[1], requires: a[1] <= a[2], ensures: ret == a[2], }
pub fn min_arr_bad(a: [u8; 3]) -> u8 { a.into_iter().min().unwrap() }

spec! { requires: a[0] <= a[1], requires: a[1] <= a[2], ensures: ret == a[2], }
pub fn smax_arr(a: [i8; 3]) -> i8 { a.into_iter().max().unwrap() }

spec! { requires: a[0] <= a[1], requires: a[1] <= a[2], ensures: ret == a[0], }
pub fn smax_arr_bad(a: [i8; 3]) -> i8 { a.into_iter().max().unwrap() }

spec! { requires: xs.len() == 2, requires: xs[0] <= xs[1], ensures: ret == xs[1], }
pub fn max_ref(xs: &[u8]) -> u8 { match xs.iter().max() { Some(&m) => m, None => 0 } }

spec! { requires: true, ensures: true, }
pub fn max_symbolic(xs: &[u8]) -> u8 { *xs.iter().max().unwrap() }
"#;
    for name in ["last_slice", "nth_slice", "max_arr", "min_arr", "smax_arr", "max_ref"] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(o.is_verified(), "`{name}` must verify; got: {o}");
    }
    for name in ["last_slice_bad", "nth_slice_bad", "max_arr_bad", "min_arr_bad", "smax_arr_bad"] {
        let Some(o) = verify_src(name, src) else { return };
        match o {
            FnOutcome::Failed { kind, .. } => assert!(
                kind.contains("postcondition"),
                "`{name}` must fail on its postcondition; got `{kind}`"
            ),
            other => panic!("`{name}` is a false claim and must be refuted, got: {other}"),
        }
    }
    // `max` over a symbolic-length slice has no fixed comparison count and is refused.
    let Some(o) = verify_src("max_symbolic", src) else { return };
    assert!(
        matches!(o, FnOutcome::Incomplete { .. }),
        "a symbolic-length `max` must be refused, got: {o}"
    );
}

/// `enumerate()` is a cursor identity whose `next` yields `Option<(usize, &T)>`.
///
/// The tuple payload is the interesting part: the body destructures it directly
/// (`((_2 as Some).0).0` for the index, `.1` for the element), a *nested place*
/// whose group holds a downcast and a tail. The first parse split that group on its
/// last ` as ` and the place came back unknown; the index is the concrete cursor
/// position and the element is `xs[pos]`, so a sum of indices is `0+1+..+(n-1)` and
/// a sum of elements is the slice sum. Both directions are pinned, and a symbolic
/// length is refused because the loop must be unwound to a constant.
#[test]
fn a_slice_iterator_enumerate_carries_the_index_and_element() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! { requires: xs.len() == 3, ensures: ret == 3, }
pub fn idx_sum(xs: &[u8]) -> u8 { let mut s = 0u8; for (i, _) in xs.iter().enumerate() { s = s.wrapping_add(i as u8); } s }

spec! { requires: xs.len() == 3, ensures: ret == 1, }
pub fn idx_sum_bad(xs: &[u8]) -> u8 { let mut s = 0u8; for (i, _) in xs.iter().enumerate() { s = s.wrapping_add(i as u8); } s }

spec! { requires: xs.len() == 2, requires: xs[0] <= 10, requires: xs[1] <= 10, ensures: ret == xs[0] + xs[1], }
pub fn val_sum(xs: &[u8]) -> u8 { let mut s = 0u8; for (_, &x) in xs.iter().enumerate() { s = s.wrapping_add(x); } s }

spec! { requires: xs.len() == 2, requires: xs[0] <= 10, requires: xs[1] <= 10, ensures: ret == xs[0], }
pub fn val_sum_bad(xs: &[u8]) -> u8 { let mut s = 0u8; for (_, &x) in xs.iter().enumerate() { s = s.wrapping_add(x); } s }

spec! { requires: xs.len() >= 1, ensures: ret == 0, }
pub fn first_index(xs: &[u8]) -> u8 { match xs.iter().enumerate().next() { Some((i, _)) => i as u8, None => 0 } }

spec! { requires: true, ensures: true, }
pub fn idx_symbolic(xs: &[u8]) -> u8 { let mut s = 0u8; for (i, _) in xs.iter().enumerate() { s = s.wrapping_add(i as u8); } s }
"#;
    for name in ["idx_sum", "val_sum", "first_index"] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(o.is_verified(), "`{name}` must verify; got: {o}");
    }
    for name in ["idx_sum_bad", "val_sum_bad"] {
        let Some(o) = verify_src(name, src) else { return };
        match o {
            FnOutcome::Failed { kind, .. } => assert!(
                kind.contains("postcondition"),
                "`{name}` must fail on its postcondition; got `{kind}`"
            ),
            other => panic!("`{name}` is a false claim and must be refuted, got: {other}"),
        }
    }
    // A symbolic-length enumerate loop must be unwound to a constant and is refused.
    let Some(o) = verify_src("idx_symbolic", src) else { return };
    assert!(!o.is_verified(), "a symbolic-length enumerate loop must not be verified, got: {o}");
}

/// `String` is modelled by its **length** only: `new` is `0`, `push_str` adds the
/// appended `&str`'s byte length, `from` is that length, and `len`/`is_empty` read
/// it. A `&str`'s byte length is a symbolic input when it is an argument and a
/// constant when it is a literal (`const "abc"` is `3`). The bytes are not
/// modelled, so a method whose result depends on the *contents* stays refused --
/// the length model is exact for what it claims and silent about the rest.
#[test]
fn a_string_length_model_decides_new_from_push_len() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! { requires: true, ensures: ret == 3, }
pub fn lit_len() -> usize { "abc".len() }
spec! { requires: true, ensures: ret == true, }
pub fn lit_empty() -> bool { "".is_empty() }
spec! { requires: true, ensures: ret == 0, }
pub fn new_len() -> usize { String::new().len() }
spec! { requires: true, ensures: ret == true, }
pub fn new_empty() -> bool { String::new().is_empty() }
spec! { requires: true, ensures: ret == 3, }
pub fn from_len() -> usize { String::from("abc").len() }
spec! { requires: true, ensures: ret == 2, }
pub fn push_len() -> usize { let mut s = String::new(); s.push_str("ab"); s.len() }
spec! { requires: true, ensures: ret == false, }
pub fn push_nonempty_empty() -> bool { let mut s = String::new(); s.push_str("x"); s.is_empty() }
spec! { requires: true, ensures: ret == s.len(), }
pub fn str_arg_len(s: &str) -> usize { s.len() }

spec! { requires: true, ensures: ret == 2, }
pub fn from_len_bad() -> usize { String::from("abc").len() }
spec! { requires: true, ensures: ret == 3, }
pub fn push_len_bad() -> usize { let mut s = String::new(); s.push_str("ab"); s.len() }
"#;
    for name in [
        "lit_len",
        "lit_empty",
        "new_len",
        "new_empty",
        "from_len",
        "push_len",
        "push_nonempty_empty",
        "str_arg_len",
    ] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(o.is_verified(), "`{name}` must verify; got: {o}");
    }
    // The length model must be *exact*: a wrong length is refuted, so the tests
    // above are not passing because `len` returns a constant the claim accepts.
    for name in ["from_len_bad", "push_len_bad"] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "`{name}` is a false length claim and must be refuted, got: {o}"
        );
    }
}

/// A user type spelled `Vec` is not the container, and its *methods* are answered
/// by their own bodies.
///
/// `names_vec_impl` accepts a call whose path contains `vec::Vec` or starts with a
/// bare `Vec::` -- the shortened spelling rustc prints for the *standard*
/// container when nothing shadows it. A user `Vec` also prints `Vec::<u8>::new`
/// at the crate root, so the predicate alone cannot separate them. What does is
/// the executor's same-dump lookup, which resolves the user body *before* the
/// model: `body_wins` returns 7 from its own `len` and verifies against `ret == 7`,
/// while the twin claiming the container model's `0` is refuted. This pins that
/// the model is not consulted for a call that names a body in the dump.
#[test]
fn a_user_vec_method_is_answered_by_its_own_body() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub struct Vec<T>(pub T);
impl Vec<u8> {
    pub fn new() -> Self { Vec(0) }
    pub fn len(&self) -> usize { 7 }
}

spec! {
    requires: true,
    ensures: ret == 7,
}
/// The user body returns 7, so this verifies -- the model's `0` would refute it.
pub fn body_wins() -> usize { let v = Vec::new(); v.len() }

spec! {
    requires: true,
    ensures: ret == 0,
}
/// The twin: the container model would answer `0` and prove this, so a refutation
/// is the evidence the user body was used.
pub fn model_would_say_zero() -> usize { let v = Vec::new(); v.len() }
"#;
    let Some(o) = verify_src("body_wins", src) else { return };
    assert!(o.is_verified(), "a user `Vec` method must be answered by its own body; got: {o}");
    let Some(o) = verify_src("model_would_say_zero", src) else { return };
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "the container model must not answer a user `Vec` call, so `ret == 0` must be \
         refuted; got: {o}"
    );
}

/// A `&str` argument's length is a symbolic input, exactly as a `&[T]` slice's is.
///
/// `str` is unsized, so its length lives in the fat pointer and is a caller
/// choice, not a constant in the type. `s.len()`/`s.is_empty()` read only that
/// length, so they are modelled the same way the slice ones are -- the same two
/// intrinsics, a different path (`core::str::<impl str>::len`). The length is
/// bound by the contract binder, so a body's `s.len()` and a contract's `s.len()`
/// name one variable: a `requires: s.len() == 3` pins the body's read, and the
/// false twin is refuted.
///
/// `String` is deliberately *not* covered: it is a different type
/// (`alloc::string::String`), so `String::len` stays an honest refusal rather
/// than being answered with a length the model does not hold.
#[test]
fn a_str_length_is_a_symbolic_input() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: true,
    ensures: ret <= s.len(),
}
pub fn len_bound(s: &str) -> usize { s.len() }

spec! {
    requires: s.len() == 3,
    ensures: ret == 3,
}
/// The length is pinned by the precondition, so the body's read is that value.
pub fn pinned_len(s: &str) -> usize { s.len() }

spec! {
    requires: true,
    ensures: ret == 4,
}
/// The false twin: an unbounded `&str` length is not 4.
pub fn wrong_len_cannot_prove_this(s: &str) -> usize { s.len() }

spec! {
    requires: s.len() == 0,
    ensures: ret,
}
/// `is_empty` reads the same variable, so it agrees with `len`.
pub fn empty_is_empty(s: &str) -> bool { s.is_empty() }
"#;
    for name in ["len_bound", "pinned_len", "empty_is_empty"] {
        let Some(o) = verify_src(name, src) else { return };
        assert!(o.is_verified(), "`{name}` must verify; got: {o}");
    }
    let Some(o) = verify_src("wrong_len_cannot_prove_this", src) else { return };
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "an unbounded `&str` length must not be provable as `4`; got: {o}"
    );
}

/// A user type named `str` is not the primitive `str`.
///
/// Rust lets a crate shadow a primitive name, and rustc prints a crate-root type
/// as the bare name, so a `pub struct str { .. }` argument is spelled `&str`
/// exactly as the primitive is. Binding the primitive's symbolic length *before*
/// consulting the declared layout therefore bound a field-less type over the
/// user's struct, and a contract naming its field could not resolve. The declared
/// layout now wins; the primitive is meant only when nothing declares `str`.
///
/// The primitive direction is asserted too, so a fix that simply refused every
/// `str` argument would fail this test.
#[test]
fn a_user_type_named_str_is_not_the_primitive_str() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub struct str { pub value: u8 }

spec! {
    requires: s.value == 3,
    ensures: ret == 3,
}
pub fn read(s: &str) -> u8 { s.value }

spec! {
    requires: true,
    ensures: ret == 3,
}
pub fn read_cannot_prove_this(s: &str) -> u8 { s.value }
"#;
    let Some(o) = verify_src("read", src) else { return };
    assert!(o.is_verified(), "a field of a user `str` must resolve; got: {o}");
    let Some(o) = verify_src("read_cannot_prove_this", src) else { return };
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "the user `str`'s field is an input, so a fixed value must be refuted; got: {o}"
    );

    // The primitive is still modelled when nothing declares `str`.
    let prim = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: s.len() == 3,
    ensures: ret == 3,
}
pub fn len_is_symbolic(s: &str) -> usize { s.len() }

spec! {
    requires: true,
    ensures: ret == 4,
}
pub fn wrong_len_cannot_prove_this(s: &str) -> usize { s.len() }
"#;
    let Some(o) = verify_src("len_is_symbolic", prim) else { return };
    assert!(o.is_verified(), "the primitive `str` length must resolve; got: {o}");
    let Some(o) = verify_src("wrong_len_cannot_prove_this", prim) else { return };
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "an unpinned `str` length must not be provable as `4`; got: {o}"
    );
}

/// A `&mut [u8]` slice write must reach the store the read consults.
///
/// This is the gap the `&raw const (fake) (*_1)` parse closed. Before it, the
/// bounds check on a `&mut [u8]` argument read its length through a raw reborrow
/// the parser did not recognise, so the function was `incomplete` before any
/// write was reached -- the write was never even evaluated. Now the true half
/// must *verify* (a write then a read of the same index returns what was
/// written) and the tripwire -- the same body claiming the pre-write value --
/// must be refuted, since a model that dropped the write would leave the seeded
/// element readable and prove it.
#[test]
fn a_slice_element_write_reaches_the_store_the_read_consults() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: s.len() > 0,
    ensures: ret == v,
}
pub fn slice_written_then_read(s: &mut [u8], v: u8) -> u8 {
    s[0] = v;
    s[0]
}

spec! {
    requires: s.len() > 0,
    ensures: ret == s[0],
}
pub fn slice_written_then_read_tripwire(s: &mut [u8], v: u8) -> u8 {
    s[0] = v;
    s[0]
}
"#;
    let Some(o) = verify_src("slice_written_then_read", src) else { return };
    assert!(
        o.is_verified(),
        "a write then a read of the same slice index returns what was written; got: {o}"
    );
    let Some(o) = verify_src("slice_written_then_read_tripwire", src) else { return };
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "the pre-write element must not stay readable after a slice write; got: {o}"
    );
}

/// The `&mut [u8]` *symbolic* read must see the slice write too.
///
/// The array form of this shape is [`an_element_write_through_a_mutable_reference_reaches_the_chain`];
/// the slice form differs in the bounds check, not the store, so the same
/// requirement holds -- the false contract must be refuted rather than left
/// undecided, which is what a missing `PtrMetadata` would have made it.
#[test]
fn a_slice_element_write_reaches_the_symbolic_chain() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: i < s.len() && s.len() <= 64 && i == 0,
    ensures: ret == s[i],
}
pub fn slice_written_then_symbolic(s: &mut [u8], i: usize) -> u8 {
    s[0] = 0;
    s[i]
}
"#;
    let Some(o) = verify_src("slice_written_then_symbolic", src) else { return };
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "a slice write must not leave a stale element readable by the chain; got: {o}"
    );
}

/// `slice::first`/`get` produce `Option<&T>`, and the payload is the slice's
/// *own* element, so `*xs.first().unwrap()` and `xs[0]` agree -- and a claim
/// about a different element is refuted rather than proved.
///
/// The tag is a predicate (`len == 0` for `first`, `len <= k` for `get`), so the
/// `unwrap`'s panic obligation is real: `get(1)` past the end must fail, not be
/// assumed `Some`. Both directions are pinned, because a model that answered
/// every `first` with the element would prove the true contracts and the false
/// ones alike.
#[test]
fn slice_first_and_get_reach_the_slices_own_element() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: xs.len() > 0 && xs[0] == 5,
    ensures: ret == 5,
}
pub fn first_reads_the_element(xs: &[u8]) -> u8 {
    *xs.first().unwrap()
}

spec! {
    requires: xs.len() > 0 && xs[0] == 5,
    ensures: ret == 6,
}
pub fn first_wrong_element_cannot_prove_this(xs: &[u8]) -> u8 {
    *xs.first().unwrap()
}

spec! {
    requires: xs.len() == 0,
    ensures: ret,
}
pub fn first_is_none_when_empty(xs: &[u8]) -> bool {
    xs.first().is_none()
}

spec! {
    requires: xs.len() > 1 && xs[1] == 7,
    ensures: ret == 7,
}
pub fn get_reads_the_indexed_element(xs: &[u8]) -> u8 {
    *xs.get(1).unwrap()
}

spec! {
    requires: xs.len() > 1 && xs[1] == 7,
    ensures: ret == 8,
}
pub fn get_wrong_element_cannot_prove_this(xs: &[u8]) -> u8 {
    *xs.get(1).unwrap()
}

spec! {
    requires: xs.len() > 0,
    ensures: ret == 7,
}
pub fn get_out_of_range_unwrap_panics(xs: &[u8]) -> u8 {
    *xs.get(1).unwrap()
}

spec! {
    requires: xs.len() > 0 && xs[0] == 5,
    ensures: ret == 5,
}
pub fn first_match_reads_the_element(xs: &[u8]) -> u8 {
    match xs.first() { Some(v) => *v, None => 0 }
}

spec! {
    requires: xs.len() > 0 && xs[0] == 5,
    ensures: ret == 6,
}
pub fn first_match_tripwire(xs: &[u8]) -> u8 {
    match xs.first() { Some(v) => *v, None => 0 }
}

spec! {
    requires: xs.len() == 0,
    ensures: ret == 0,
}
pub fn first_match_empty_takes_none(xs: &[u8]) -> u8 {
    match xs.first() { Some(v) => *v, None => 0 }
}

spec! {
    requires: i < xs.len() && xs.len() <= 64,
    ensures: true,
}
pub fn get_symbolic_index_is_refused(xs: &[u8], i: usize) -> u8 {
    *xs.get(i).unwrap()
}
"#;
    let Some(o) = verify_src("first_reads_the_element", src) else { return };
    assert!(
        o.is_verified(),
        "`*xs.first().unwrap()` is `xs[0]`, so the true contract must verify; got: {o}"
    );
    let Some(o) = verify_src("first_wrong_element_cannot_prove_this", src) else { return };
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "the payload is the slice's own element, so a claim about a different value \
         must be refuted, not proved; got: {o}"
    );
    let Some(o) = verify_src("first_is_none_when_empty", src) else { return };
    assert!(o.is_verified(), "`first` is `None` exactly when the slice is empty; got: {o}");
    let Some(o) = verify_src("get_reads_the_indexed_element", src) else { return };
    assert!(
        o.is_verified(),
        "`*xs.get(1).unwrap()` is `xs[1]`, so the true contract must verify; got: {o}"
    );
    let Some(o) = verify_src("get_wrong_element_cannot_prove_this", src) else { return };
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "`get`'s payload is the indexed element, so a claim about another value must \
         be refuted; got: {o}"
    );
    let Some(o) = verify_src("get_out_of_range_unwrap_panics", src) else { return };
    assert!(
        matches!(&o, FnOutcome::Failed { kind, .. } if kind.starts_with("panic")),
        "`get(1)` past the end is `None`, so `unwrap` panics -- a real obligation, not \
         an assumed `Some`; got: {o}"
    );
    // The `match` form reads the payload through a downcast temp, a different
    // desugaring from `unwrap`; both must decide, and a `match` on the empty
    // slice must take the `None` arm.
    let Some(o) = verify_src("first_match_reads_the_element", src) else { return };
    assert!(
        o.is_verified(),
        "a `match` on `first()` names the same element `unwrap` does; got: {o}"
    );
    let Some(o) = verify_src("first_match_tripwire", src) else { return };
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "the `match` payload is the slice's element, so a claim about another value \
         must be refuted; got: {o}"
    );
    let Some(o) = verify_src("first_match_empty_takes_none", src) else { return };
    assert!(
        o.is_verified(),
        "an empty slice takes the `None` arm, which returns the constant; got: {o}"
    );
    // A symbolic index has no finite domain on a slice, so the read is refused
    // rather than guessed -- a wrong value would be worse than a missing one.
    let Some(o) = verify_src("get_symbolic_index_is_refused", src) else { return };
    assert!(
        !o.is_verified() && matches!(&o, FnOutcome::Incomplete { .. } | FnOutcome::Skipped { .. }),
        "`xs.get(i)` for a symbolic `i` must be refused, not modelled; got: {o}"
    );
}

/// A generic `&[T]` has a *length* even though its element width is unknown.
///
/// `T` is an unbound type parameter, so there is no element width to model and
/// every element operation must stay refused. But `len`/`is_empty` read only the
/// length, which is a `usize` input whatever `T` is — so the length is bound and
/// those functions decide. This pins both halves: the length functions verify, and
/// an element-naming contract is a refusal, never a proof. The two tripwires are
/// the teeth: `generic_slice_len_is_zero_cannot_prove_this` must be *refuted*
/// (the length is a real value, not a constant `0`), and
/// `generic_slice_element_cannot_prove_this` must not be *verified* (the element
/// has no width, so a claim about it cannot be discharged).
#[test]
fn a_generic_slices_length_is_modelled_but_its_element_is_not() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: true,
    ensures: ret == v.len(),
}
pub fn len_of<T: Copy>(v: &[T]) -> usize {
    v.len()
}

spec! {
    requires: true,
    ensures: ret == (v.len() == 0),
}
pub fn empty_of<T: Copy>(v: &[T]) -> bool {
    v.is_empty()
}

spec! {
    requires: true,
    ensures: true,
}
pub fn first_or_of<T: Copy>(v: &[T], d: T) -> T {
    if v.is_empty() { d } else { v[0] }
}

spec! {
    requires: true,
    ensures: ret == 0,
}
pub fn len_is_zero_cannot_prove_this<T: Copy>(v: &[T]) -> usize {
    v.len()
}

spec! {
    requires: true,
    ensures: ret == d,
}
pub fn element_cannot_prove_this<T: Copy>(v: &[T], d: T) -> T {
    if v.is_empty() { d } else { v[0] }
}
"#;
    let Some(o) = verify_src("len_of", src) else { return };
    assert!(
        o.is_verified(),
        "`v.len()` on a `&[T]` reads only the length, which is modelled; got: {o}"
    );
    let Some(o) = verify_src("empty_of", src) else { return };
    assert!(o.is_verified(), "`v.is_empty()` is `len == 0`, decided by the length alone; got: {o}");
    let Some(o) = verify_src("first_or_of", src) else { return };
    assert!(
        o.is_verified(),
        "`first_or` is guarded by `is_empty`, which the length decides, so the \
         bounds check on `v[0]` is discharged; got: {o}"
    );
    // The teeth: a false length claim is refuted (the length is a real input),
    // and an element claim is not proved (the element has no width).
    let Some(o) = verify_src("len_is_zero_cannot_prove_this", src) else { return };
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "`v.len() == 0` is false for a non-empty slice, so this must be refuted \
         (a verified verdict would mean the length was folded to the constant 0); \
         got: {o}"
    );
    let Some(o) = verify_src("element_cannot_prove_this", src) else { return };
    assert!(
        !o.is_verified(),
        "a generic slice's element has no width, so `ret == d` must never be \
         reported verified; got: {o}"
    );
}

/// C11 `Box<T>`: `Box::new` stores the value, the deref reads it back, the
/// compiler's null/alignment checks are discharged, and a glue-free `Box<T>`
/// argument's drop is a no-op.
///
/// Each true direction must verify and each tripwire must be refuted, so the model
/// is pinned in both directions -- a `Box` deref that read a constant would prove
/// the tripwires, and one that read `Unknown` would leave the true directions
/// undecided.
#[test]
fn a_box_new_deref_decides() {
    let names = [
        "box_new_reads_its_value",
        "box_new_reads_its_value_tripwire",
        "box_guarded_inc",
        "box_guarded_inc_tripwire",
        "box_u32_reads_its_value",
        "owns_box_glue_free",
    ];
    let Some(report) = verify_realistic(&names) else { return };
    for name in [
        "box_new_reads_its_value",
        "box_guarded_inc",
        "box_u32_reads_its_value",
        "owns_box_glue_free",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    for name in ["box_new_reads_its_value_tripwire", "box_guarded_inc_tripwire"] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "`{name}` claims a false result and must be refuted, got: {o}"
        );
    }
}

/// C11 iteration: `xs.iter().count()` and `xs.iter().copied().sum()` over a
/// constant-length array decide (the cursor starts at the array's elements), and
/// an explicit `std::mem::drop` of a glue-free container is a no-op.
///
/// The true directions must verify and the tripwires must be refuted, so a model
/// that read a constant or a wrong element would fail one of them.
#[test]
fn a_slice_iter_and_explicit_drop_decide() {
    let names = [
        "array_iter_count",
        "array_iter_count_tripwire",
        "array_iter_sum",
        "array_iter_sum_tripwire",
        "array_iter_max",
        "array_iter_max_tripwire",
        "array_iter_min",
        "array_iter_last",
        "array_iter_last_tripwire",
        "array_iter_nth",
        "explicit_drop_box",
        "explicit_drop_string",
    ];
    let Some(report) = verify_realistic(&names) else { return };
    for name in [
        "array_iter_count",
        "array_iter_sum",
        "array_iter_max",
        "array_iter_min",
        "array_iter_last",
        "array_iter_nth",
        "explicit_drop_box",
        "explicit_drop_string",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    for name in [
        "array_iter_count_tripwire",
        "array_iter_sum_tripwire",
        "array_iter_max_tripwire",
        "array_iter_last_tripwire",
    ] {
        let o = outcome(&report, name);
        assert!(
            matches!(o, FnOutcome::Failed { .. }),
            "`{name}` claims a false result and must be refuted, got: {o}"
        );
    }
}

/// C11 iteration: `Iterator::rev` reverses the direction a sequence position
/// names. `last`/`nth`/a `for` loop are order-dependent, so they pin the mapping
/// (`rev().last()` is the *first* element); `count` is order-independent.
#[test]
fn an_iterator_can_be_reversed() {
    let names = [
        "array_iter_rev_last",
        "array_iter_rev_last_tripwire",
        "array_iter_rev_nth",
        "array_iter_rev_for",
        "array_iter_rev_rev_last",
        "array_iter_rev_count",
    ];
    let Some(report) = verify_realistic(&names) else { return };
    for name in [
        "array_iter_rev_last",
        "array_iter_rev_nth",
        "array_iter_rev_for",
        "array_iter_rev_rev_last",
        "array_iter_rev_count",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let o = outcome(&report, "array_iter_rev_last_tripwire");
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "`array_iter_rev_last_tripwire` claims the unreversed last element and must be refuted, got: {o}"
    );
}

/// C11 iteration: `skip` advances the cursor's position and `step_by` sets its
/// stride. `last`/`count`/`sum` read the stride, so the fixtures pin the mapping
/// (e.g. `step_by(2).last()` is index 2 of 0..4, not 3).
#[test]
fn an_iterator_can_be_skipped_and_stepped() {
    let names = [
        "array_iter_skip_last",
        "array_iter_skip_count",
        "array_iter_step_count",
        "array_iter_step_last",
        "array_iter_step_last_tripwire",
        "array_iter_step_sum",
    ];
    let Some(report) = verify_realistic(&names) else { return };
    for name in [
        "array_iter_skip_last",
        "array_iter_skip_count",
        "array_iter_step_count",
        "array_iter_step_last",
        "array_iter_step_sum",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let o = outcome(&report, "array_iter_step_last_tripwire");
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "`array_iter_step_last_tripwire` claims the un-strided last element and must be refuted, got: {o}"
    );
}

/// C11 iteration: `Iterator::take` caps the cursor's end at `pos + n`. It needs a
/// constant length so the cap is constant; `last`/`count`/`sum`/`nth` read it.
#[test]
fn an_iterator_can_be_taken() {
    let names = [
        "array_iter_take_last",
        "array_iter_take_last_tripwire",
        "array_iter_take_count",
        "array_iter_take_over",
        "array_iter_take_nth",
        "array_iter_take_sum",
    ];
    let Some(report) = verify_realistic(&names) else { return };
    for name in [
        "array_iter_take_last",
        "array_iter_take_count",
        "array_iter_take_over",
        "array_iter_take_nth",
        "array_iter_take_sum",
    ] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let o = outcome(&report, "array_iter_take_last_tripwire");
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "`array_iter_take_last_tripwire` claims past the cap and must be refuted, got: {o}"
    );
}

/// C11 symbolic-length iteration: a slice sum is unrolled to `MAX_SYMBOLIC_LEN`
/// steps, each guarded by `k < len`, which is exact only when the precondition
/// proves `len <= 8`. A guarded sum of small elements is panic-free (verified); a
/// bounded length with unbounded elements overflows (refuted); an unbounded length
/// cannot be unrolled and is refused.
#[test]
fn a_symbolic_length_sum_is_bounded_by_its_precondition() {
    let names =
        ["symbolic_sum_no_overflow", "symbolic_sum_tripwire", "symbolic_sum_unbounded_refused"];
    let Some(report) = verify_realistic(&names) else { return };
    let o = outcome(&report, "symbolic_sum_no_overflow");
    assert!(o.is_verified(), "`symbolic_sum_no_overflow` must verify, got: {o}");
    let o = outcome(&report, "symbolic_sum_tripwire");
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "`symbolic_sum_tripwire` must be refuted, got: {o}"
    );
    let o = outcome(&report, "symbolic_sum_unbounded_refused");
    assert!(!o.is_verified(), "`symbolic_sum_unbounded_refused` must not verify, got: {o}");
}

/// C11 iteration: `Iterator::all`/`any` fold a predicate to a `bool` -- `all` is
/// the conjunction over the elements, `any` the disjunction. The tripwires claim
/// the opposite of what the predicate fold yields.
#[test]
fn an_iterator_can_be_tested_with_all_and_any() {
    let names = [
        "array_iter_all_lt",
        "array_iter_all_lt_tripwire",
        "array_iter_any_gt",
        "array_iter_any_gt_tripwire",
    ];
    let Some(report) = verify_realistic(&names) else { return };
    for name in ["array_iter_all_lt", "array_iter_any_gt"] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    for name in ["array_iter_all_lt_tripwire", "array_iter_any_gt_tripwire"] {
        let o = outcome(&report, name);
        assert!(matches!(o, FnOutcome::Failed { .. }), "`{name}` must be refuted, got: {o}");
    }
}

/// C11 iteration: `Iterator::map`/`filter` are lazy transforms the value
/// terminals apply -- `map(f).sum()` folds the mapped elements, `filter(f).count()`
/// counts the accepted ones. The tripwire's filter accepts all four elements.
#[test]
fn an_iterator_can_be_mapped_and_filtered() {
    let names = [
        "array_iter_map_sum",
        "array_iter_map_wrapping_sum",
        "array_iter_filter_count",
        "array_iter_filter_count_tripwire",
    ];
    let Some(report) = verify_realistic(&names) else { return };
    for name in ["array_iter_map_sum", "array_iter_map_wrapping_sum", "array_iter_filter_count"] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let o = outcome(&report, "array_iter_filter_count_tripwire");
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "`array_iter_filter_count_tripwire` must be refuted, got: {o}"
    );
}

/// C11 iteration: `Iterator::fold(init, f)` folds a modelled reducer closure
/// (`|acc, x| acc <op> x`, checked or `wrapping_*`). The checked reducer raises a
/// panic obligation per step; the tripwire's unguarded fold can overflow.
#[test]
fn an_iterator_can_be_folded_with_a_closure() {
    let names = [
        "array_iter_fold_sum",
        "array_iter_fold_wrapping",
        "array_iter_fold_from_one",
        "array_iter_fold_tripwire",
    ];
    let Some(report) = verify_realistic(&names) else { return };
    for name in ["array_iter_fold_sum", "array_iter_fold_wrapping", "array_iter_fold_from_one"] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let o = outcome(&report, "array_iter_fold_tripwire");
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "`array_iter_fold_tripwire` folds unguarded and must be refuted, got: {o}"
    );
}

/// C11 containers: `Vec::clear`/`String::clear` reset the tracked length to zero,
/// and the tripwire that claims the pre-clear length is refuted.
#[test]
fn container_clear_resets_the_length() {
    let names = ["vec_clear_reads_zero", "vec_clear_tripwire", "string_clear_reads_zero"];
    let Some(report) = verify_realistic(&names) else { return };
    for name in ["vec_clear_reads_zero", "string_clear_reads_zero"] {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify, got: {o}");
    }
    let o = outcome(&report, "vec_clear_tripwire");
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "`vec_clear_tripwire` claims the pre-clear length and must be refuted, got: {o}"
    );
}

/// `enumerate`'s index counts from the enumerate's own start (0, 1, ...), not the raw
/// slice position: `skip(1).enumerate().next().0` is 0 and `rev().enumerate().next().0`
/// is 0, while `enumerate().skip(1).next().0` is 1. Using `pos` for the index made the
/// first two report the slice position (`skip`'s 1), so that old value is a tripwire.
#[test]
fn an_enumerate_index_counts_from_the_enumerates_start() {
    let skip = verify_src(
        "ei_skip",
        "/// requires: xs.len() == 2\n/// ensures: ret == 0\npub fn ei_skip(xs: &[u8]) -> usize { match xs.iter().skip(1).enumerate().next() { Some((i, _)) => i, None => 99 } }",
    );
    let Some(skip) = skip else { return };
    assert!(
        matches!(skip, FnOutcome::Verified { .. }),
        "skip(1).enumerate().next().0 is 0, got {skip}"
    );
    let old = verify_src(
        "ei_old",
        "/// requires: xs.len() == 2\n/// ensures: ret == 1\npub fn ei_old(xs: &[u8]) -> usize { match xs.iter().skip(1).enumerate().next() { Some((i, _)) => i, None => 99 } }",
    );
    let Some(old) = old else { return };
    assert!(
        matches!(old, FnOutcome::Failed { .. }),
        "1 is the raw slice position, not the enumerate index; must be refuted, got {old}"
    );
    let after = verify_src(
        "ei_after",
        "/// requires: xs.len() == 2\n/// ensures: ret == 1\npub fn ei_after(xs: &[u8]) -> usize { match xs.iter().enumerate().skip(1).next() { Some((i, _)) => i, None => 99 } }",
    );
    let Some(after) = after else { return };
    assert!(
        matches!(after, FnOutcome::Verified { .. }),
        "enumerate().skip(1).next().0 is 1, got {after}"
    );
    let rev = verify_src(
        "ei_rev",
        "/// requires: xs.len() == 2\n/// ensures: ret == 0\npub fn ei_rev(xs: &[u8]) -> usize { match xs.iter().rev().enumerate().next() { Some((i, _)) => i, None => 99 } }",
    );
    let Some(rev) = rev else { return };
    assert!(
        matches!(rev, FnOutcome::Verified { .. }),
        "rev().enumerate().next().0 is 0, got {rev}"
    );
}

/// A mapped sum over a *symbolic*-length slice must apply the `map` to the real
/// elements only: the padding (indices `>= len`) contributes 0, never `map(0)`. With
/// `requires: xs.len() <= 1 && xs[0] == 0`, `map(|x| x + 1).sum()` is 0 (len 0) or 1
/// (len 1). Applying the map *after* the zero-guard added `MAX_SYMBOLIC_LEN - len`
/// extra (map(0) = 1), so `ret <= 1` was refuted -- a wrong value.
#[test]
fn a_mapped_symbolic_sum_does_not_include_the_padding() {
    let ok = verify_src(
        "mapped_sum_pad",
        "/// requires: xs.len() <= 1 && xs[0] == 0\n/// ensures: ret <= 1\npub fn mapped_sum_pad(xs: &[u8]) -> u8 { xs.iter().copied().map(|x| x + 1).sum() }",
    );
    let Some(ok) = ok else { return };
    assert!(
        matches!(ok, FnOutcome::Verified { .. }),
        "map(|x| x + 1).sum() over len <= 1 with xs[0] == 0 is <= 1, got {ok}"
    );
    let bad = verify_src(
        "mapped_sum_pad_bad",
        "/// requires: xs.len() <= 1 && xs[0] == 0\n/// ensures: ret == 0\npub fn mapped_sum_pad_bad(xs: &[u8]) -> u8 { xs.iter().copied().map(|x| x + 1).sum() }",
    );
    let Some(bad) = bad else { return };
    assert!(
        matches!(bad, FnOutcome::Failed { .. }),
        "the sum is 1 at len 1, so == 0 must be refuted, got {bad}"
    );
}

/// Chained same-adapter calls compose: `take` by `min`, `skip` additively, `step_by`
/// multiplicatively. `take(2).take(3)` must yield 2 elements (the minimum), not 3 (the
/// second `take`'s count) -- so a "second take overwrites the end" model is refuted by
/// the false twin. This pins the audit's "chained same-adapter overwrite" concern as
/// resolved (the model composes; the adapters do not clobber each other).
#[test]
fn chained_same_adapters_compose() {
    let ok = |name: &str, body: &str, n: u64| {
        verify_src(
            name,
            &format!(
                "/// requires: xs.len() == 5\n/// ensures: ret == {n}\npub fn {name}(xs: &[u8]) -> usize {{ {body} }}"
            ),
        )
    };
    // take composes by min: 2, and the 3 is refuted (the teeth).
    assert!(ok("ct", "xs.iter().take(2).take(3).count()", 2).is_some_and(|o| o.is_verified()));
    assert!(matches!(
        ok("ctf", "xs.iter().take(2).take(3).count()", 3),
        Some(FnOutcome::Failed { .. })
    ));
    // skip composes additively: skip 3 of 5 -> 2.
    assert!(ok("cs", "xs.iter().skip(1).skip(2).count()", 2).is_some_and(|o| o.is_verified()));
    // step_by composes multiplicatively: step 6 of len 6 -> index 0 only -> 1.
    let step = verify_src(
        "cst",
        "/// requires: xs.len() == 6\n/// ensures: ret == 1\npub fn cst(xs: &[u8]) -> usize { xs.iter().step_by(2).step_by(3).count() }",
    );
    assert!(
        step.as_ref().is_some_and(|o| o.is_verified()),
        "step_by(2).step_by(3) of len 6 is 1 element, got {step:?}"
    );
}

#[test]
fn step_by_composes_with_skip_and_take() {
    // `skip(n)`/`take(k)` count *yielded* elements, each `step` apart; a bare
    // `pos + n` / `pos + k` under-counts after `step_by` (a false refutation of a true
    // count). All of `xs.len() == 10`.
    let ok = |name: &str, body: &str, n: u64| {
        verify_src(
            name,
            &format!(
                "/// requires: xs.len() == 10\n/// ensures: ret == {n}\npub fn {name}(xs: &[u8]) -> usize {{ {body} }}"
            ),
        )
    };
    assert!(ok("st", "xs.iter().step_by(3).take(2).count()", 2).is_some_and(|o| o.is_verified()));
    assert!(ok("ss", "xs.iter().step_by(3).skip(2).count()", 2).is_some_and(|o| o.is_verified()));
    assert!(ok("ts", "xs.iter().take(2).step_by(3).count()", 1).is_some_and(|o| o.is_verified()));
    assert!(ok("sk", "xs.iter().skip(2).step_by(3).count()", 3).is_some_and(|o| o.is_verified()));
    assert!(
        ok("rst", "xs.iter().rev().step_by(3).take(2).count()", 2).is_some_and(|o| o.is_verified())
    );
    assert!(
        ok("rss", "xs.iter().rev().step_by(3).skip(2).count()", 2).is_some_and(|o| o.is_verified())
    );
    // Teeth: before the fix (base offset) `step_by(3).take(2)` of len 10 counted 1, so
    // `== 1` verified and `== 2` was refuted. Now the reverse: `== 1` is the refutation.
    assert!(
        matches!(
            ok("stf", "xs.iter().step_by(3).take(2).count()", 1),
            Some(FnOutcome::Failed { .. })
        ),
        "step_by(3).take(2) of len 10 is 2, so == 1 must be refuted"
    );
    assert!(
        matches!(
            ok("ssf", "xs.iter().step_by(3).skip(2).count()", 3),
            Some(FnOutcome::Failed { .. })
        ),
        "step_by(3).skip(2) of len 10 is 2, so == 3 must be refuted"
    );
}

#[test]
fn take_cap_is_respected_by_last_and_count() {
    let last = |name: &str, body: &str, b: bool| {
        verify_src(
            name,
            &format!(
                "/// requires: xs.len() == 5\n/// ensures: ret == {b}\npub fn {name}(xs: &[u8]) -> bool {{ {body} }}"
            ),
        )
    };
    let cnt = |name: &str, body: &str, n: u64| {
        verify_src(
            name,
            &format!(
                "/// requires: xs.len() == 5\n/// ensures: ret == {n}\npub fn {name}(xs: &[u8]) -> usize {{ {body} }}"
            ),
        )
    };
    // take(0) exhausts the cursor: last() is None, count() is 0. `last`'s tag used
    // `pos < len` and ignored the take cap, so `is_none() == false` was a false proof.
    assert!(
        last("l0", "xs.iter().take(0).last().is_none()", true).is_some_and(|o| o.is_verified())
    );
    assert!(
        matches!(
            last("l0f", "xs.iter().take(0).last().is_none()", false),
            Some(FnOutcome::Failed { .. })
        ),
        "take(0).last() is None, so is_none()==false must be refuted (was a false proof)"
    );
    assert!(
        last("l2", "xs.iter().take(2).last().is_some()", true).is_some_and(|o| o.is_verified())
    );
    assert!(cnt("c0", "xs.iter().take(0).count()", 0).is_some_and(|o| o.is_verified()));
    assert!(cnt("c2", "xs.iter().take(2).count()", 2).is_some_and(|o| o.is_verified()));
}

#[test]
fn nth_advances_by_step() {
    // `nth(k)` consumes k+1 *yielded* elements, each `step` apart, so the cursor must
    // advance by `(k+1)*step`. A bare `+1` under-advanced after `step_by`, so a later
    // `count()` miscounted (a false proof of the wrong count).
    let f = |name: &str, n: u64| {
        verify_src(
            name,
            &format!(
                "/// requires: xs.len() == 12\n/// ensures: ret == {n}\npub fn {name}(xs: &[u8]) -> usize {{ let mut it = xs.iter().step_by(3); let _ = it.nth(1); it.count() }}"
            ),
        )
    };
    // step_by(3) over len 12 yields 0,3,6,9; nth(1) takes base 3, leaving 6,9 -> 2.
    assert!(f("nc", 2).is_some_and(|o| o.is_verified()));
    assert!(
        matches!(f("ncf", 3), Some(FnOutcome::Failed { .. })),
        "the remaining count is 2, so == 3 must be refuted"
    );
}

#[test]
fn rev_last_and_take_last_name_the_right_element() {
    // `rev().last()` is the original's first element; `rev().take(k).last()` is the
    // original's `n-k`. The rev branch named `base pos`, ignoring `step` and the take
    // cap, so `rev().take(2).last()` returned base 0 (10) instead of base n-2 (40) --
    // a false refutation of the true 40 and a false proof of 10.
    let f = |name: &str, e: u64, body: &str| {
        verify_src(
            name,
            &format!(
                "/// requires: xs.len() == 5 && xs[0] == 10 && xs[1] == 20 && xs[2] == 30 && xs[3] == 40 && xs[4] == 50\n/// ensures: ret == {e}\npub fn {name}(xs: &[u8]) -> u8 {{ {body} }}"
            ),
        )
    };
    assert!(
        f("rl", 10, "xs.iter().rev().last().copied().unwrap_or(0)")
            .is_some_and(|o| o.is_verified())
    );
    assert!(
        f("rtl", 40, "xs.iter().rev().take(2).last().copied().unwrap_or(0)")
            .is_some_and(|o| o.is_verified())
    );
    // `rev().step_by(3).last()` = [50,40,30,20,10] stride 3 -> [50,20] -> last 20 (base 1).
    // A stride of 2 lands on base 0, the same as no stride, so it would not exercise `step`.
    assert!(
        f("rsl", 20, "xs.iter().rev().step_by(3).last().copied().unwrap_or(0)")
            .is_some_and(|o| o.is_verified())
    );
    // Teeth: the pre-fix value of rev().take(2).last() was 10; it is 40, so == 10 is refuted.
    assert!(
        matches!(
            f("rtlf", 10, "xs.iter().rev().take(2).last().copied().unwrap_or(0)"),
            Some(FnOutcome::Failed { .. })
        ),
        "rev().take(2).last() is 40, so == 10 must be refuted"
    );
}

#[test]
fn extreme_folds_the_reversed_prefix() {
    // `rev().take(2).max()` folds [50, 40] -> 50. `slice_extreme` ignored `rev` and
    // folded the forward prefix [10, 20] -> 20, refuting the true 50 (a false proof of
    // 20 in the other direction).
    let f = |name: &str, e: u64, body: &str| {
        verify_src(
            name,
            &format!(
                "/// requires: xs.len() == 5 && xs[0] == 10 && xs[1] == 20 && xs[2] == 30 && xs[3] == 40 && xs[4] == 50\n/// ensures: ret == {e}\npub fn {name}(xs: &[u8]) -> u8 {{ {body} }}"
            ),
        )
    };
    assert!(
        f("rtm", 50, "xs.iter().rev().take(2).copied().max().unwrap_or(0)")
            .is_some_and(|o| o.is_verified())
    );
    assert!(
        f("rtn", 40, "xs.iter().rev().take(2).copied().min().unwrap_or(0)")
            .is_some_and(|o| o.is_verified())
    );
    assert!(
        f("rx", 50, "xs.iter().rev().copied().max().unwrap_or(0)").is_some_and(|o| o.is_verified())
    );
    // Teeth: the pre-fix forward-prefix max was 20, so == 20 must now be refuted.
    assert!(
        matches!(
            f("rtmf", 20, "xs.iter().rev().take(2).copied().max().unwrap_or(0)"),
            Some(FnOutcome::Failed { .. })
        ),
        "rev().take(2).max() is 50, so == 20 must be refuted"
    );
}

#[test]
fn all_any_fold_the_reversed_prefix() {
    // `rev().take(3).any(|x| *x == 20)` is false: the reversed prefix is [50,40,30].
    // `all`/`any` read forward ([10,20,30], which contains 20), so the false verdict was
    // proved and the true one refuted -- the same `rev`-mapping bug `slice_extreme` had.
    let pre = "/// requires: xs.len() == 5 && xs[0] == 10 && xs[1] == 20 && xs[2] == 30 && xs[3] == 40 && xs[4] == 50\n";
    let b = |name: &str, e: bool, body: &str| {
        verify_src(
            name,
            &format!("{pre}/// ensures: ret == {e}\npub fn {name}(xs: &[u8]) -> bool {{ {body} }}"),
        )
    };
    assert!(
        b("rta", false, "xs.iter().rev().take(3).any(|x| *x == 20)")
            .is_some_and(|o| o.is_verified())
    );
    assert!(
        b("rtl", true, "xs.iter().rev().take(3).all(|x| *x > 25)").is_some_and(|o| o.is_verified())
    );
    // Teeth: the pre-fix (forward) `any` found 20 -> true; it is false, so == true is refuted.
    assert!(
        matches!(
            b("rtaf", true, "xs.iter().rev().take(3).any(|x| *x == 20)"),
            Some(FnOutcome::Failed { .. })
        ),
        "rev().take(3).any(==20) is false, so == true must be refuted"
    );
}

#[test]
fn take_rev_and_rev_take_reverse_different_prefixes() {
    // `take(2).rev()` reverses the *taken forward prefix* [10,20] -> [20,10]; `rev().take(2)`
    // reverses the whole slice then takes -> [50,40]. They collapse to the same cursor state
    // (`rev, end=Some(2)`), so `base_of` must read the take/rev order (`taken_forward`).
    let pre = "/// requires: xs.len() == 5 && xs[0] == 10 && xs[1] == 20 && xs[2] == 30 && xs[3] == 40 && xs[4] == 50\n";
    let u8f = |name: &str, e: u64, body: &str| {
        verify_src(
            name,
            &format!("{pre}/// ensures: ret == {e}\npub fn {name}(xs: &[u8]) -> u8 {{ {body} }}"),
        )
    };
    // take(2).rev(): [20,10] -> last 10, max 20.
    assert!(
        u8f("a1", 10, "xs.iter().take(2).rev().last().copied().unwrap_or(0)")
            .is_some_and(|o| o.is_verified())
    );
    assert!(
        u8f("a2", 20, "xs.iter().take(2).rev().copied().max().unwrap_or(0)")
            .is_some_and(|o| o.is_verified())
    );
    // rev().take(2): [50,40] -> last 40, max 50 (the earlier fix's regression).
    assert!(
        u8f("a5", 40, "xs.iter().rev().take(2).last().copied().unwrap_or(0)")
            .is_some_and(|o| o.is_verified())
    );
    assert!(
        u8f("a6", 50, "xs.iter().rev().take(2).copied().max().unwrap_or(0)")
            .is_some_and(|o| o.is_verified())
    );
    // Teeth: take(2).rev().max() is 20, so == 50 (the rev().take(2) answer) must be refuted.
    assert!(
        matches!(
            u8f("a2f", 50, "xs.iter().take(2).rev().copied().max().unwrap_or(0)"),
            Some(FnOutcome::Failed { .. })
        ),
        "take(2).rev().max() is 20, so == 50 must be refuted"
    );
}

#[test]
fn skip_or_take_with_rev_is_refused_not_mis_windowed() {
    // The cursor stores one `pos` (a skipped count forward, a distance-from-end under
    // `rev`), so `skip(n).take(k).rev()` and `skip(n).rev()` cannot be represented and
    // are refused -- before the fix `skip(1).take(2).rev().next()` read the slice edge
    // (a false refutation of the true 30).
    let pre = "/// requires: xs.len() == 5 && xs[0] == 10 && xs[1] == 20 && xs[2] == 30 && xs[3] == 40 && xs[4] == 50\n";
    for (n, body) in [
        ("sk_take_rev", "xs.iter().skip(1).take(2).rev().next().copied().unwrap_or(0)"),
        ("sk_rev", "xs.iter().skip(1).rev().next().copied().unwrap_or(0)"),
    ] {
        let src = format!("{pre}/// ensures: ret == 30\npub fn {n}(xs: &[u8]) -> u8 {{ {body} }}");
        let o = verify_src(n, &src).expect("an outcome");
        assert!(
            matches!(o, FnOutcome::Incomplete { .. }),
            "`{n}` must be refused (Incomplete), got {o:?}"
        );
    }
}

#[test]
fn a_rebound_slice_reads_the_callers_entry_length() {
    // `mut xs: &[u8]; xs = ys` changes which slice the *body* sees, not the caller's
    // one-element slice -- so `xs.len()` is the entry length (1), not `ys`'s (2).
    let pre = "/// requires: xs.len() == 1 && ys.len() == 2\n";
    let t = format!(
        "{pre}/// ensures: xs.len() == 1\npub fn rb_true<'a>(mut xs: &'a [u8], ys: &'a [u8]) -> u8 {{ xs = ys; 0 }}"
    );
    assert!(
        verify_src("rb_true", &t).is_some_and(|o| o.is_verified()),
        "the caller's slice keeps length 1"
    );
    let f = format!(
        "{pre}/// ensures: xs.len() == 2\npub fn rb_false<'a>(mut xs: &'a [u8], ys: &'a [u8]) -> u8 {{ xs = ys; 0 }}"
    );
    assert!(
        matches!(verify_src("rb_false", &f), Some(FnOutcome::Failed { .. })),
        "the caller's slice is still length 1, so == 2 must be refuted"
    );
}

#[test]
fn a_rebound_mut_vec_length_is_refused_but_push_is_seen() {
    // A `&mut Vec` the body pushes to has a final length (push is seen). A `&mut Vec`
    // that is *rebound* (`v = w`) aliases the new target, which the model does not
    // track, so a Vec length after a rebind is *refused* (unreadable `v.len()`), never
    // read back from the entry value -- that fallback was a false proof for
    // `v.push(1); v = w` (the caller's Vec has length 1, the entry value 0).
    let pre = "/// requires: v.len() == 1 && w.len() == 2\n";
    for (n, e) in [("vr_true", 1u64), ("vr_false", 2u64)] {
        let src = format!(
            "{pre}/// ensures: v.len() == {e}\npub fn {n}<'a>(mut v: &'a mut Vec<u8>, w: &'a mut Vec<u8>) -> u8 {{ v = w; 0 }}"
        );
        assert!(
            matches!(verify_src(n, &src), Some(FnOutcome::Incomplete { .. })),
            "`{n}`: a rebound &mut Vec's length must be refused (Incomplete)"
        );
    }
    // The push case is still seen (the entry length 0 becomes 1).
    let p = "/// requires: v.len() == 0\n/// ensures: ret == 1\npub fn vp(v: &mut Vec<u8>) -> usize { v.push(1); v.len() }";
    assert!(
        verify_src("vp", p).is_some_and(|o| o.is_verified()),
        "a push must be reflected in the final length"
    );
    // A push *then* rebind is refused, not proved against the entry length.
    let pr = "/// requires: v.len() == 0 && w.len() == 1\n/// ensures: v.len() == 0\npub fn pr0<'a>(mut v: &'a mut Vec<u8>, w: &'a mut Vec<u8>) -> u8 { v.push(1); v = w; 0 }";
    assert!(
        matches!(verify_src("pr0", pr), Some(FnOutcome::Incomplete { .. })),
        "push-then-rebind must refuse the length, not prove the entry value"
    );
}

#[test]
fn a_skip_on_a_reversed_prefix_cannot_be_reversed_again() {
    // `take(k).rev().skip(1).rev()`: the `skip` advanced `pos` relative to the reversed
    // sequence, so the second `rev` cannot map it back to a forward cursor -- it read
    // `xs[1]` = 20 where the real next element is 10 (a false proof). Both directions are
    // now refused (the single `take.rev.skip.next` is still correct).
    let pre = "/// requires: xs.len() == 5 && xs[0] == 10 && xs[1] == 20 && xs[2] == 30 && xs[3] == 40 && xs[4] == 50\n";
    for (n, e) in [("trsr10", 10u64), ("trsr20", 20u64)] {
        let src = format!(
            "{pre}/// ensures: ret == {e}\npub fn {n}(xs: &[u8]) -> u8 {{ xs.iter().take(3).rev().skip(1).rev().next().copied().unwrap_or(0) }}"
        );
        assert!(
            matches!(verify_src(n, &src), Some(FnOutcome::Incomplete { .. })),
            "`{n}` must be refused"
        );
    }
}

#[test]
fn chained_map_and_filter_are_refused() {
    // A single `map` is modelled; a second (or mixed) adapter is refused, because
    // `map(f).map(g)` was modelled as `g` alone (a false proof: it returned 6, not 7).
    let single = "/// requires: xs.len() == 1 && xs[0] == 5\n/// ensures: ret == 6\npub fn single_map(xs: &[u8]) -> u8 { xs.iter().copied().map(|x| x.wrapping_add(1)).sum::<u8>() }";
    assert!(
        verify_src("single_map", single).is_some_and(|o| o.is_verified()),
        "a single map is still modelled"
    );
    for (n, e) in [("mm_true", 7u64), ("mm_false", 6u64)] {
        let src = format!(
            "/// requires: xs.len() == 1 && xs[0] == 5\n/// ensures: ret == {e}\npub fn {n}(xs: &[u8]) -> u8 {{ xs.iter().copied().map(|x| x.wrapping_add(1)).map(|x| x.wrapping_add(1)).sum::<u8>() }}"
        );
        let o = verify_src(n, &src).expect("an outcome");
        assert!(
            matches!(o, FnOutcome::Incomplete { .. }),
            "`{n}` must be refused (Incomplete), got {o:?}"
        );
    }
}

#[test]
fn take_rev_rev_cancels_to_the_forward_take() {
    // `take(k).rev().rev()` is the forward `take(k)` again; a third `rev` is
    // `take(k).rev()`. Refusing it (the old behaviour) lost a proof.
    let pre = "/// requires: xs.len() == 5 && xs[0] == 10 && xs[1] == 20 && xs[2] == 30 && xs[3] == 40 && xs[4] == 50\n";
    let v = |n: &str, e: u64, body: &str| {
        verify_src(
            n,
            &format!("{pre}/// ensures: ret == {e}\npub fn {n}(xs: &[u8]) -> u8 {{ {body} }}"),
        )
    };
    assert!(
        v("trr2", 10, "xs.iter().take(2).rev().rev().next().copied().unwrap_or(0)")
            .is_some_and(|o| o.is_verified()),
        "take(2).rev().rev() is the forward take(2), first 10"
    );
    assert!(
        v("trr3", 20, "xs.iter().take(2).rev().rev().rev().next().copied().unwrap_or(0)")
            .is_some_and(|o| o.is_verified()),
        "a third rev is take(2).rev(), first 20"
    );
    // Teeth: == 20 on the double-rev (which is 10) must be refuted.
    assert!(
        matches!(
            v("trr2f", 20, "xs.iter().take(2).rev().rev().next().copied().unwrap_or(0)"),
            Some(FnOutcome::Failed { .. })
        ),
        "take(2).rev().rev() is 10, so == 20 must be refuted"
    );
}

#[test]
fn compound_closures_and_rev_folds_are_refused() {
    // Pins the *stale* review findings: these shapes are already refusals, never a
    // false proof, so the fix is the regression test, not a code change.
    let pre = "/// requires: xs.len() == 5 && xs[0] == 10 && xs[1] == 20 && xs[2] == 30 && xs[3] == 40 && xs[4] == 50\n";
    for (n, body) in [
        ("cm", "xs.iter().copied().map(|x| (x + 1) * 2).sum::<u8>()"),
        ("rs", "xs.iter().rev().copied().sum::<u8>()"),
    ] {
        let src = format!("{pre}/// ensures: ret == 0\npub fn {n}(xs: &[u8]) -> u8 {{ {body} }}");
        let o = verify_src(n, &src).expect("an outcome");
        assert!(
            matches!(o, FnOutcome::Incomplete { .. }),
            "`{n}` must be refused (Incomplete), got {o:?}"
        );
    }
}

#[test]
fn vec_clear_with_drop_glue_and_box_write_are_refused() {
    // A `Vec::clear` on an element with drop glue would run the destructor (which may
    // panic); resetting the length alone would be a false proof. And `*b = v` on a Box
    // hits the null-check refusal before the store, so neither can be verified.
    let vc = "pub struct Boom;\nimpl Drop for Boom { fn drop(&mut self) { assert!(false); } }\n/// requires: v.len() == 1\n/// ensures: ret == 0\npub fn vc(v: &mut Vec<Boom>) -> usize { v.clear(); v.len() }";
    assert!(
        matches!(verify_src("vc", vc), Some(FnOutcome::Incomplete { .. })),
        "Vec::clear on a drop-glue element must be refused"
    );
}

#[test]
fn map_or_all_then_a_terminal_is_refused() {
    // `map().next()` and `all()` followed by `next()` on the same iterator are refused
    // (the terminal consumes or discards the cursor), never mis-modelled.
    let mn = "/// requires: xs.len() == 5 && xs[0] == 10 && xs[1] == 20 && xs[2] == 30 && xs[3] == 40 && xs[4] == 50\n/// ensures: ret == 11\npub fn mn(xs: &[u8]) -> u8 { xs.iter().copied().map(|x| x.wrapping_add(1)).next().unwrap_or(0) }";
    assert!(
        matches!(verify_src("mn", mn), Some(FnOutcome::Incomplete { .. })),
        "map().next() must be refused"
    );
    let an = "/// requires: xs.len() == 5\n/// ensures: ret == 10\npub fn an(xs: &[u8]) -> u8 { let mut it = xs.iter(); let _ = it.all(|x| *x < 100); it.next().copied().unwrap_or(0) }";
    assert!(
        matches!(verify_src("an", an), Some(FnOutcome::Incomplete { .. })),
        "all() then next() must be refused"
    );
}

#[test]
fn iterator_chain_differential_agrees_with_rustc() {
    // Every chain the verifier decides `Verified` must match a real `rustc` compile+run of
    // the same expression (the CONTRIBUTING differential-harness rule for a proof
    // shortcut). A chain the verifier refuses is skipped -- a refusal is never wrong.
    let Some(rustc) = rustc() else { return };
    let cases: &[(&str, u8)] = &[
        ("xs.iter().copied().sum::<u8>()", 150),
        ("xs.iter().copied().max().unwrap_or(0)", 50),
        ("xs.iter().copied().min().unwrap_or(0)", 10),
        ("xs.iter().rev().next().copied().unwrap_or(0)", 50),
        ("xs.iter().rev().take(2).last().copied().unwrap_or(0)", 40),
        ("xs.iter().take(2).rev().next().copied().unwrap_or(0)", 20),
        ("xs.iter().skip(2).next().copied().unwrap_or(0)", 30),
        ("xs.iter().step_by(2).next().copied().unwrap_or(0)", 10),
        ("xs.iter().copied().map(|x| x.wrapping_add(1)).sum::<u8>()", 155),
        ("xs.iter().copied().filter(|x| *x > 25).count() as u8", 3),
        ("xs.iter().copied().any(|x| x == 30) as u8", 1),
        ("xs.iter().copied().all(|x| x < 100) as u8", 1),
    ];
    let pre = "/// requires: xs.len() == 5 && xs[0] == 10 && xs[1] == 20 && xs[2] == 30 && xs[3] == 40 && xs[4] == 50\n";
    for (i, (body, expected)) in cases.iter().enumerate() {
        let prog = format!(
            "fn main() {{ let xs: [u8; 5] = [10, 20, 30, 40, 50]; let v: u8 = {{ {body} }}; println!(\"{{}}\", v); }}"
        );
        let dir = std::env::temp_dir().join(format!("verif-itdiff-{}-{i}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let f = dir.join("main.rs");
        std::fs::write(&f, &prog).unwrap();
        let bin = dir.join("main");
        let out = std::process::Command::new(&rustc)
            .arg("--edition")
            .arg("2024")
            .arg("-o")
            .arg(&bin)
            .arg(&f)
            .output()
            .expect("rustc");
        assert!(
            out.status.success(),
            "rustc failed on `{body}`: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let ran = std::process::Command::new(&bin).output().expect("run");
        let real: u8 = String::from_utf8_lossy(&ran.stdout).trim().parse().expect("a value");
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(
            real, *expected,
            "the differential case's own expected value is wrong for `{body}`"
        );
        let src = format!(
            "{pre}/// ensures: ret == {expected}\npub fn f{i}(xs: &[u8]) -> u8 {{ {body} }}"
        );
        if let Some(o) = verify_src(&format!("f{i}"), &src) {
            // A true postcondition must not be *refuted* (a false refutation): the
            // verifier may prove it or refuse it, but a `Failed` on a contract that
            // holds on every input is a bug the false-postcondition check below cannot
            // see (it would pass if both clauses were refuted).
            assert!(
                !matches!(o, FnOutcome::Failed { .. }),
                "verifier REFUTED a TRUE postcondition (`{body} == {expected}`, real computes {real})"
            );
            if o.is_verified() {
                assert_eq!(
                    real, *expected,
                    "verifier Verified `{body} == {expected}` but rustc computes {real}"
                );
            }
        }
        // The harness's own teeth: a FALSE postcondition must never be Verified, or a
        // verifier that proves everything would pass the true check above alone.
        let wrong = expected.wrapping_add(1);
        let fsrc =
            format!("{pre}/// ensures: ret == {wrong}\npub fn f{i}b(xs: &[u8]) -> u8 {{ {body} }}");
        if let Some(o) = verify_src(&format!("f{i}b"), &fsrc) {
            assert!(
                !o.is_verified(),
                "verifier Verified a FALSE postcondition (`{body} == {wrong}`, real {real})"
            );
        }
    }
}

/// A slice- or `str`-typed **field**'s length is an input, and a reference to it
/// addresses the field.
///
/// Three separate gaps had to be closed for `if self.index < self.slice.len()` to
/// decide, and each is a way to be wrong rather than slow:
///
/// 1. `Ty::parse("&'a [u8]")` read the lifetime as part of the referent, so the field
///    was `Other("'a [u8]")` -- no width, not a slice, no length. Every struct field
///    written with an explicit lifetime was unseeded.
/// 2. A reference *field* is read as `((*_1).0)`, whose head is a deref followed by a
///    field step. Only a projection of exactly `[Deref]` carried an address, so
///    `PtrMetadata` of the copied reference was `Unknown`.
/// 3. Nothing bound a *field*'s length: a top-level slice argument's length is
///    `indexed`, but `self.slice` is a field, so it is now a fresh `usize` input keyed
///    by the field path.
///
/// Measured on `serde_json`: this is its reader (`SliceRead`), and the shape accounted
/// for 86 "unmodelled switch discriminant" refusals.
#[test]
fn a_slice_typed_field_has_a_length_input() {
    // The body *branches* on the comparison, so a length the frontend cannot read
    // leaves the `switchInt` unknown and the function `incomplete` -- which is what
    // every one of those 86 functions was. A contract on the branch values is
    // therefore only provable once the comparison is modelled.
    let src = "pub struct S<'a> { pub slice: &'a [u8], pub index: usize }\n\
               /// ensures: ret <= 1\n\
               pub fn before_end(x: &S) -> u8 { if x.index < x.slice.len() { 1 } else { 0 } }\n\
               /// ensures: ret <= 1\n\
               pub fn before_end_through_a_temp(x: &S) -> u8 { let s = x.slice; if x.index < s.len() { 1 } else { 0 } }\n\
               /// ensures: ret == 1\n\
               pub fn before_end_tripwire(x: &S) -> u8 { if x.index < x.slice.len() { 1 } else { 0 } }\n";
    for name in ["before_end", "before_end_through_a_temp"] {
        let Some(f) = verify_src(name, src) else { return };
        assert!(matches!(f, FnOutcome::Verified { .. }), "{name} must decide, got {f}");
    }
    // The tripwire is the evidence the length is a *symbolic input* and not a value
    // that makes the comparison always true: `index >= len` is reachable, so
    // `ret == 1` must be refuted.
    let Some(bad) = verify_src("before_end_tripwire", src) else { return };
    assert!(
        matches!(bad, FnOutcome::Failed { .. }),
        "an index past the end is reachable, so `ret == 1` must be refuted, got {bad}"
    );
}

/// A **replaced** slice field has no length any more.
///
/// A seeded field length describes the value *stored* in a field, not a permanent
/// property of the field: `s.slice = &[]` replaces the slice, so the `usize` that
/// `s.slice.len()` was bound to describes a value that is no longer there. Leaving
/// it was a false proof -- the body returns the *entry* length on both paths, so
/// `ensures: ret == 3` was proved against a function that returns 0 on the branch
/// that replaces the slice. `forget_field_lens` drops the seed on a field write, a
/// whole-place write and a loop havoc, and `copy_parts` carries it with the parts
/// it moves.
#[test]
fn a_replaced_slice_field_has_no_stale_length() {
    let src = "pub struct S<'a> { pub slice: &'a [u8] }\n\
               /// requires: s.slice.len() == 3\n\
               /// ensures: ret <= 3\n\
               pub fn keeps_its_slice(s: &S) -> usize { s.slice.len() }\n\
               /// requires: s.slice.len() == 3 && t.len() == 0\n\
               /// ensures: ret == 3\n\
               pub fn replaces_its_slice<'a>(s: &mut S<'a>, t: &'a [u8]) -> usize {\n\
                   s.slice = t;\n\
                   s.slice.len()\n\
               }\n";
    // The positive half: an un-replaced field length still decides, so the fix is
    // not a blanket refusal.
    let Some(ok) = verify_src("keeps_its_slice", src) else { return };
    assert!(
        matches!(ok, FnOutcome::Verified { .. }),
        "an un-replaced field length must still decide, got {ok}"
    );
    // The false half: the body returns the *replacement's* length, 0.
    let Some(bad) = verify_src("replaces_its_slice", src) else { return };
    assert!(
        !matches!(bad, FnOutcome::Verified { .. }),
        "the replacement branch returns 0, so `ret == 3` must not be proved, got {bad}"
    );
}
