//! Invariants, measures, unwinding bounds, and what a loop head must forget.

use crate::support::{
    SPEC, outcome, pick, told_apart, verify_all_src, verify_realistic, verify_src,
};
use verif::mir::verify::FnOutcome;

/// A `variant:` measure turns partial correctness into total correctness.
///
/// Without a measure a loop is only proved for *partial* correctness: a divergent
/// loop verifies, because nothing says the header is ever left. With one, the back
/// edge also proves `I && guard => V' < V`, and on a fixed bit width a strictly
/// decreasing sequence cannot be infinite -- so the loop must stop.
///
/// The negative twins are the point. `a_loop_that_cannot_terminate_fails` is the
/// soundness check: before the measure existed the divergent loop *verified*, and
/// the whole reason to add the feature is that this must not happen.
#[test]
fn a_variant_measure_proves_loop_termination() {
    // A real countdown loop: the measure decreases every iteration, so the
    // termination obligation is discharged. `u8`/`u16` are used because the
    // bit-blasted query for a 32-bit measure is larger than the engine's diagram
    // budget -- that is a refusal, not a failure, and it is the same budget that
    // bounds every other wide query.
    let ok = verify_src(
        "f",
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    invariant: i <= n,\n    variant: n - i,\n    ensures: ret == n,\n}\npub fn f(n: u8) -> u8 { let mut i = 0u8; while i < n { i += 1; } i }\n",
    );
    let Some(o) = ok else { return };
    assert!(o.is_verified(), "a decreasing measure must prove termination; got: {o}");
}

/// A loop whose body never advances the measure is *not* proved, and the failure
/// names the termination obligation rather than a postcondition.
///
/// This is the case the feature exists for. `while i < 5 { i += 0 }` never leaves
/// the loop, so a tool that reports it `Verified` is certifying a function that
/// does not return. Before `variant:` the loop had no termination obligation at
/// all and came back `Verified`; now the measure `i` is proved not to decrease and
/// the function fails.
#[test]
fn a_loop_that_cannot_terminate_fails() {
    let div = verify_src(
        "f",
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    invariant: i >= 0,\n    variant: i,\n    ensures: ret == 0,\n}\npub fn f(n: u32) -> u32 { let _ = n; let mut i = 0u32; while i < 5 { i += 0; } i }\n",
    );
    let Some(o) = div else { return };
    assert!(!o.is_verified(), "a divergent loop must not verify; got: {o}");
    match &o {
        FnOutcome::Failed { kind, .. } => {
            assert!(kind.contains("variant"), "the failure names termination; got: {kind}")
        }
        other => panic!("expected a termination failure, got: {other}"),
    }
}

/// A measure that moves the wrong way fails, so the obligation is a real proof
/// and not a restatement of the invariant.
#[test]
fn a_measure_that_increases_fails() {
    let wrong = verify_src(
        "f",
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    invariant: i <= n,\n    variant: i,\n    ensures: ret == n,\n}\npub fn f(n: u8) -> u8 { let mut i = 0u8; while i < n { i += 1; } i }\n",
    );
    let Some(o) = wrong else { return };
    assert!(!o.is_verified(), "an increasing measure must fail; got: {o}");
}

/// Without a measure the loop is still checked, for partial correctness: the
/// invariant and the postcondition are proved exactly as before, and no
/// termination claim is made. Adding the feature must not make the measure
/// mandatory.
#[test]
fn a_loop_without_a_measure_is_still_verified_for_partial_correctness() {
    let partial = verify_src(
        "f",
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    invariant: i <= n,\n    ensures: ret == n,\n}\npub fn f(n: u8) -> u8 { let mut i = 0u8; while i < n { i += 1; } i }\n",
    );
    let Some(o) = partial else { return };
    assert!(o.is_verified(), "partial correctness must still be proved; got: {o}");
}

/// A measure with no invariant has no loop to attach to, so it is refused rather
/// than ignored -- an ignored measure would report partial correctness as if it
/// were total.
#[test]
fn a_measure_without_an_invariant_is_refused() {
    let orphan = verify_src(
        "f",
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    variant: n,\n    ensures: ret == 5,\n}\npub fn f(n: u32) -> u32 { let _ = n; 5 }\n",
    );
    let Some(o) = orphan else { return };
    assert!(!o.is_verified(), "an orphan measure must not verify; got: {o}");
    assert!(matches!(o, FnOutcome::Skipped { .. }), "expected a refusal; got: {o}");
}

/// A loop with no invariant is unwound up to `unwind:`, and the clause raises the
/// bound so a loop whose trip count exceeds the default still decides.
///
/// `twelve_times` runs twelve iterations, more than `DEFAULT_UNWIND` (9), and what it computes
/// follows from no invariant that could be guessed, so the default refuses it. With `unwind: 20` the walk reaches the exit edge and the
/// postcondition is proved. This is the C4 exit criterion's bounded-unrolling
/// half: the bound is *declared* and governs the loop.
#[test]
fn an_unwind_clause_raises_the_unwinding_bound() {
    let default = verify_src(
        "twelve_times",
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: true,\n    ensures: ret == 531441,\n}\npub fn twelve_times() -> u32 { let (mut i, mut x) = (0u8, 1u32); while i < 12 { i += 1; x *= 3; } x }\n",
    );
    let Some(o) = default else { return };
    assert!(
        !o.is_verified(),
        "twelve iterations exceed the default bound, so it must not verify; got: {o}"
    );
    match &o {
        FnOutcome::Incomplete { reasons, .. } => assert!(
            reasons.iter().any(|r| r.why.contains("unwound past")),
            "the cutoff must name the unwinding bound; got: {reasons:?}"
        ),
        other => panic!("expected an unwinding cutoff, got: {other}"),
    }

    let raised = verify_src(
        "twelve_times",
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: true,\n    unwind: 20,\n    ensures: ret == 531441,\n}\npub fn twelve_times() -> u32 { let (mut i, mut x) = (0u8, 1u32); while i < 12 { i += 1; x *= 3; } x }\n",
    );
    let Some(o) = raised else { return };
    assert!(o.is_verified(), "an explicit larger bound must decide the loop; got: {o}");
}

/// The bound is an *unwinding assertion*: too small a bound must not decide the
/// function by accident. `unwind: 3` on a loop that runs five iterations cannot
/// reach the exit edge, so the bound is *refuted* -- a failure, not an
/// incompleteness.
///
/// This is the Kani-style discipline the review asked for (C4(b)): a bound can
/// never cut off a path *silently*, and a too-small bound fails the unwinding
/// check rather than being reported as "could not decide". A bound that were only
/// an incompleteness could be read as "no counterexample found", which is exactly
/// the weaker proof the clause exists to prevent.
#[test]
fn an_unwind_bound_too_small_for_the_loop_is_refuted() {
    let small = verify_src(
        "count_five_unwind3",
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: true,\n    unwind: 3,\n    ensures: ret == 5,\n}\npub fn count_five_unwind3() -> u8 { let mut i = 0u8; while i < 5 { i += 1; } i }\n",
    );
    let Some(o) = small else { return };
    assert!(!o.is_verified(), "a bound below the trip count must not verify; got: {o}");
    match &o {
        FnOutcome::Failed { kind, .. } => assert!(
            kind.contains("unwind: 3"),
            "the failure must name the declared bound; got: {kind}"
        ),
        other => panic!("expected an unwinding-assertion failure, got: {other}"),
    }
}

/// A postcondition that is false is still refuted under a raised bound, so the
/// clause widens *coverage* and not the proof.
#[test]
fn an_unwind_clause_does_not_turn_a_false_postcondition_true() {
    let bad = verify_src(
        "count_twelve_bad",
        "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    requires: true,\n    unwind: 20,\n    ensures: ret == 11,\n}\npub fn count_twelve_bad() -> u8 { let mut i = 0u8; while i < 12 { i += 1; } i }\n",
    );
    let Some(o) = bad else { return };
    assert!(!o.is_verified(), "a false postcondition must not verify; got: {o}");
    match &o {
        FnOutcome::Failed { kind, .. } => {
            assert!(kind.contains("postcondition"), "the failure is the postcondition; got: {kind}")
        }
        other => panic!("expected a postcondition failure, got: {other}"),
    }
}

/// C4's exit criterion, exactly: `max_of` verified with `unwind: 5`, and refuted
/// with `unwind: 3` by the unwinding check.
///
/// `max_of` is a four-iteration loop over a `[u8; 4]` with a branch inside, so it
/// explores 199 paths -- above the default 64-path budget. `unwind: 5` both raises
/// the loop bound and grows the path budget to match (see [`exec::path_budget`]),
/// so the loop decides. `unwind: 3` cannot reach the exit edge, and because the
/// bound is *declared* that is the unwinding assertion failing, not an
/// incompleteness.
#[test]
fn max_of_verifies_with_a_sufficient_unwind_bound_and_fails_with_a_small_one() {
    const BODY: &str = "pub fn max_of(a: [u8; 4]) -> u8 { let mut m = 0; let mut i = 0; \
                        while i < 4 { if a[i] > m { m = a[i]; } i += 1; } m }\n";
    const ENSURES: &str = "/// ensures: ret >= a[0] && ret >= a[1] && ret >= a[2] && ret >= a[3]\n";

    let ok = verify_src("max_of", &format!("/// requires: true\n/// unwind: 5\n{ENSURES}{BODY}"));
    let Some(o) = ok else { return };
    assert!(o.is_verified(), "`max_of` under `unwind: 5` must verify; got: {o}");

    let small = verify_src(
        "max_of_small",
        &format!("/// requires: true\n/// unwind: 3\n{ENSURES}{BODY}")
            .replace("max_of", "max_of_small"),
    );
    let Some(o) = small else { return };
    assert!(!o.is_verified(), "`max_of` under `unwind: 3` must not verify; got: {o}");
    match &o {
        FnOutcome::Failed { kind, .. } => assert!(
            kind.contains("unwind: 3"),
            "the small-bound failure is the unwinding check; got: {kind}"
        ),
        other => panic!("expected an unwinding-assertion failure, got: {other}"),
    }
}

/// The loop cut havocs what the loop writes *through*, not what it names.
///
/// A `for` loop advances its `RangeInclusive` through `&mut` and the range is a
/// widthless aggregate, so the loop header must havoc both the referent of the
/// reference and the aggregate's parts. When it havoced neither, the header state
/// kept the entry-time iterator value, the exit guard folded to `false`, the exit
/// edge was pruned as unsatisfiable, and the postcondition was never checked -- a
/// `for` loop whose postcondition was false came back `Verified`.
///
/// The two corpus pairs pin both directions: the true contract verifies and the
/// false twin is refuted. The false twin is also covered by the corpus-wide
/// `no_cannot_prove_entry_is_ever_verified` sweep; this test adds the *positive*
/// half, so a fix that refused every loop invariant would fail here.
#[test]
fn a_loop_havocs_what_it_writes_through() {
    let names = [
        "for_loop_invariant_holds",
        "for_loop_invariant_cannot_prove_this",
        "while_writes_through_ref_holds",
        "while_writes_through_ref_cannot_prove_this",
        "ref_arg_written_in_a_loop_holds",
        "ref_arg_written_in_a_loop_cannot_prove_this",
        "call_writes_through_in_a_loop_holds",
        "call_writes_through_in_a_loop_cannot_prove_this",
    ];
    let Some(report) = verify_realistic(&names) else { return };
    let outcome = |name: &str| {
        report
            .outcomes
            .iter()
            .find(|(n, _)| n == name)
            .unwrap_or_else(|| panic!("`{name}` must be in the report"))
            .1
            .clone()
    };
    for holds in [
        "for_loop_invariant_holds",
        "while_writes_through_ref_holds",
        "ref_arg_written_in_a_loop_holds",
        "call_writes_through_in_a_loop_holds",
    ] {
        assert!(
            outcome(holds).is_verified(),
            "`{holds}` establishes its postcondition and must verify, got: {}",
            outcome(holds)
        );
    }
    for twin in [
        "for_loop_invariant_cannot_prove_this",
        "while_writes_through_ref_cannot_prove_this",
        "ref_arg_written_in_a_loop_cannot_prove_this",
        "call_writes_through_in_a_loop_cannot_prove_this",
    ] {
        match outcome(twin) {
            FnOutcome::Failed { kind, .. } => assert!(
                kind.contains("postcondition") || kind.contains("invariant"),
                "`{twin}` must fail on its own claim, got `{kind}`"
            ),
            other => panic!(
                "`{twin}` claims a false postcondition and must be refuted; a header \
                 that is not havoced proves it, got: {other}"
            ),
        }
    }
}

/// A loop counter's arithmetic in an invariant is a *variable*'s arithmetic, not
/// a written constant expression.
///
/// The invariant is evaluated in the loop-head state, where the counter is bound
/// to the value it holds on entry (`0`). `i - 1` then has two constant operands,
/// and the fold read it as the *written* `0 - 1` and refused it as an unsigned
/// underflow -- even though Rust never range-checks a variable's arithmetic as a
/// constant expression. The refusal was a lost proof, not a false one, but it made
/// the commonest accumulator invariant unreadable. The written form is still
/// refused, and that negative control is what keeps the fix from dropping the
/// rustc-mirroring check.
#[test]
fn a_counter_arithmetic_in_an_invariant_is_not_a_written_constant() {
    let Some(report) = verify_realistic(&[
        "an_invariant_subtracts_from_a_counter",
        "an_invariant_subtracts_from_a_counter_cannot_prove_this",
        "an_invariant_written_underflow_is_refused",
    ]) else {
        return;
    };

    let o = outcome(&report, "an_invariant_subtracts_from_a_counter");
    assert!(
        o.is_verified(),
        "a counter's `i - 1` is a variable's arithmetic and must be read; got: {o}"
    );

    // The false twin proves the shape is *decided*, not discharged vacuously.
    let o = outcome(&report, "an_invariant_subtracts_from_a_counter_cannot_prove_this");
    assert!(
        matches!(o, FnOutcome::Failed { .. }),
        "the false twin must be refuted, not proved; got: {o}"
    );

    // The *written* `0 - 1` is still a rustc const-eval error, so it is refused.
    let o = outcome(&report, "an_invariant_written_underflow_is_refused");
    assert!(
        matches!(o, FnOutcome::Skipped { .. } | FnOutcome::Incomplete { .. }),
        "the written `0 - 1` must still be refused, not decided; got: {o}"
    );
}

/// Nobody has to write that a raw pointer stays between the first and the last element.
#[test]
fn a_pointer_that_a_loop_moves_stays_where_it_may_be() {
    told_apart(
        r#"
spec! { ensures: true }
pub fn up(v: &[u8]) -> u64 { unsafe {
    let mut p = v.as_ptr();
    let end = p.add(v.len());
    let mut s = 0u64;
    while p < end { s = s.wrapping_add(*p as u64); p = p.add(1); }
    s
} }
spec! { ensures: true }
pub fn until(v: &[u8]) -> u64 { unsafe {
    let mut p = v.as_ptr();
    let end = p.add(v.len());
    let mut s = 0u64;
    while p != end { s = s.wrapping_add(*p as u64); p = p.add(1); }
    s
} }
spec! { ensures: true }
pub fn down(v: &[u16]) -> u64 { unsafe {
    let start = v.as_ptr();
    let mut p = start.add(v.len());
    let mut s = 0u64;
    while p > start { p = p.sub(1); s = s.wrapping_add(*p as u64); }
    s
} }
spec! { ensures: true }
pub fn in_words(v: &[u8]) -> u32 { unsafe {
    let mut p = v.as_ptr();
    let end = p.add(v.len());
    let mut s = 0u32;
    while end.offset_from(p) >= 4 { s ^= p.cast::<u32>().read_unaligned(); p = p.add(4); }
    s
} }
spec! { requires: valid(x, n) && valid(y, n), ensures: true }
pub unsafe fn equal(mut x: *const u8, mut y: *const u8, mut n: usize) -> bool { unsafe {
    while n >= 4 {
        if x.cast::<u32>().read_unaligned() != y.cast::<u32>().read_unaligned() { return false; }
        x = x.add(4);
        y = y.add(4);
        n -= 4;
    }
    n == 0 || *x.add(n - 1) == *y.add(n - 1)
} }

spec! { ensures: true }
pub fn up_cannot_prove_this(v: &[u8]) -> u64 { unsafe {
    let mut p = v.as_ptr();
    let end = p.add(v.len());
    let mut s = 0u64;
    while p <= end { s = s.wrapping_add(*p as u64); p = p.add(1); }
    s
} }
spec! { ensures: true }
pub fn by_two_cannot_prove_this(v: &[u8]) -> u64 { unsafe {
    let mut p = v.as_ptr();
    let end = p.add(v.len());
    let mut s = 0u64;
    while p < end { s = s.wrapping_add(*p as u64); p = p.add(2); }
    s
} }
spec! { ensures: true }
pub fn in_words_cannot_prove_this(v: &[u8]) -> u32 { unsafe {
    let mut p = v.as_ptr();
    let end = p.add(v.len());
    let mut s = 0u32;
    while end.offset_from(p) >= 3 { s ^= p.cast::<u32>().read_unaligned(); p = p.add(3); }
    s
} }
spec! { requires: valid(x, n) && valid(y, m), ensures: true }
pub unsafe fn equal_cannot_prove_this(mut x: *const u8, mut y: *const u8, n: usize, mut m: usize) -> bool {
    unsafe {
        while m > 0 {
            if *x != *y { return false; }
            x = x.add(1);
            y = y.add(1);
            m -= 1;
        }
    }
    true
}
"#,
    );
}

#[test]
fn what_one_number_gets_another_one_can_lose() {
    told_apart(
        r#"
spec! { ensures: ret == n }
pub fn moved(n: u32) -> u32 {
    let (mut done, mut left) = (0u32, n);
    while left > 0 { left -= 1; done += 1; }
    done
}
spec! { ensures: ret <= n }
pub fn moved_in_part(n: u32) -> u32 {
    let (mut done, mut left) = (0u32, n);
    while left > 0 { left -= 1; if left % 2 == 0 { done += 1; } }
    done
}

spec! { ensures: ret != 5 }
pub fn moved_cannot_prove_this(n: u32) -> u32 {
    let (mut done, mut left) = (0u32, n);
    while left > 0 { left -= 1; done += 1; }
    done
}
spec! { ensures: ret == n }
pub fn moved_in_part_cannot_prove_this(n: u32) -> u32 {
    let (mut done, mut left) = (0u32, n);
    while left > 0 { left -= 1; if left % 2 == 0 { done += 1; } }
    done
}
"#,
    );
}

/// The place of something that a loop came across stays below the one that it is at, whether it
/// is kept in a number, in a smaller one, or in an option.
#[test]
fn a_place_that_a_loop_remembers_is_in_the_slice() {
    told_apart(
        r#"
spec! { requires: !s.is_empty(), ensures: ret < s.len() }
pub fn largest(s: &[u8]) -> usize {
    let mut m = 0;
    for i in 0..s.len() { if s[i] > s[m] { m = i; } }
    m
}
spec! { ensures: ret < s.len() }
pub fn largest_cannot_prove_this(s: &[u8]) -> usize {
    let mut m = 0;
    for i in 0..s.len() { if s[i] > s[m] { m = i; } }
    m
}

spec! { ensures: ret.0 != ret.1 }
pub fn two(s: &[u8]) -> (u8, u8) {
    let (mut m, mut n) = (0, 1);
    for (i, &b) in s.iter().enumerate().take(255).skip(2) {
        if b < 7 { n = m; m = u8::try_from(i).unwrap(); } else if b < 9 { n = i as u8; }
    }
    (m, n)
}
spec! { ensures: ret.0 != ret.1 }
pub fn two_cannot_prove_this(s: &[u8]) -> (u8, u8) {
    let (mut m, mut n) = (0, 1);
    for (i, &b) in s.iter().enumerate().take(255) {
        if b < 7 { n = m; m = u8::try_from(i).unwrap(); } else if b < 9 { n = i as u8; }
    }
    (m, n)
}

spec! { ensures: ret.is_none_or(|i| i < s.len()) }
pub fn last(s: &[u8], x: u8) -> Option<usize> {
    let mut r = None;
    for (i, &b) in s.iter().enumerate() { if b == x { r = Some(i); } }
    r
}
spec! { ensures: ret.is_none_or(|i| i > 0) }
pub fn last_cannot_prove_this(s: &[u8], x: u8) -> Option<usize> {
    let mut r = None;
    for (i, &b) in s.iter().enumerate() { if b == x { r = Some(i); } }
    r
}

spec! { ensures: ret.is_none_or(|i| i > 0 && i <= s.len()) }
pub fn behind(s: &[u8]) -> Option<usize> {
    let mut r = None;
    for i in 0..s.len() { if s[i] == b'.' { r = Some(i + 1); } }
    r
}
spec! { ensures: ret.is_none_or(|i| i < s.len()) }
pub fn behind_cannot_prove_this(s: &[u8]) -> Option<usize> {
    let mut r = None;
    for i in 0..s.len() { if s[i] == b'.' { r = Some(i + 1); } }
    r
}

spec! { ensures: ret.len() <= s.len() }
pub fn word(s: &[u8]) -> &[u8] {
    let mut best: Option<(usize, usize)> = None;
    let mut from = 0;
    for i in 0..s.len() {
        if s[i] == b' ' {
            if best.is_none_or(|(a, b)| i - from > b - a) { best = Some((from, i)); }
            from = i + 1;
        }
    }
    match best { Some((a, b)) => &s[a..b], None => s }
}
spec! { ensures: ret.len() <= s.len() }
pub fn word_cannot_prove_this(s: &[u8]) -> &[u8] {
    let mut best: Option<(usize, usize)> = None;
    let mut from = 0;
    for i in 0..s.len() {
        if s[i] == b' ' { best = Some((from + 1, i)); from = i + 1; }
    }
    match best { Some((a, b)) => &s[a..b], None => s }
}
"#,
    );
}

/// The numbers of a checksum are guessed about as those of any other loop, and nothing is true of
/// them. To find that out takes little, also in a loop inside of two others that each go round
/// until they are settled.
#[test]
fn a_guess_that_is_hard_is_given_up() {
    told_apart(
        r#"
const POLY: u32 = 0xedb8_8320;
const fn multiply(a: u32, mut b: u32) -> u32 {
    let mut p = 0u32;
    let mut i = 0;
    while i < 32 {
        p ^= b & ((a >> (31 - i)) & 1).wrapping_neg();
        b = (b >> 1) ^ ((b & 1).wrapping_neg() & POLY);
        i += 1;
    }
    p
}
const fn x8n(len: u64) -> u32 {
    let mut p = 0x8000_0000;
    let mut square = 0x0080_0000;
    let mut n = len;
    while n != 0 {
        if n & 1 != 0 { p = multiply(square, p); }
        square = multiply(square, square);
        n >>= 1;
    }
    p
}
spec! { ensures: true }
pub fn table(len: u64) -> [[u32; 256]; 4] {
    let x = x8n(len);
    let mut table = [[0u32; 256]; 4];
    let mut k = 0;
    while k < 4 {
        let mut v = 0;
        while v < 256 {
            table[k][v ^ 255] = multiply(x, (v as u32) << (8 * k));
            v += 1;
        }
        k += 1;
    }
    table
}
spec! { ensures: true }
pub fn table_cannot_prove_this(len: u64) -> [[u32; 256]; 4] {
    let x = len as u32;
    let mut table = [[0u32; 256]; 4];
    let mut k = 0;
    while k < 4 {
        let mut v = 0;
        while v < 256 {
            let entry = &mut table[k][v ^ 256];
            *entry = multiply(x, (v as u32) << (8 * k));
            v += 1;
        }
        k += 1;
    }
    table
}
"#,
    );
}

/// An index that goes by two is even, so what is behind it is there when the length is even as
/// well. The same is so of any other step, of a slice that gets shorter, and of a raw pointer
/// that goes from one word to the next: each is as aligned as the first.
#[test]
fn a_number_that_goes_by_a_step_stays_in_it() {
    told_apart(
        r#"
spec! { requires: s.len() % 2 == 0, ensures: ret <= s.len() }
pub fn pairs(s: &[u8]) -> usize {
    let (mut i, mut n) = (0, 0);
    while i < s.len() { if s[i] == s[i + 1] { n += 1; } i += 2; }
    n
}
spec! { ensures: ret <= s.len() }
pub fn pairs_cannot_prove_this(s: &[u8]) -> usize {
    let (mut i, mut n) = (0, 0);
    while i < s.len() { if s[i] == s[i + 1] { n += 1; } i += 2; }
    n
}
spec! { requires: s.len() % 4 == 0, ensures: true }
pub fn words(s: &[u8]) -> u32 {
    let (mut i, mut n) = (0, 0);
    while i != s.len() { n ^= u32::from_le_bytes([s[i], s[i + 1], s[i + 2], s[i + 3]]); i += 4; }
    n
}
spec! { requires: s.len() % 2 == 0, ensures: true }
pub fn words_cannot_prove_this(s: &[u8]) -> u32 {
    let (mut i, mut n) = (0, 0);
    while i != s.len() { n ^= u32::from_le_bytes([s[i], s[i + 1], s[i + 2], s[i + 3]]); i += 4; }
    n
}
spec! { requires: s.len() % 3 == 0, ensures: true }
pub fn threes(s: &[u8]) -> u8 {
    let (mut i, mut n) = (0, 0);
    while i < s.len() { n ^= s[i] ^ s[i + 2]; i += 3; }
    n
}
spec! { requires: s.len() % 3 == 1, ensures: true }
pub fn threes_cannot_prove_this(s: &[u8]) -> u8 {
    let (mut i, mut n) = (0, 0);
    while i < s.len() { n ^= s[i] ^ s[i + 2]; i += 3; }
    n
}
spec! { requires: s.len() % 2 == 0, ensures: true }
pub fn shorter(mut s: &[u8]) -> u8 {
    let mut n = 0;
    while !s.is_empty() { n ^= s[0] ^ s[1]; s = &s[2..]; }
    n
}
spec! { ensures: true }
pub fn shorter_cannot_prove_this(mut s: &[u8]) -> u8 {
    let mut n = 0;
    while !s.is_empty() { n ^= s[0] ^ s[1]; s = &s[2..]; }
    n
}
spec! { ensures: true }
pub fn aligned(s: &[u8]) -> u64 {
    if s.len() < 16 { return 0; }
    let mut n = 0;
    unsafe {
        let start = s.as_ptr();
        let end = start.add(s.len());
        let mut at = start.add(8 - (start as usize & 7));
        while at <= end.sub(8) { n ^= (at as *const u64).read(); at = at.add(8); }
    }
    n
}
spec! { ensures: true }
pub fn aligned_cannot_prove_this(s: &[u8]) -> u64 {
    if s.len() < 16 { return 0; }
    let mut n = 0;
    unsafe {
        let start = s.as_ptr();
        let end = start.add(s.len());
        let mut at = start.add(8 - (start as usize & 7));
        while at <= end.sub(8) { n ^= (at as *const u64).read(); at = at.add(4); }
    }
    n
}
"#,
    );
}

/// A search that begins again one place further ends: either the place moves on, or it stays and
/// what is compared there does. How long that takes is not known by it.
#[test]
fn a_search_that_begins_again_ends() {
    let search = |name: &str, otherwise: &str, says: &str| {
        format!(
            "
spec! {{ ensures: {says} }}
pub fn {name}(s: &[u8], of: &[u8]) -> usize {{
    let (mut at, mut k) = (0, 0);
    while k < of.len() && at + k < s.len() {{
        if s[at + k] == of[k] {{ k += 1; }} else {{ {otherwise} }}
    }}
    at
}}
"
        )
    };
    let ends = "at += 1; k = 0;";
    let all = [
        ("search", ends, "ret <= s.len()"),
        ("stuck_cannot_prove_this", "k = 0;", "ret <= s.len()"),
        ("bounded_cannot_prove_this", ends, "steps() <= 100 + 9 * s.len()"),
    ];
    let src: String = all.iter().map(|(name, or, says)| search(name, or, says)).collect();
    let Some(outcomes) = verify_all_src(&format!("{SPEC}{src}")) else { return };
    assert!(pick(&outcomes, "search").is_verified(), "{}", pick(&outcomes, "search"));
    let says = [
        ("stuck_cannot_prove_this", "ends is not known"),
        ("bounded_cannot_prove_this", "ends, but nothing simple bounds how many rounds it takes"),
    ];
    for (name, says) in says {
        let FnOutcome::Incomplete { reasons } = pick(&outcomes, name) else {
            panic!("{name}: {}", pick(&outcomes, name))
        };
        assert!(reasons.iter().any(|r| r.why.contains(says)), "{name}: {reasons:?}");
    }
}
