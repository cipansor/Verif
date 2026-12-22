//! Whole-corpus floors, editions, and the sweep that no false claim is ever verified.

use crate::support::{TARGET, rustc, verify_realistic};
use verif::mir::verify;
use verif::mir::verify::FnOutcome;

/// The independent corpus, scored, so the number in `ROADMAP.md` cannot drift.
///
/// `everyday.rs` is ordinary Rust written by an external reviewer, not shaped for
/// the tool, so it is the honest measure of coverage (unlike `realistic.rs`, about
/// a third of which is adversarial fixtures). Phase 1's exit criterion in
/// `ROADMAP.md` is defined on it.
///
/// The assertion is a *floor*, not the exact score: adding a function that decides
/// must not fail the test, but a change that makes the tool decide *fewer* of them
/// -- a regression -- must. The exact score is printed by `mir_coverage`, which is
/// what `ROADMAP.md` quotes.
///
/// The count is `Verified` only, which is what `mir_coverage` counts. Counting
/// `Failed` too would let the floor and the scoreboard disagree: a corpus function
/// that turned from `verified` into `refuted` keeps the test's number and lowers
/// the printed one. `everyday.rs` is ordinary Rust that is supposed to *hold*, so a
/// refutation here is a bug, not coverage -- it is asserted against separately.
#[test]
fn the_independent_corpus_does_not_regress() {
    const EVERYDAY: &str = "examples/mir_targets/everyday.rs";
    let Some(rustc) = rustc() else { return };
    let report = match verify::verify_file_with(&rustc, std::path::Path::new(EVERYDAY), &[]) {
        Ok(r) => r,
        Err(e) => panic!("frontend failed: {e}"),
    };
    // A `Failed` is a *contract* failure only when the obligation that failed is a
    // claim the source made: a postcondition, a vacuous precondition, a loop
    // invariant. A `Failed` on a **panic** (or `unreachable`) obligation is not a
    // bug in the frontend -- it is the tool correctly reporting that the body can
    // panic. `sum_iter` (`v.iter().sum()`) is ordinary Rust whose unguarded
    // addition *does* overflow for `[u32::MAX, 1]`, and `everyday.rs` documents it
    // as "may overflow": rejecting every `Failed` would fail a correct panic
    // finding the moment iterator support lands. So the assertion is per kind, not
    // per outcome -- the panic family is allowed, the contract family is not.
    let refuted: Vec<&str> = report
        .outcomes
        .iter()
        .filter(|(_, o)| match o {
            FnOutcome::Failed { kind, .. } => {
                !(kind.starts_with("panic:") || kind.starts_with("reachable"))
            }
            _ => false,
        })
        .map(|(n, _)| n.as_str())
        .collect();
    assert!(
        refuted.is_empty(),
        "everyday.rs is ordinary Rust whose *contracts* must hold, so a contract \
         refutation is a bug: {refuted:?}. A corpus function that is genuinely false \
         belongs in a tripwire fixture, not here. (A panic or unreachable failure is a \
         legitimate finding and is allowed.)"
    );
    let verified =
        report.outcomes.iter().filter(|(_, o)| matches!(o, FnOutcome::Verified { .. })).count();
    assert!(
        verified >= 17,
        "everyday.rs verified {verified} of {} functions, down from 17 (81%); a regression \
         dropped coverage of ordinary Rust below Phase 1's 80% exit criterion. Run: cargo run \
         --features std --example mir_coverage -- {EVERYDAY}",
        report.outcomes.len()
    );

    // The three original gaps are *walls*, not budget problems: each is a claim the
    // engine cannot decide at the width the source uses, and a `verified` on any of
    // them would be a false proof of an unbounded claim. The corpus keeps the gap and
    // adds a *decidable companion* per gap rather than editing the original, so both
    // halves are pinned: the wall stays undecided, and the companion verifies. A
    // change that "fixes" a wall by widening a budget would turn the first assertion
    // red, and one that breaks the bounded shape turns the second red.
    let outcome_of = |name: &str| {
        report
            .outcomes
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, o)| o)
            .unwrap_or_else(|| panic!("`{name}` must be reported by `everyday.rs`"))
    };
    for gap in ["div_unwrap", "sum_iter", "tri"] {
        let o = outcome_of(gap);
        // These three are *completeness* limits today (`Incomplete`), not soundness
        // ones: their contracts are sound, so a future `Verified` is a *good* outcome.
        // `sum_iter` has no precondition, so it can legitimately overflow (a panic
        // finding is fine there); `tri` and `div_unwrap` are panic-free under their
        // declared preconditions, so *any* failure there would be a false finding.
        let false_finding = match gap {
            "sum_iter" => matches!(
                o,
                FnOutcome::Failed { kind, .. }
                    if !(kind.starts_with("panic") || kind.starts_with("reachable"))
            ),
            _ => matches!(o, FnOutcome::Failed { .. }),
        };
        assert!(
            !false_finding,
            "`{gap}` has a sound contract; a contract failure (or, for the panic-free \
             `tri`/`div_unwrap`, a panic finding) would be a false finding, got: {o}"
        );
    }
    for companion in ["div_unwrap_byte", "sum_iter_bounded", "tri_bounded"] {
        let o = outcome_of(companion);
        assert!(
            o.is_verified(),
            "`{companion}` is the decidable companion of a wall and must verify, got: {o}"
        );
    }
}

/// Every edition compiles the corpus to the same verdicts (review E4).
///
/// The frontend resolves the edition from the crate's own `Cargo.toml` rather
/// than pinning one, because the edition is part of what the program *means*: a
/// 2021 crate with `extern "C" { … }` is a compile error under 2024, and a `for`
/// loop over an array iterates `&T` under 2018 and `T` under 2021. So the same
/// source under two editions can lower to two different programs, and a verdict
/// is only meaningful for the edition it was produced under.
///
/// This runs `actuator.rs` under all four editions and requires the *whole*
/// outcome map to match, not just the decided count: a fixture that flipped from
/// `verified` to `failed` while another flipped the other way would keep the count
/// and change the answer. It is the check the `VERIF_EDITION` override exists for.
#[test]
fn every_edition_compiles_the_corpus_to_the_same_verdicts() {
    use verify::Edition;
    let Some(rustc) = rustc() else { return };
    let editions = [Edition::Rust2015, Edition::Rust2018, Edition::Rust2021, Edition::Rust2024];
    let mut baseline: Option<Vec<(String, String)>> = None;
    for ed in editions {
        let opts = verify::MirOptions { edition: Some(ed), ..Default::default() };
        let report =
            verify::verify_file_with_opts(&rustc, std::path::Path::new(TARGET), &[], &opts)
                .unwrap_or_else(|e| panic!("frontend failed under {}: {e}", ed.as_str()));
        // The verdict *shape*, so a `Failed { kind }` change is caught too, not
        // only a `Verified`/`Failed` flip.
        let shape: Vec<(String, String)> =
            report.outcomes.iter().map(|(n, o)| (n.clone(), format!("{o:?}"))).collect();
        match &baseline {
            None => baseline = Some(shape),
            Some(base) => assert_eq!(
                base,
                &shape,
                "edition {} disagrees with 2015 on {}",
                ed.as_str(),
                TARGET
            ),
        }
    }
}

/// A 2021-only file is verified under *its own* edition, and refused under 2024
/// (review E1).
///
/// `extern "C" { … }` must be `unsafe extern` from edition 2024, so the same bytes
/// are a compile error there and valid under 2021. Pinning one edition would
/// therefore refuse a valid 2021 crate -- which is exactly what the frontend did
/// before `resolve_edition`. This asserts both directions: 2021 produces MIR and a
/// verdict, and 2024 is a frontend error (rustc's message, not a verdict). A test
/// that only checked the 2021 direction would pass on a frontend that ignored the
/// edition and always used rustc's default.
#[test]
fn a_2021_only_file_is_verified_under_its_own_edition() {
    use verify::Edition;
    let Some(rustc) = rustc() else { return };
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nextern \"C\" {\n    fn abs(x: i32) -> i32;\n}\nspec! {\n    ensures: ret == x,\n}\npub fn f(x: u8) -> u8 { x }\n";
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("verif-edition-{}-{seq}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let file = dir.join("probe.rs");
    std::fs::write(&file, src).expect("write probe");

    let opts21 = verify::MirOptions { edition: Some(Edition::Rust2021), ..Default::default() };
    let report = verify::verify_file_with_opts(&rustc, &file, &[], &opts21)
        .expect("a 2021 file with `extern \"C\"` must compile under 2021");
    let o = report.outcomes.iter().find(|(n, _)| n == "f").map(|(_, o)| o.clone());
    assert!(
        matches!(o, Some(FnOutcome::Verified { .. })),
        "the 2021 fixture must verify under 2021, got: {o:?}"
    );

    // The same bytes under 2024 are a rustc error, so the frontend reports it
    // rather than a verdict. That is the evidence the edition is *used*.
    let opts24 = verify::MirOptions { edition: Some(Edition::Rust2024), ..Default::default() };
    assert!(
        verify::verify_file_with_opts(&rustc, &file, &[], &opts24).is_err(),
        "the 2021-only file must be refused under 2024, not silently compiled"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A real package that omits `package.edition` resolves to Cargo's 2015 default.
///
/// Cargo assigns edition 2015 to a `[package]` that does not state one, so the
/// frontend must verify such a package rather than refuse it. This is the
/// distinction between "what edition is this crate?" (2015, by Cargo's default)
/// and "what edition is this loose file?" (no answer). The unit tests pin the
/// resolution directly; this pins it end to end, because the refusal the review
/// found happened before `rustc` was ever invoked.
#[test]
fn a_package_that_omits_an_edition_is_verified_as_2015() {
    let Some(rustc) = rustc() else { return };
    // `VERIF_EDITION` is a deliberate *override* -- it is what the edition matrix
    // uses to force a file that has a manifest under another edition -- so it wins
    // over the manifest and this test cannot assert the manifest default while it
    // is set. The environment is process-global, so the sibling unit test guards
    // the same way.
    if std::env::var("VERIF_EDITION").map(|v| !v.is_empty()).unwrap_or(false) {
        return;
    }
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("verif-pkg2015-{}-{seq}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    // A manifest with no `edition`, exactly as the review describes.
    std::fs::write(dir.join("Cargo.toml"), "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n")
        .expect("write manifest");
    let file = dir.join("probe.rs");
    std::fs::write(&file, "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    ensures: ret == x,\n}\npub fn f(x: u8) -> u8 { x }\n")
        .expect("write probe");

    // No explicit edition: the manifest supplies it. A refusal here is the bug.
    let opts = verify::MirOptions { edition: None, ..Default::default() };
    let (text, edition) = verify::emit_mir_with_opts(&rustc, &file, &opts)
        .expect("a package without an `edition` must resolve to Cargo's 2015 default");
    assert_eq!(edition, verify::Edition::Rust2015, "the default edition is 2015");
    assert!(!text.is_empty(), "MIR must be emitted for the package");
    let _ = std::fs::remove_dir_all(&dir);
}

/// The whole-corpus direction invariant: a function whose *name* says it must not be
/// provable must come back `Failed` -- a real refutation with a counterexample.
///
/// The corpus pairs each contract with its false twin, spelled `..._cannot_prove_this`:
/// the same body, or one differing only in the direction of the claim, so a twin that
/// verifies is a false proof by construction. Checking the naming convention over the
/// whole file means a new false proof of any *known* shape fails this test the moment
/// it is introduced, instead of waiting for someone to remember to assert the twin in
/// the same commit that adds the shape.
///
/// The assertion is on `Failed`, not on `!is_verified()`. `!is_verified()` also accepts
/// `Skipped` and `Incomplete`, so a tripwire that "passed" that way would never have
/// been pulled -- a false contract that was never checked is not evidence the checker
/// works. Two entries are `Incomplete` on purpose, and they are named here with the
/// reason: a tripwire may be undecided only when it is *listed* as such, so a
/// regression that turns a refutation into a skip fails this test rather than slipping
/// through.
#[test]
fn no_cannot_prove_entry_is_ever_verified() {
    let Some(report) = verify_realistic(&[]) else { return };
    // Tripwires that are honestly undecided, with the reason they cannot be refuted
    // today. Each is a *lost* proof (a skip), never a false one, and each is a
    // documented coverage gap rather than a regression. Anything else that is not
    // `Failed` fails this test.
    let undecided_on_purpose: &[(&str, &str)] = &[
        (
            "a_shifted_symbolic_element_cannot_prove_this",
            "a symbolic shift of an array element is not modelled, so the contract is \
             unreadable -- the read never reaches the refutation",
        ),
        (
            "default_body_self_call_is_not_the_default_cannot_prove_this",
            "the self-call to a trait default body is unmodelled, so the path is cut \
             before the false claim is checked",
        ),
        (
            "generic_slice_element_cannot_prove_this",
            "a generic `&[T]` has no element width, so `v[0]` is an unmodelled element \
             read and `ret == d` is unreadable -- the length is modelled, the element \
             is not, so the claim is a skip rather than a refutation",
        ),
    ];
    let mut checked = 0usize;
    let mut liars = Vec::new();
    let mut wrongly_undecided = Vec::new();
    for (name, o) in &report.outcomes {
        let false_direction = name.ends_with("_cannot_prove_this");
        if !false_direction {
            continue;
        }
        checked += 1;
        if o.is_verified() {
            liars.push(name.clone());
        } else if !matches!(o, FnOutcome::Failed { .. })
            && !undecided_on_purpose.iter().any(|(n, _)| n == name)
        {
            wrongly_undecided.push(format!("{name}: {o}"));
        }
    }
    assert!(
        liars.is_empty(),
        "these entries claim a false contract and were `verified` -- a false proof: {liars:?}"
    );
    assert!(
        wrongly_undecided.is_empty(),
        "these tripwires were neither refuted nor on the documented undecided list -- a \
         tripwire that was not pulled is not evidence: {wrongly_undecided:#?}"
    );
    // A silent zero would make this test vacuous if the naming convention ever drifts,
    // so the count is asserted rather than merely reported.
    assert!(
        checked >= 40,
        "expected the corpus to carry dozens of false-direction probes, found {checked}; \
         has the naming convention changed?"
    );
}
