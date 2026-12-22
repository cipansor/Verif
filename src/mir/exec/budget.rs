//! Exploration bounds: how far the executor goes before it says `incomplete`.

/// How many times a back edge may be taken before a path is abandoned as
/// unknown. Nine is enough for the shift-amount and bounds loops that dominate
/// the interesting safety cases, and small enough to stay fast.
pub const DEFAULT_UNWIND: u32 = 9;

/// How deep same-dump calls are inlined.
pub const DEFAULT_INLINE_DEPTH: u32 = 4;

/// How many paths one function may explore before the search is abandoned.
///
/// `DEFAULT_UNWIND` bounds each *loop*, but a function can still generate an
/// unbounded number of paths without any single loop exceeding its bound: every
/// branch inside an unwound loop multiplies the path count, and the engine's
/// BDD cost per path grows with the path condition. Measured on
/// `while i < n { if i % 2 == 0 { c += 1; } i += 1; }` the search was still
/// running after 170 seconds with only two paths reported unknown -- it was not
/// looping forever, but it had no way to stop either.
///
/// That matters because the frontend's contract, stated in `mir/mod.rs`, is
/// that a cutoff is reported as a cutoff and a path is never assumed to exit.
/// A search that never returns cannot report anything, so the promise needs a
/// bound on *paths*, not just on loop iterations. Reaching this budget marks
/// the function incomplete, exactly like an unwound loop: the obligations found
/// so far stand, and the un-explored remainder is named rather than guessed at.
///
/// The value is calibrated against cost, not against a round number. The same
/// function above took 16s at 200 paths and was still running after 90s at
/// 2000, because each path's BDD is larger than the last -- so a larger budget
/// buys no extra coverage, only latency. Sixty-four keeps the worst case in the
/// low seconds while still deciding everything the shipped corpora decide: the
/// corpus scoreboard is unchanged with this bound and with none.
///
/// Loops carrying an `invariant:` no longer reach this budget at all -- they are
/// cut rather than unwound -- so this bound now governs only the loops that have
/// no invariant to prove them with.
pub const DEFAULT_PATH_BUDGET: usize = 64;

/// How long one function may be *explored* before the run gives up and reports
/// `Incomplete`.
///
/// The path budget bounds the number of paths, but not the *cost* of a path: a
/// path that builds a wide term is bounded by the engine's own budgets (each of
/// which returns `Unknown` rather than hanging), so the total is bounded only by
/// paths x per-path cost. Measured on published crates, that product is not
/// small enough: `semver 1.0.23` took 245 s for 93 functions and `ryu 1.0.18`
/// had not finished after 500 s, and a run that never returns reports *nothing*
/// -- the worst outcome a verifier has, worse than any verdict.
///
/// The budget only ever *loses* proofs: tripping it pushes an `unknown_paths`
/// entry, which the report renders as `Incomplete`. It cannot turn a refutation
/// into a proof or the reverse. `VERIF_TIME_BUDGET_MS` overrides it, and `0`
/// means "no budget".
/// Ten seconds, not thirty: measured on `ryu 1.0.18`, 42 functions finish in
/// 3m36s at 30 s each and produce the *same* three verdicts at 10 s each -- the
/// extra twenty seconds bought no proof, only latency. `semver 1.0.23` likewise
/// decides the same five of 93 at either bound, in 31 s instead of 245 s.
pub const DEFAULT_TIME_BUDGET: std::time::Duration = std::time::Duration::from_secs(10);

/// One clock per function, owned by the caller that holds the budget.
///
/// The deadline is created *before* the contract's solver calls, not at the first
/// explored path, so every query the function makes -- a symbolic index bound, the
/// precondition's satisfiability check, each path -- draws on the same allowance.
/// Creating it later (inside the worklist loop) let those earlier queries run
/// unbudgeted and stretch a "10 s" function to 10 s plus however long they took.
#[derive(Clone, Copy, Debug)]
pub struct TimeBudget {
    /// What the caller asked for, so the message can name it.
    total: std::time::Duration,
    deadline: std::time::Instant,
}

impl TimeBudget {
    pub fn new(total: std::time::Duration) -> Self {
        Self { total, deadline: std::time::Instant::now() + total }
    }

    pub fn expired(&self) -> bool {
        std::time::Instant::now() >= self.deadline
    }

    /// The refusal a function reports when the clock stopped it.
    ///
    /// The hint leads, because a report column truncates the detail (72 chars in
    /// `mir_coverage`) and a truncated message that has lost `VERIF_TIME_BUDGET_MS`
    /// names a problem with no fix.
    pub fn reason(&self, paths: usize) -> String {
        format!(
            "time budget exhausted (VERIF_TIME_BUDGET_MS=0 disables it); stopped after \
             {paths} paths, {} ms allowed",
            self.total.as_millis()
        )
    }
}

/// The per-function exploration budget from the environment, if one applies.
///
/// `VERIF_TIME_BUDGET_MS` is read here rather than at the call site so the CLI,
/// the examples and the tests all honour one rule: unset means
/// [`DEFAULT_TIME_BUDGET`], `0` means no budget, and any other value is
/// milliseconds.
pub fn time_budget_from_env() -> Option<std::time::Duration> {
    match std::env::var("VERIF_TIME_BUDGET_MS") {
        Ok(v) => match v.trim().parse::<u64>() {
            Ok(0) => None,
            Ok(ms) => Some(std::time::Duration::from_millis(ms)),
            // A malformed value must not silently disable the guard.
            Err(_) => Some(DEFAULT_TIME_BUDGET),
        },
        Err(_) => Some(DEFAULT_TIME_BUDGET),
    }
}

/// The largest path budget a declared `unwind:` may buy.
///
/// The budget grows with the declared bound (see [`path_budget`]) because a
/// caller who asks for more iterations is asking for more paths. The cap keeps
/// that growth from becoming a hang: measured, a two-branch loop body explores
/// its paths in under half a second at this budget, so a bound large enough to
/// reach it is still bounded in time, and a caller who needs more than this is
/// told the budget was exhausted rather than waited out.
pub const MAX_PATH_BUDGET: usize = 4096;

/// The path budget for a function whose loops are unwound to `unwind`, or the
/// default when the source declared no bound.
///
/// A declared bound says "unwind each loop up to `n` iterations", and a loop body
/// with a branch yields a path per branch per iteration, so the number of paths
/// grows with the bound. The default budget is calibrated for [`DEFAULT_UNWIND`];
/// a caller who asks for more iterations is asking for more paths, and the budget
/// has to grow with the request or the clause is unusable. Measured: `max_of` (a
/// four-iteration loop over a `[u8; 4]` with one `if`) explores 199 paths -- above
/// the default 64 -- so `unwind: 5`, the very clause that should decide it, would
/// otherwise still hit the budget. `unwind: 5` buys 320 paths, which covers it.
///
/// The growth is linear in the bound and capped at [`MAX_PATH_BUDGET`], so a large
/// bound cannot turn into a hang.
pub fn path_budget(unwind: Option<u32>) -> usize {
    match unwind {
        Some(n) => DEFAULT_PATH_BUDGET
            .saturating_mul(n as usize)
            .clamp(DEFAULT_PATH_BUDGET, MAX_PATH_BUDGET),
        None => DEFAULT_PATH_BUDGET,
    }
}
