//! Exploration bounds: how far the executor goes before it says `incomplete`.

/// How many times a back edge may be taken before a path is abandoned as
/// unknown. Nine is enough for the shift-amount and bounds loops that dominate
/// the interesting safety cases, and small enough to stay fast.
pub const DEFAULT_UNWIND: u32 = 9;

/// In how many calls of itself a function without `decreases` is run.
pub const DEFAULT_INLINE_DEPTH: u32 = 8;

/// How many blocks one function may run before the search is abandoned.
///
/// [`DEFAULT_UNWIND`] bounds each loop, but a branch inside an unwound loop doubles the
/// number of paths each time round, so without a bound on the whole a function can take
/// practically forever without any loop passing its own. Running out is reported, and
/// what was not explored is never assumed to hold.
///
/// The number is a count and not a time so that a verdict does not depend on the
/// machine. Loops with an `invariant:` run once whatever they contain, so in practice
/// only loops without one reach it. A function that is longer than this may run each of
/// its blocks [`ROUNDS_PER_BLOCK`] times.
pub const DEFAULT_PATH_BUDGET: usize = 1024;

/// How many blocks may be run for each that there is, in the function and in every call it
/// makes: where each path is followed on its own, and where that did not do. A loop whose
/// invariant is guessed is run a few times for that.
pub(crate) const ROUNDS_PER_BLOCK: [usize; 2] = [2, 16];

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

/// How that begins.
pub(crate) const OUT_OF_TIME: &str = "time budget exhausted";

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

    /// As much time from now on.
    pub(crate) fn again(&self) -> Self {
        Self::new(self.total)
    }

    /// One part of so many of the time that is left.
    pub(crate) fn part(&self, of: u32) -> Self {
        let now = std::time::Instant::now();
        let left = self.deadline.saturating_duration_since(now) / of;
        Self { deadline: now + left, ..*self }
    }

    /// When the time is over.
    pub fn deadline(&self) -> std::time::Instant {
        self.deadline
    }

    pub fn expired(&self) -> bool {
        std::time::Instant::now() >= self.deadline
    }

    /// The refusal a function reports when the clock stopped it.
    ///
    /// The hint leads, because it is what the reader can do.
    pub fn reason(&self, paths: usize) -> String {
        format!(
            "{OUT_OF_TIME} (VERIF_TIME_BUDGET_MS=0 disables it); stopped after \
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

/// The most blocks a declared `unwind:` may buy. See [`path_budget`].
pub const MAX_PATH_BUDGET: usize = 16384;

/// The path budget for a function whose loops are unwound to `unwind`, or the
/// default when the source declared no bound.
///
/// Asking for more iterations is asking for more paths, so the budget grows with the
/// bound, up to [`MAX_PATH_BUDGET`].
pub fn path_budget(unwind: Option<u32>) -> usize {
    match unwind {
        Some(n) => DEFAULT_PATH_BUDGET
            .saturating_mul(n as usize)
            .clamp(DEFAULT_PATH_BUDGET, MAX_PATH_BUDGET),
        None => DEFAULT_PATH_BUDGET,
    }
}
