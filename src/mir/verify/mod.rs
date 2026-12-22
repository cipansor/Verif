//! The end-to-end driver: source in, verdicts out.
//!
//! This is the layer that ties the three stages together and owns the two
//! things the other modules cannot know about: how to get MIR out of `rustc`,
//! and how to decide *which* functions to verify. It is also where the honesty
//! of the whole frontend is enforced, in one rule:
//!
//! > A function is reported verified only when every obligation was proved
//! > *and* every path was explored. A cutoff is reported as a cutoff.
//!
//! That rule is why [`FnOutcome`] has a distinct `Incomplete` state instead of
//! folding cutoffs into `Verified`.

mod artifacts;
mod driver;
mod edition;
#[cfg(test)]
mod edition_tests;
mod emit;
#[cfg(test)]
mod extern_probe_tests;
mod function;
mod json;
mod manifest;
mod options;
#[cfg(test)]
mod render_tests;
mod replay;
mod report;
mod targets;
mod toml;

pub use driver::{
    tool_time_budget, verify_file, verify_file_opts, verify_file_with, verify_file_with_opts,
    verify_mir_text, verify_mir_text_budgeted,
};
pub use edition::{Edition, edition_from_manifest, resolve_edition};
pub use emit::{MirSource, emit_mir, emit_mir_opts, emit_mir_with, emit_mir_with_opts};
pub use function::{decide, functions, verify_function, verify_function_budgeted};
pub use options::{
    MirOptions, Profile, crate_options, crate_options_for, crate_options_with, extern_options,
    extern_options_with,
};
pub use replay::emit_test_source;
pub use report::{ContractError, FileReport, FnOutcome};
pub use targets::function_names;
// The report types are part of the public verdict surface -- `FnOutcome`
// carries a `MirReport` -- so they are re-exported here rather than leaving a
// crate-internal type in a public signature.
/// The default the whole-crate tools fall back to when `VERIF_TIME_BUDGET_MS` is
/// unset; see [`tool_time_budget`].
pub use crate::mir::exec::DEFAULT_TIME_BUDGET;
pub use crate::mir::exec::{MirReport, Obligation, ObligationKind};
