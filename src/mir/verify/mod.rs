//! Source in, verdicts out.
//!
//! [`Dump`] is one crate as one build of it is: the MIR `rustc` made, the source with its
//! contracts, and the configuration both were read with. [`verify_file`] makes the dump of a
//! file and checks it. [`Call`] makes the dump of a crate Cargo is building, from the very
//! command Cargo gives `rustc`; `cargo verif` and `verif-wrap` are that with [`wrap`].
//!
//! A function is reported verified only when every obligation was proved *and* every path
//! was explored. What stopped short of that is [`FnOutcome::Incomplete`], with the reason.

mod call;
mod driver;
mod dump;
mod edition;
mod externs;
mod function;
mod linear;
mod options;
mod replay;
mod report;
mod search;
mod targets;
#[cfg(test)]
mod tests;
mod toml;
mod touches;

pub use call::{Call, wrap};
pub use driver::{verify_file, verify_mir};
pub use dump::Dump;
pub use edition::{Edition, edition_from_manifest, resolve_edition};
pub use externs::extern_options;
#[cfg(test)]
pub(crate) use function::verify_function;
pub use options::{MirOptions, tool_time_budget};
pub use replay::emit_test_source;
pub use report::{Bound, FileReport, FnOutcome, Found, Reason, Site, Unchecked};
pub use targets::function_names;

pub use crate::mir::exec::DEFAULT_TIME_BUDGET;
