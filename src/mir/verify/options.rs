//! What a caller can say about a run.

use crate::mir::exec;
use crate::mir::verify::edition::Edition;
use std::path::PathBuf;
use std::time::Duration;

/// How to compile a file, and how to check it.
///
/// The defaults compile the file by itself with `VERIF_RUSTC` or `rustc`, under the edition
/// [`resolve_edition`](crate::mir::verify::resolve_edition) finds, and set no limit on time:
/// a verdict must not depend on how fast the machine is.
#[derive(Clone, Debug)]
pub struct MirOptions {
    /// The compiler to run. Metadata is readable only by the compiler that wrote it, so
    /// `externs` have to come from this one.
    pub rustc: String,
    /// The edition to compile under, or `None` to look it up.
    pub edition: Option<Edition>,
    /// Crates the file can name, with the library of each.
    pub externs: Vec<(String, PathBuf)>,
    /// Where the libraries that `externs` need themselves are looked for.
    pub search_paths: Vec<PathBuf>,
    /// More arguments for `rustc`: `--cfg`, `--target`, `-C overflow-checks=off`. The
    /// source is read with the configuration they make.
    pub rustc_args: Vec<String>,
    /// How long one function may take before it is reported incomplete. Tools that go over
    /// a whole crate use [`tool_time_budget`].
    pub time_budget: Option<Duration>,
    /// How many functions to check at once.
    pub jobs: usize,
    /// Check the functions without a contract too: that no input makes one panic.
    pub all_functions: bool,
    /// Look for a bound on the steps of each function that is proved, one that is linear in
    /// the size of what it is given. One that has none is not verified, unless its contract
    /// says how many steps it takes.
    pub linear: bool,
    /// Look for what is always true of the structs that the functions are given which are not
    /// verified, where nobody wrote an `invariant:` for them.
    pub search: bool,
    /// Check only the functions of these source files. Empty means all.
    pub files: Vec<PathBuf>,
    /// A directory of verdicts from earlier runs, to use again where nothing a verdict
    /// depends on has changed. Whoever can write to it can write a verdict.
    pub cache: Option<PathBuf>,
}

impl Default for MirOptions {
    fn default() -> Self {
        let rustc = std::env::var("VERIF_RUSTC").ok().filter(|s| !s.is_empty());
        MirOptions {
            rustc: rustc.unwrap_or_else(|| "rustc".into()),
            edition: None,
            externs: Vec::new(),
            search_paths: Vec::new(),
            rustc_args: Vec::new(),
            time_budget: None,
            jobs: 1,
            all_functions: false,
            linear: false,
            search: true,
            files: Vec::new(),
            cache: None,
        }
    }
}

/// The time one function gets in a tool that goes over a whole crate:
/// `VERIF_TIME_BUDGET_MS`, where `0` means no limit, or
/// [`DEFAULT_TIME_BUDGET`](crate::mir::verify::DEFAULT_TIME_BUDGET).
pub fn tool_time_budget() -> Option<Duration> {
    exec::time_budget_from_env()
}
