//! `RUSTC_WORKSPACE_WRAPPER=verif-wrap cargo build`: a build that fails when a contract does.
//!
//! Cargo runs every compilation through its wrapper. This one compiles as it is told, and
//! then checks the contracts of the crate it compiled, with the features, the target and the
//! profile of that very build. Only the packages the build was asked for are checked, not
//! what they depend on, so it works as `RUSTC_WRAPPER` too.

use std::process::ExitCode;
use verif::mir::verify::{self, Call, MirOptions};

fn main() -> ExitCode {
    verify::wrap(std::env::args_os().skip(1), |call| {
        // Cargo sets this for the packages named on its command line.
        match std::env::var_os("CARGO_PRIMARY_PACKAGE") {
            Some(_) => check(call),
            None => Ok(()),
        }
    })
}

fn check(call: &Call) -> Result<(), String> {
    let source = call.source().display();
    let opts = MirOptions { time_budget: verify::tool_time_budget(), ..MirOptions::default() };
    let dump = call.dump()?;
    let report = dump
        .verify(&dump.specs()?, &[], &opts)
        .map_err(|e| format!("could not check {source}: {e}; build without the wrapper"))?;
    match report.is_clean() {
        true => Ok(()),
        false => Err(format!("the contracts of {source} do not all hold\n{report}")),
    }
}
