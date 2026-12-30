//! `cargo verif`: check the contracts of a crate from the command line.
//!
//! It compiles the crate the way `cargo clippy` does. Cargo builds it as ever, with this
//! program in place of `rustc`; this program compiles each crate of the workspace as it is
//! told and leaves the MIR of the same program beside it. The features, the profile, the
//! target, what the build script asked for and the dependencies are then the build's own.
//! A file that is in no package is compiled by itself.

mod args;
mod json;
mod output;
mod project;

use args::{Args, Cache};
use project::{AS_WRAPPER, Unit};
use std::process::ExitCode;
use verif::mir::verify::{self, FileReport, FnOutcome, MirOptions};

fn main() -> ExitCode {
    if std::env::var_os(AS_WRAPPER).is_some() {
        return verify::wrap(std::env::args_os().skip(1), |call| {
            let path = call.dump_path().ok_or("Cargo gave no --out-dir")?;
            let written = call.dump()?.save(path);
            written.map_err(|e| format!("could not write {}: {e}", path.display()))
        });
    }
    match Args::read(std::env::args().skip(1)).and_then(run) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(e) => {
            eprintln!("cargo-verif: {e}");
            ExitCode::from(2)
        }
    }
}

/// Do what the command says, and answer whether all is well. An error means that there is
/// no answer.
fn run(args: Args) -> Result<bool, String> {
    if args.help {
        print!("{}", args::HELP);
        return Ok(true);
    }
    if args.version {
        println!("cargo-verif {}", env!("CARGO_PKG_VERSION"));
        return Ok(true);
    }
    let plan = project::plan(&args)?;
    let processors = std::thread::available_parallelism().map_or(1, usize::from);
    let mut opts = MirOptions {
        time_budget: verify::tool_time_budget(),
        jobs: args.jobs.unwrap_or(processors),
        all_functions: args.all_functions,
        linear: args.linear,
        search: !args.no_search,
        cache: match &args.cache {
            Cache::Build => plan.build_dir.map(|d| d.join("verdicts")),
            Cache::Dir(d) => Some(d.clone()),
            Cache::Off => None,
        },
        ..MirOptions::default()
    };
    let only: Vec<String> = args.functions.iter().chain(&args.emit_test).cloned().collect();
    let mut results = Vec::new();
    for unit in plan.units {
        opts.files.clone_from(&unit.files);
        let report = unit.dump.verify(&unit.specs, &only, &opts);
        results.push((report.map_err(|e| format!("{}: {e}", unit.label))?, unit));
    }
    let mut results: Vec<(Unit, FileReport)> = results.into_iter().map(|(r, u)| (u, r)).collect();
    // A function is in one crate and not in the others.
    for name in &only {
        if results.iter().all(|(_, r)| r.unknown.contains(name)) {
            return Err(format!("there is no function `{name}` in what was checked"));
        }
    }
    results.iter_mut().for_each(|(_, r)| r.unknown.clear());
    if let Some(name) = &args.emit_test {
        return emit_test(name, &results, args.profile.as_deref().unwrap_or("dev"));
    }
    args.format.print(&results);
    Ok(results.iter().all(|(_, r)| r.is_clean()))
}

fn emit_test(name: &str, all: &[(Unit, FileReport)], profile: &str) -> Result<bool, String> {
    let with = |failed: bool| {
        all.iter()
            .flat_map(|(u, r)| r.outcomes.iter().map(move |o| (u, r, o)))
            .find(|(_, _, o)| !failed || matches!(o.1, FnOutcome::Failed { .. }))
    };
    let Some((unit, report, (label, _))) = with(true).or(with(false)) else {
        return Err(format!("`{name}` was not checked"));
    };
    print!("{}", verify::emit_test_source(&unit.specs, report, label, profile)?);
    Ok(true)
}
