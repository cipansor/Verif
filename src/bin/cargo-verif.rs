//! `cargo verif`: verify a file's `verif` contracts from the command line.
//!
//! This is the entry point a user reaches for the way they reach for `cargo
//! kani`: one command, a report, and an exit code that says whether every
//! contract held. It is a thin wrapper over `verif::mir::verify::verify_file_with`,
//! so it decides exactly what the library decides -- it does not re-implement a
//! single check.
//!
//! Usage (cargo passes the subcommand name as the first argument):
//!
//! ```console
//! $ cargo verif                       # verifies src/lib.rs of the current crate
//! $ cargo verif --file src/foo.rs     # a specific file
//! $ cargo verif --function add        # one function by name
//! ```
//!
//! Exit codes, kept distinct so a script can tell them apart:
//!
//! * `0` -- every contract held (`FileReport::is_clean`).
//! * `1` -- the frontend ran and found a failure, an incomplete function, a
//!   skipped contract, or a contracted function missing from the MIR. A skipped
//!   function is *not* a pass: its contract could not be read, so it was never
//!   checked.
//! * `2` -- the tool could not run (a missing compiler, an unreadable file, a
//!   compile error). "The tool could not run" must never look like "the code is
//!   wrong", so it is a different code and a different message.

use std::path::{Path, PathBuf};

use verif::mir::verify::{self, FnOutcome};

fn main() {
    let mut file: Option<PathBuf> = None;
    let mut function: Option<String> = None;
    let mut format = String::from("human");
    let mut emit_test: Option<String> = None;
    let mut cache_dir: Option<PathBuf> = None;
    let mut externs: Vec<(String, PathBuf)> = Vec::new();
    let mut search_paths: Vec<PathBuf> = Vec::new();
    let mut profile = verify::Profile::Debug;
    // `cargo verif` invokes this binary as `cargo-verif verif [args]`; drop the
    // subcommand name so a bare `cargo verif --file x` parses. Only the *first*
    // token is stripped, so a value that happens to be `verif` (a cache directory,
    // a function name) survives.
    let mut args: std::collections::VecDeque<String> = std::env::args().skip(1).collect();
    if args.front().is_some_and(|a| a == "verif") {
        args.pop_front();
    }
    while let Some(a) = args.pop_front() {
        // `--flag=value` is one argv, which is how `cargo`-style flags are usually
        // written; the value is pushed back so every arm keeps reading it the same
        // way. Without this, `--extern=dep=path` was "unknown flag".
        let (a, inline) = match a.split_once('=') {
            Some((f, v)) if f.starts_with("--") => (f.to_string(), Some(v.to_string())),
            _ => (a, None),
        };
        // A value given as a *separate* argv must not look like the next flag:
        // `--search-path $UNSET --format=json` used to swallow `--format=json` as a
        // path, and rustc accepts a nonexistent `-L` silently -- so the run went
        // green with the wrong output format and no complaint. An attached value
        // (`--search-path=--weird-dir`) is unambiguous and stays allowed.
        let inline_value = inline.clone();
        let take = |args: &mut std::collections::VecDeque<String>| match inline_value.clone() {
            Some(v) => Some((v, true)),
            None => args.pop_front().map(|v| (v, false)),
        };
        let value = |flag: &str, args: &mut std::collections::VecDeque<String>| match take(args) {
            Some((v, true)) => Some(v),
            Some((v, false)) if v.starts_with('-') => {
                eprintln!(
                    "cargo-verif: {flag} needs a value, but `{v}` looks like an option \
                     (write {flag}=<value> if it really is one)"
                );
                std::process::exit(2);
            }
            Some((v, false)) => Some(v),
            None => {
                eprintln!("cargo-verif: {flag} needs a value");
                std::process::exit(2);
            }
        };
        match a.as_str() {
            "--file" | "-f" => file = value("--file", &mut args).map(PathBuf::from),
            "--function" | "--fn" => function = value("--function", &mut args),
            "--format" => format = value("--format", &mut args).unwrap_or_default(),
            "--emit-test" => emit_test = value("--emit-test", &mut args),
            "--cache" => cache_dir = value("--cache", &mut args).map(PathBuf::from),
            // A real crate names its dependencies, and the frontend compiles one
            // *file* with no Cargo graph behind it -- so every `use serde::...` is
            // `E0432: unresolved import` unless the caller says where the rlib is.
            // Without these flags `cargo verif` could not run on any crate with a
            // dependency at all (measured: `serde_json/src/lib.rs` exits 2 with
            // `E0463`, and the report says the *tool* could not run, not that the
            // code is wrong).
            "--extern" => match value("--extern", &mut args)
                .and_then(|v| v.split_once('=').map(|(n, p)| (n.to_string(), PathBuf::from(p))))
            {
                Some(pair) => externs.push(pair),
                None => {
                    eprintln!("cargo-verif: --extern takes `name=path/to/librlib.rlib`");
                    std::process::exit(2);
                }
            },
            "--search-path" | "-L" => {
                search_paths.push(PathBuf::from(value("--search-path", &mut args).unwrap()))
            }
            "--profile" => match value("--profile", &mut args).as_deref() {
                Some("debug") => profile = verify::Profile::Debug,
                Some("release") => profile = verify::Profile::Release,
                other => {
                    eprintln!(
                        "cargo-verif: --profile takes `debug` or `release`, got {:?}",
                        other.unwrap_or("")
                    );
                    std::process::exit(2);
                }
            },
            "--help" | "-h" => {
                println!(
                    "cargo verif [--file <path>] [--function <name>]\n\
                     cargo verif [--file <path>] --emit-test <fn>\n\
                     \n\
                     Verifies the `verif` contracts in a Rust source file.\n\
                     Default file: src/lib.rs (then src/main.rs).\n\
                     --emit-test <fn> prints a `#[test]` that reproduces a panic\n\
                     counterexample (it fails while the bug exists, passes once fixed).\n\
                     --cache <dir> reuses decided verdicts across runs when the MIR,\n\
                     the contracts, the edition and the engine are unchanged.\n\
                     --extern name=path (repeatable) makes a dependency resolvable,\n\
                     and --search-path <dir> (repeatable) is where rustc finds that\n\
                     dependency's own deps: `cargo build` first, then point at\n\
                     target/debug/deps. A call into a dependency is unmodelled, so a\n\
                     function that makes one is `incomplete`, never proved.\n\
                     --profile debug|release (default debug) models that Cargo\n\
                     profile: its dependency artifacts, its build-script cfgs, and\n\
                     its overflow-checks / debug-assertions, so the verdict is about\n\
                     the program Cargo builds.\n\
                     Set VERIF_RUSTC to choose the compiler the frontend runs."
                );
                return;
            }
            other if other.starts_with('-') => {
                eprintln!("cargo-verif: unknown flag `{other}` (try --help)");
                std::process::exit(2);
            }
            other => file = Some(PathBuf::from(other)),
        }
    }

    let file = file
        .or_else(|| ["src/lib.rs", "src/main.rs"].iter().map(PathBuf::from).find(|p| p.exists()))
        .unwrap_or_else(|| {
            eprintln!("cargo-verif: no file given and neither src/lib.rs nor src/main.rs exists");
            std::process::exit(2);
        });

    let rustc = std::env::var("VERIF_RUSTC").unwrap_or_else(|_| "rustc".into());
    // `--emit-test <fn>` verifies *that* function (even if it has no contract), so
    // replay has a verdict to turn into a test -- an unannotated target would
    // otherwise be skipped and reported as "no counterexample".
    let only: Vec<String> = match &emit_test {
        Some(t) => vec![t.clone()],
        None => function.into_iter().collect(),
    };
    // Make the crate's own dependencies resolvable, so a file that `use`s another
    // crate compiles (C8). `crate_options` returns the default when the crate has no
    // deps or they are not built, so this changes nothing for a single-file file.
    // The search directories go to the *probe*, not only to the final compiler: a
    // dependency whose own transitive crate lives in one of them fails the probe
    // without it, and the probe then drops the mapping -- so adding the directory
    // afterwards would arrive too late to recover the dependency.
    let mut opts = verify::crate_options_for(&file, &search_paths, profile);
    opts.cache = cache_dir;
    // A whole-crate run must terminate: the CLI is where a hang hurts, so it opts
    // in to the guard (`VERIF_TIME_BUDGET_MS`, `0` = none). The library default is
    // no budget, so a *verdict* never depends on how fast the machine is.
    opts.time_budget = verify::tool_time_budget();
    // A manual `--extern` for an alias the manifest probe already found must
    // *replace* it, not join it: rustc refuses two candidates for one alias
    // (`E0464`), so the run would fail to start -- measured with a crate whose
    // `[dependencies]` names `dep` and `--extern dep=alt/libdep.rlib`.
    for (name, path) in externs {
        opts.externs.retain(|(n, _)| n != &name);
        opts.externs.push((name, path));
    }
    opts.search_paths.extend(search_paths);
    let report = match verify::verify_file_with_opts(&rustc, &file, &only, &opts) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("cargo-verif: could not verify {}: {e}", file.display());
            std::process::exit(2);
        }
    };

    // U3: a counterexample becomes a test. Handled before the format dispatch,
    // because it *replaces* the report with a source file.
    if let Some(name) = emit_test {
        match verify::emit_test_source(&file, &report, &name, profile) {
            Ok(text) => {
                print!("{text}");
                std::process::exit(0);
            }
            Err(reason) => {
                eprintln!("cargo-verif --emit-test: {reason}");
                std::process::exit(2);
            }
        }
    }

    // A requested name that produced no outcome and is not `missing` is a typo, not a
    // clean run: an unmatched `--function`/`--emit-test` would otherwise exit 0.
    for want in &only {
        // Mirror `select`'s matching: the exact label, a `::`-qualified label, or a
        // bare tail. `--function clampish` selects the report's `a::clampish`, so the
        // guard must accept a tail match, not only the exact string.
        let matches = |label: &str| {
            label == want
                || label.ends_with(&format!("::{want}"))
                || label.rsplit("::").next() == Some(want.as_str())
        };
        let named = report.outcomes.iter().any(|(n, _)| matches(n))
            || report.missing.iter().chain(&report.left_out).any(|m| matches(&m.name));
        if !named {
            eprintln!(
                "cargo-verif: `{want}` is not a function in {} (no contract and no body)",
                file.display()
            );
            std::process::exit(2);
        }
    }

    match format.as_str() {
        "human" => print_human(&file, &report),
        "json" => print_json(&file, &report),
        "sarif" => print_sarif(&file, &report),
        other => {
            eprintln!("cargo-verif: unknown --format `{other}` (human | json | sarif)");
            std::process::exit(2);
        }
    }

    if !report.is_clean() {
        std::process::exit(1);
    }
}

/// The human report: one line per outcome, then a tally.
fn print_human(file: &Path, report: &verify::FileReport) {
    println!("verifying {}", file.display());
    for (name, outcome) in &report.outcomes {
        let at = report
            .lines
            .get(name)
            .map(|(_, l)| format!("{name}:{l}"))
            .unwrap_or_else(|| name.clone());
        println!("  {at:<28} {}", describe(outcome));
    }
    for m in &report.missing {
        let at = match &m.file {
            Some(f) => format!("{}:{}", f.display(), m.line),
            None => format!("line {}", m.line),
        };
        println!("  {at:<28} NOT CHECKED: {m}");
    }
    for m in &report.left_out {
        println!("  {:<28} not in this build", m.name);
    }
    println!(
        "\n{} verified, {} failed, {} incomplete, {} skipped, {} missing",
        report.verified(),
        report.failed(),
        report.incomplete(),
        report.skipped(),
        report.missing.len()
    );
    // "all contracts held" is a claim about the contracts that were *checked*, and a
    // crate with none has nothing to check: a run over a whole crate that reports a
    // green summary while verifying nothing is the summary outrunning its evidence.
    // (Measured on `serde_json`: 1078 functions, 0 contracts, "all contracts held".)
    println!(
        "{}",
        if !report.is_clean() {
            "verification did not pass"
        } else if report.outcomes.is_empty() && report.missing.is_empty() {
            "no contracts found: nothing was verified (write `/// requires: …` / \
             `/// ensures: …`, or a `spec! { … }` block, on a function)"
        } else {
            "all contracts held"
        }
    );
}

/// The machine report: a single JSON object, so a CI step can parse it without
/// scraping the human text. Hand-written (the crate is zero-dependency) with the
/// two characters JSON needs escaped -- `"` and `\` -- plus control characters.
fn print_json(file: &Path, report: &verify::FileReport) {
    let mut out = String::from("{\"file\":");
    json_str(&mut out, &file.display().to_string());
    out.push_str(",\"outcomes\":[");
    for (i, (name, outcome)) in report.outcomes.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"name\":");
        json_str(&mut out, name);
        out.push_str(",\"outcome\":");
        json_str(&mut out, outcome_label(outcome));
        out.push_str(",\"detail\":");
        json_str(&mut out, &describe(outcome));
        out.push('}');
    }
    out.push_str("],\"missing\":[");
    for (i, m) in report.missing.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        json_str(&mut out, &m.to_string());
    }
    out.push_str("],\"left_out\":[");
    for (i, m) in report.left_out.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        json_str(&mut out, &m.name);
    }
    out.push_str("],\"summary\":{\"verified\":");
    out.push_str(&report.verified().to_string());
    out.push_str(",\"failed\":");
    out.push_str(&report.failed().to_string());
    out.push_str(",\"incomplete\":");
    out.push_str(&report.incomplete().to_string());
    out.push_str(",\"skipped\":");
    out.push_str(&report.skipped().to_string());
    out.push_str(",\"missing\":");
    out.push_str(&report.missing.len().to_string());
    out.push_str(",\"clean\":");
    out.push_str(if report.is_clean() { "true" } else { "false" });
    out.push_str("}}");
    println!("{out}");
}

/// The SARIF 2.1.0 report, so `github/codeql-action/upload-sarif` can annotate a
/// pull request. One `result` per outcome that is *not* `verified` -- a failure
/// is an `error`, an incomplete or skipped function is a `warning` -- each
/// located at the file. A clean run has an empty `results` array, which is what
/// tells code scanning there is nothing to report.
fn print_sarif(file: &Path, report: &verify::FileReport) {
    let mut out = String::from(
        "{\"$schema\":\"https://json.schemastore.org/sarif-2.1.0.json\",\"version\":\"2.1.0\",\"runs\":[{",
    );
    out.push_str("\"tool\":{\"driver\":{\"name\":\"verif\",\"informationUri\":\"https://github.com/cipansor/verif\",\"rules\":[]}},");
    out.push_str("\"results\":[");
    let mut first = true;
    let mut push = |out: &mut String,
                    rule: &str,
                    level: &str,
                    name: &str,
                    detail: &str,
                    file: &Path,
                    line: Option<usize>| {
        if !first {
            out.push(',');
        }
        first = false;
        out.push_str("{\"ruleId\":");
        json_str(out, rule);
        out.push_str(",\"level\":");
        json_str(out, level);
        out.push_str(",\"message\":{\"text\":");
        json_str(out, &format!("{name}: {detail}"));
        out.push_str("},\"locations\":[{\"physicalLocation\":{\"artifactLocation\":{\"uri\":");
        json_str(out, &file.display().to_string());
        out.push('}');
        if let Some(l) = line {
            out.push_str(",\"region\":{\"startLine\":");
            out.push_str(&l.to_string());
            out.push('}');
        }
        out.push_str("}}]}");
    };
    // The line map makes a multi-file crate's findings point at the module a method
    // lives in: `report.lines` carries `(Some(module_file), module_line)`, so a
    // reviewer opening the SARIF lands in the file that actually holds the function.
    // A `None` file (single-file source) falls back to the root `file`.
    let loc = |name: &str| -> (std::path::PathBuf, Option<usize>) {
        match report.lines.get(name) {
            Some((Some(f), l)) => (f.clone(), if *l == 0 { None } else { Some(*l) }),
            Some((None, l)) => (file.to_path_buf(), if *l == 0 { None } else { Some(*l) }),
            None => (file.to_path_buf(), None),
        }
    };
    for (name, outcome) in &report.outcomes {
        match outcome {
            FnOutcome::Verified { .. } => {}
            FnOutcome::Failed { kind, detail } => {
                let (lf, ll) = loc(name);
                push(
                    &mut out,
                    "verif.failed",
                    "error",
                    name,
                    &format!("{kind} — {detail}"),
                    &lf,
                    ll,
                );
            }
            FnOutcome::Incomplete { reasons, .. } => {
                let (lf, ll) = loc(name);
                push(&mut out, "verif.incomplete", "warning", name, &reasons.join("; "), &lf, ll);
            }
            FnOutcome::Skipped { reason } => {
                let (lf, ll) = loc(name);
                push(&mut out, "verif.skipped", "warning", name, reason, &lf, ll);
            }
        }
    }
    for m in &report.missing {
        let lf = m.file.clone().unwrap_or(file.to_path_buf());
        push(
            &mut out,
            "verif.missing",
            "warning",
            &m.name,
            &format!("not checked: {m}"),
            &lf,
            Some(m.line),
        );
    }
    out.push_str("]}]}");
    println!("{out}");
}

/// A short machine label for one outcome.
fn outcome_label(outcome: &FnOutcome) -> &'static str {
    match outcome {
        FnOutcome::Verified { .. } => "verified",
        FnOutcome::Failed { .. } => "failed",
        FnOutcome::Incomplete { .. } => "incomplete",
        FnOutcome::Skipped { .. } => "skipped",
    }
}

/// Append `s` as a JSON string literal (quoted, with `"`, `\` and control
/// characters escaped).
fn json_str(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

/// One line per outcome, so the `match` lives in a single place.
fn describe(outcome: &FnOutcome) -> String {
    match outcome {
        FnOutcome::Verified { obligations, panics_ruled_out } => {
            format!("verified ({obligations} obligation(s), {panics_ruled_out} panic(s) ruled out)")
        }
        FnOutcome::Failed { kind, detail } => format!("FAILED: {kind} — {detail}"),
        FnOutcome::Incomplete { reasons, .. } => format!("incomplete: {}", reasons.join("; ")),
        FnOutcome::Skipped { reason } => format!("skipped: {reason}"),
    }
}
