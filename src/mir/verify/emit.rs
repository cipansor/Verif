//! Running `rustc --emit=mir` and reading the dump back.

use crate::mir::verify::edition::{Edition, resolve_edition};
use crate::mir::verify::options::MirOptions;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Where the MIR text came from, so failures can say so.
#[derive(Clone, Debug)]
pub enum MirSource {
    /// `rustc --emit=mir` on this file.
    Emitted {
        /// The Rust source the MIR was emitted from.
        file: PathBuf,
        /// The MIR text `rustc` printed.
        mir: String,
    },
    /// A pre-generated dump, which lets a build without nightly reuse one.
    File(PathBuf),
    /// Dump text supplied directly, for tests.
    Inline(String),
}

/// The extra environment for `rustc` when the source declares a crate-level
/// `#![feature(…)]`.
///
/// A modelled shape may name a library method that is *stable* on the toolchain the
/// crate is built with but *unstable* on the MSRV floor -- the C6 corpus's
/// `cast_unsigned`/`cast_signed` (`integer_sign_cast`), `is_multiple_of`
/// (`unsigned_is_multiple_of`) and signed `midpoint` (`num_midpoint_signed`) are
/// stable from 1.87 and gated on 1.85. The corpus must compile on the floor (gate 14
/// runs the frontend's own suite against it), so it carries a `#![feature(…)]`
/// header, and `rustc` refuses a feature gate on a stable channel unless
/// `RUSTC_BOOTSTRAP` is set.
///
/// The bootstrap is scoped to a source that *declares* a feature, never set
/// globally: a file with no gate is compiled exactly as before, so this cannot
/// change the lowering of ordinary code. It is inert on current stable too, where
/// the features are already stable and the gate is a no-op warning.
fn bootstrap_env(file: &Path) -> Vec<(&'static str, &'static str)> {
    let declares_feature = std::fs::read_to_string(file)
        .map(|s| s.lines().any(|l| l.trim_start().starts_with("#![feature(")))
        .unwrap_or(false);
    if declares_feature { vec![("RUSTC_BOOTSTRAP", "1")] } else { Vec::new() }
}

/// Get MIR text for a Rust file, or explain why not.
///
/// `rustc --emit=mir` is a *stable* flag -- `-Zunpretty=mir` is the nightly-only
/// spelling, and this frontend deliberately does not use it, so the frontend runs
/// on the same stable compiler that builds the crate (checked down to the MSRV,
/// 1.85). The error is returned rather than papered over, because "the frontend
/// could not run" and "the code is wrong" must never be reported the same way.
///
/// The edition is *resolved*, never assumed: `VERIF_EDITION` first, then the
/// nearest `Cargo.toml`'s `package.edition`. A file with neither is an error,
/// because the edition changes the lowering -- `panic!("literal")` is one
/// diverging call under 2015 but an `Arguments` chain plus `std::rt::panic_fmt`
/// under 2024, and `extern "C" { … }` must be `unsafe` only from 2024 -- so a
/// verdict under the wrong edition would be about a program nobody built. See
/// [`resolve_edition`].
///
/// The compiler is taken from `VERIF_RUSTC` when set, and otherwise from
/// `rustc` on `PATH`. The dedicated variable exists so that pointing this tool at
/// a *different* compiler -- a nightly, or the rustc_public oracle's toolchain --
/// does not disturb the `rustc` that cargo is using to build the test suite;
/// setting `RUSTC` would do exactly that.
pub fn emit_mir(file: &Path) -> Result<String, String> {
    emit_mir_opts(file, &MirOptions::default()).map(|(text, _edition)| text)
}

/// [`emit_mir`] with the compiler named explicitly.
///
/// This exists so a test can point at a *specific* toolchain -- the MSRV, say, or
/// a nightly -- without mutating the process environment, which is a race when
/// tests run in parallel.
pub fn emit_mir_with(rustc: &str, file: &Path) -> Result<String, String> {
    emit_mir_with_opts(rustc, file, &MirOptions::default()).map(|(text, _edition)| text)
}

/// [`emit_mir`] with the run's options, returning the resolved edition too.
pub fn emit_mir_opts(file: &Path, opts: &MirOptions) -> Result<(String, Edition), String> {
    let rustc = std::env::var("VERIF_RUSTC").unwrap_or_else(|_| "rustc".into());
    emit_mir_with_opts(&rustc, file, opts)
}

/// [`emit_mir_with`] with the run's options, returning the resolved edition too.
///
/// The edition is resolved before `rustc` is invoked, so a file whose edition
/// cannot be determined fails with "no edition" rather than with a compiler error
/// about a program compiled under the wrong one.
pub fn emit_mir_with_opts(
    rustc: &str,
    file: &Path,
    opts: &MirOptions,
) -> Result<(String, Edition), String> {
    let edition = resolve_edition(file, opts.edition)?;
    // `rustc` writes its intermediate artifacts next to the output path, so the
    // output goes to a temp file rather than to `/dev/stdout` -- pointing it at
    // `/dev` makes rustc try to create a temp directory there and fail.
    // The name must be unique per *call*, not just per process: tests run in
    // parallel threads of one process, and a shared name means one test deletes
    // the file another is about to read.
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let out_path = std::env::temp_dir().join(format!(
        "verif-mir-{}-{}-{}.mir",
        std::process::id(),
        seq,
        file.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default()
    ));
    let mut cmd = Command::new(rustc);
    cmd.arg(format!("--edition={}", edition.as_str()))
        .arg("--crate-type=lib")
        .arg("--emit=mir")
        .arg("-o")
        .arg(&out_path);
    // An `--extern name=path` makes the crate nameable; the crate's own
    // dependencies are found through `-L dependency=` search paths, which the
    // caller supplies because only it knows where the artifacts live. Without the
    // search path the extern resolves and its *dependency* does not, and the error
    // names the inner crate rather than the one the caller asked for.
    for (name, path) in &opts.externs {
        cmd.arg("--extern").arg(format!("{}={}", name, path.display()));
    }
    for dir in &opts.search_paths {
        cmd.arg("-L").arg(format!("dependency={}", dir.display()));
    }
    for a in &opts.rustc_args {
        cmd.arg(a);
    }
    // Cargo's package metadata (`CARGO_PKG_VERSION`, `CARGO_MANIFEST_DIR`, …) is
    // part of the program: a crate that reads one with `env!` does not compile
    // without it. Set them on the child so the inherited environment is augmented
    // rather than replaced.
    for (k, v) in &opts.rustc_env {
        cmd.env(k, v);
    }
    let out = cmd
        .arg(file)
        .envs(bootstrap_env(file))
        .output()
        .map_err(|e| format!("could not run rustc: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "rustc failed on {} under {}: {}",
            file.display(),
            edition,
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let text = std::fs::read_to_string(&out_path).map_err(|e| {
        format!(
            "rustc produced no MIR for {} under {} ({e}); `--emit=mir` is stable, so this is a \
             missing output file rather than a toolchain problem",
            file.display(),
            edition
        )
    })?;
    let _ = std::fs::remove_file(&out_path);
    if text.trim().is_empty() {
        return Err(format!(
            "rustc produced empty MIR for {} under {}; `--emit=mir` is stable, so check the \
             file's crate type and that it defines an item with a body",
            file.display(),
            edition
        ));
    }
    Ok((text, edition))
}
