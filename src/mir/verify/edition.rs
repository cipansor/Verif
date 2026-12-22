//! The Rust edition a file is compiled under, from its own manifest.

use crate::mir::verify::manifest::{declares_package, nearest_manifest, workspace_root};
use crate::mir::verify::toml::manifest_value;
use std::path::Path;

/// The Rust edition a file is compiled under.
///
/// The frontend has to compile *the program the user ships*, and that program's
/// edition lives in its `Cargo.toml`. Pinning one edition unconditionally is the
/// mistake this type exists to fix: `--edition=2024` refuses a valid 2021 crate
/// (`extern "C" { … }` must be `unsafe` there) and lowers some code differently
/// from the edition that ships, so a verdict could be about a program nobody
/// built. The edition is therefore *resolved* (see [`resolve_edition`]), never
/// assumed, and it is recorded on every report.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Edition {
    /// Rust 2015, `rustc`'s own default.
    Rust2015,
    /// Rust 2018.
    Rust2018,
    /// Rust 2021.
    Rust2021,
    /// Rust 2024, the crate's own edition.
    Rust2024,
}

impl Edition {
    /// The spelling `rustc --edition=` takes.
    pub fn as_str(self) -> &'static str {
        match self {
            Edition::Rust2015 => "2015",
            Edition::Rust2018 => "2018",
            Edition::Rust2021 => "2021",
            Edition::Rust2024 => "2024",
        }
    }

    /// Parse a manifest or override spelling.
    ///
    /// Only the four numeric forms are accepted, so a typo is an error rather
    /// than a silent fallback to an edition the program does not use.
    pub fn parse(s: &str) -> Option<Edition> {
        match s.trim() {
            "2015" => Some(Edition::Rust2015),
            "2018" => Some(Edition::Rust2018),
            "2021" => Some(Edition::Rust2021),
            "2024" => Some(Edition::Rust2024),
            _ => None,
        }
    }
}

impl std::fmt::Display for Edition {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "edition {}", self.as_str())
    }
}

/// Resolve the edition to compile `file` under: explicit first, then
/// `VERIF_EDITION`, then the nearest `Cargo.toml`.
///
/// There is deliberately no silent default for a *loose* file -- a `.rs` with no
/// manifest above it has no crate edition to infer, and compiling it under an
/// edition the program does not use is the exact mismatch this resolution removes.
/// A real package, however, *does* have a default: Cargo assigns edition 2015 to a
/// `[package]` that omits `edition`, so a manifest that declares a package without
/// the key resolves to 2015 rather than to an error. The two are different
/// questions -- "what edition is this crate?" and "what edition is this file?" --
/// and only the second has no answer.
pub fn resolve_edition(file: &Path, explicit: Option<Edition>) -> Result<Edition, String> {
    if let Some(e) = explicit {
        return Ok(e);
    }
    if let Ok(v) = std::env::var("VERIF_EDITION") {
        if !v.is_empty() {
            return Edition::parse(&v).ok_or_else(|| {
                format!(
                    "VERIF_EDITION is `{v}`, which is not an edition; use 2015, 2018, 2021 or 2024"
                )
            });
        }
    }
    if let Some(e) = edition_from_manifest(file) {
        return Ok(e);
    }
    Err(format!(
        "no Rust edition for {}: it has no `Cargo.toml` and `VERIF_EDITION` is unset. The \
         edition is what the program is compiled under, so it is never guessed -- set \
         `VERIF_EDITION` to 2015, 2018, 2021 or 2024",
        file.display()
    ))
}

/// The edition a file's crate declares, read from the nearest `Cargo.toml`.
///
/// `package.edition` is read directly; `edition.workspace = true` (or
/// `edition = { workspace = true }`) is resolved against the workspace root's
/// `[workspace.package]`. A `[package]` that *omits* `edition` resolves to 2015,
/// which is Cargo's default for a package that does not state one -- so a valid
/// 2015 package is verified, not refused. A manifest the reader cannot parse
/// yields `None`, so the caller reports "no edition" rather than a wrong one.
///
/// Public because it is the manifest half of [`resolve_edition`]: a caller may
/// want to ask what a manifest declares without the environment fallbacks.
pub fn edition_from_manifest(file: &Path) -> Option<Edition> {
    let manifest = nearest_manifest(file)?;
    let text = std::fs::read_to_string(&manifest).ok()?;
    match manifest_value(&text, "package", "edition") {
        // `edition.workspace = true` / `edition = { workspace = true }`: the value
        // lives in the workspace root.
        Some(v) if v == "workspace" => {
            let root = workspace_root(&manifest, &text)?;
            let root_text = std::fs::read_to_string(&root).ok()?;
            Edition::parse(&manifest_value(&root_text, "workspace.package", "edition")?)
        }
        Some(v) => Edition::parse(&v),
        // No `edition` key. Cargo defaults a `[package]` to edition 2015, so a
        // real package resolves to 2015; a manifest with no `[package]` at all
        // (a pure virtual workspace) declares no crate, so it yields `None` and
        // the caller reports "no edition" as before.
        None => declares_package(&text).then_some(Edition::Rust2015),
    }
}
