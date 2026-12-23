//! The Rust edition a file is compiled under.

use crate::mir::verify::toml::{has_table, manifest_value};
use std::path::{Path, PathBuf};

/// The Rust edition a file is compiled under.
///
/// An edition changes what a program means and what it is lowered to, so a verdict is
/// about one edition, and which one is looked up and never assumed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Edition {
    /// Rust 2015, `rustc`'s own default.
    Rust2015,
    /// Rust 2018.
    Rust2018,
    /// Rust 2021.
    Rust2021,
    /// Rust 2024.
    Rust2024,
}

impl Edition {
    /// The spelling `rustc --edition` takes.
    pub fn as_str(self) -> &'static str {
        match self {
            Edition::Rust2015 => "2015",
            Edition::Rust2018 => "2018",
            Edition::Rust2021 => "2021",
            Edition::Rust2024 => "2024",
        }
    }

    /// Read that spelling.
    pub fn parse(s: &str) -> Option<Edition> {
        use Edition::*;
        [Rust2015, Rust2018, Rust2021, Rust2024].into_iter().find(|e| e.as_str() == s.trim())
    }
}

impl std::fmt::Display for Edition {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "edition {}", self.as_str())
    }
}

/// The edition to compile a file under: the one given, or `VERIF_EDITION`, or the one in
/// the nearest `Cargo.toml`. A file with none of them is an error.
pub fn resolve_edition(file: &Path, explicit: Option<Edition>) -> Result<Edition, String> {
    if let Some(e) = explicit {
        return Ok(e);
    }
    if let Some(v) = std::env::var("VERIF_EDITION").ok().filter(|v| !v.is_empty()) {
        return Edition::parse(&v).ok_or_else(|| {
            format!("VERIF_EDITION is `{v}`, which is not an edition; use 2015, 2018, 2021 or 2024")
        });
    }
    edition_from_manifest(file).ok_or_else(|| {
        format!(
            "no Rust edition for {}: no `Cargo.toml` above it says, and `VERIF_EDITION` is \
             not set. The program means what its edition says it does, so none is assumed: \
             set `VERIF_EDITION` to 2015, 2018, 2021 or 2024",
            file.display()
        )
    })
}

/// The edition of the package a file is in, or `None` when it is in none or its manifest
/// cannot be read. A package that does not say is in 2015, as it is for Cargo.
pub fn edition_from_manifest(file: &Path) -> Option<Edition> {
    let manifest = nearest_manifest(file)?;
    let text = std::fs::read_to_string(&manifest).ok()?;
    match manifest_value(&text, "package", "edition").as_deref() {
        Some("workspace") => {
            let root = std::fs::read_to_string(workspace_root(&manifest, &text)?).ok()?;
            Edition::parse(&manifest_value(&root, "workspace.package", "edition")?)
        }
        Some(v) => Edition::parse(v),
        None => has_table(&text, "package").then_some(Edition::Rust2015),
    }
}

fn nearest_manifest(file: &Path) -> Option<PathBuf> {
    let file = std::path::absolute(file).ok()?;
    file.ancestors().skip(1).map(|d| d.join("Cargo.toml")).find(|m| m.is_file())
}

/// The manifest a member inherits from: the one `package.workspace` points to, or the
/// nearest with a `[workspace]`, its own included.
fn workspace_root(manifest: &Path, text: &str) -> Option<PathBuf> {
    let dir = manifest.parent()?;
    if let Some(to) = manifest_value(text, "package", "workspace") {
        return Some(dir.join(to).join("Cargo.toml")).filter(|m| m.is_file());
    }
    dir.ancestors()
        .map(|d| d.join("Cargo.toml"))
        .find(|m| std::fs::read_to_string(m).is_ok_and(|text| has_table(&text, "workspace")))
}
