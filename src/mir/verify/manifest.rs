//! Facts a crate's manifests state: names, features, dependencies, workspace, profile.

use crate::mir::verify::options::Profile;
use crate::mir::verify::toml::{
    bracket_delta, entry_names, manifest_value, normalise_table_path, quoted_items, quoted_strings,
    strip_toml_comment, unquote_toml_key,
};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// The crate's own name, as Cargo spells it: `[lib] name` when declared, else the
/// package name with hyphens turned into underscores.
///
/// `rustc` would otherwise derive the name from the file stem (`lib` for
/// `src/lib.rs`), which is not the crate's name -- and a crate whose source says
/// `#![no_mangle]` or reads `env!("CARGO_CRATE_NAME")` would see the wrong one.
pub(super) fn lib_crate_name(text: &str) -> Option<String> {
    let name =
        manifest_value(text, "lib", "name").or_else(|| manifest_value(text, "package", "name"))?;
    let name = name.trim();
    if name.is_empty() { None } else { Some(name.replace('-', "_")) }
}

/// The `CARGO_PKG_*` / `CARGO_MANIFEST_*` variables Cargo exports to the compiler.
///
/// A crate that reads one with `env!` does not compile without it, and these are
/// ordinary in published code (`env!("CARGO_PKG_VERSION")`). The values come from
/// the manifest, which is the same source Cargo reads, so they agree with the
/// artifact's. A key the manifest does not set becomes the empty string, as Cargo
/// does -- an absent variable would be a compile error instead.
pub(super) fn package_env(
    manifest: &Path,
    text: &str,
    crate_name: Option<&str>,
) -> Vec<(String, String)> {
    let pkg = |k: &str| manifest_value(text, "package", k).unwrap_or_default();
    let version = pkg("version");
    let (core, pre) = version
        .split_once('-')
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .unwrap_or_else(|| (version.clone(), String::new()));
    let mut parts = core.split('.');
    let mut next = || parts.next().unwrap_or("").to_string();
    let mut out = vec![
        ("CARGO_PKG_NAME".to_string(), pkg("name")),
        ("CARGO_PKG_VERSION".to_string(), version),
        ("CARGO_PKG_VERSION_MAJOR".to_string(), next()),
        ("CARGO_PKG_VERSION_MINOR".to_string(), next()),
        ("CARGO_PKG_VERSION_PATCH".to_string(), next()),
        ("CARGO_PKG_VERSION_PRE".to_string(), pre),
    ];
    for (env, key) in [
        ("CARGO_PKG_AUTHORS", "authors"),
        ("CARGO_PKG_DESCRIPTION", "description"),
        ("CARGO_PKG_HOMEPAGE", "homepage"),
        ("CARGO_PKG_REPOSITORY", "repository"),
        ("CARGO_PKG_LICENSE", "license"),
        ("CARGO_PKG_LICENSE_FILE", "license-file"),
        ("CARGO_PKG_RUST_VERSION", "rust-version"),
        ("CARGO_PKG_README", "readme"),
    ] {
        out.push((env.to_string(), pkg(key)));
    }
    if let Some(dir) = manifest.parent() {
        out.push(("CARGO_MANIFEST_DIR".to_string(), dir.display().to_string()));
    }
    out.push(("CARGO_MANIFEST_PATH".to_string(), manifest.display().to_string()));
    if let Some(n) = crate_name {
        out.push(("CARGO_CRATE_NAME".to_string(), n.to_string()));
    }
    out
}

/// The `[features]` table as `(name, items)` pairs.
///
/// A focused reader, like [`manifest_value`]: it joins a multi-line array (Cargo
/// publishes one) and splits on top-level commas, but it does not evaluate
/// anything. An entry it cannot read is skipped rather than guessed, which loses
/// a feature name and leaves the compile error naming it.
fn feature_table(text: &str) -> Vec<(String, Vec<String>)> {
    let mut out = Vec::new();
    let mut in_features = false;
    let mut pending = String::new();
    let mut depth = 0i32;
    for raw in text.lines() {
        let line = strip_toml_comment(raw).trim();
        if depth == 0 && line.starts_with('[') {
            in_features = line.trim_start_matches('[').trim_end_matches(']').trim() == "features";
            continue;
        }
        if !in_features || line.is_empty() {
            continue;
        }
        if !pending.is_empty() {
            pending.push(' ');
        }
        pending.push_str(line);
        depth += bracket_delta(line);
        if depth > 0 {
            continue;
        }
        if let Some((k, v)) = pending.split_once('=') {
            let name = unquote_toml_key(k.trim());
            if !name.is_empty() {
                out.push((name.to_string(), quoted_items(v)));
            }
        }
        pending.clear();
        depth = 0;
    }
    out
}

/// The feature names Cargo enables for a plain `cargo build`, i.e. the `default`
/// feature and everything it reaches transitively.
///
/// A plain name is a feature of *this* crate (or an implicit feature named after an
/// optional dependency). `dep/feat` enables a feature on a dependency and, unless
/// written `dep?/feat`, the dependency itself -- whose implicit feature Cargo also
/// passes as a `cfg`. Emitting a `cfg` for a name nothing declares is harmless but
/// noisy under a crate's `#![deny(warnings)]`, so only known names are emitted.
pub(super) fn enabled_features(text: &str) -> Vec<String> {
    let table = feature_table(text);
    let optional = optional_dependencies(text);
    let known = |name: &str| table.iter().any(|(n, _)| n == name);
    let items_of = |name: &str| table.iter().find(|(n, _)| n == name).map(|(_, v)| v.clone());
    let mut enabled: BTreeSet<String> = BTreeSet::new();
    let mut stack: Vec<String> = Vec::new();
    if known("default") {
        enabled.insert("default".to_string());
        stack.extend(items_of("default").unwrap_or_default());
    }
    while let Some(item) = stack.pop() {
        if let Some((dep, _)) = item.split_once('/') {
            let dep = dep.trim_end_matches('?');
            if !item.contains("?/")
                && (known(dep) || optional.iter().any(|d| d == dep))
                && enabled.insert(dep.to_string())
            {
                stack.extend(items_of(dep).unwrap_or_default());
            }
            continue;
        }
        if !known(&item) && !optional.contains(&item) {
            continue;
        }
        if enabled.insert(item.clone()) {
            stack.extend(items_of(&item).unwrap_or_default());
        }
    }
    enabled.into_iter().collect()
}

/// The dependency names declared `optional = true`, which Cargo turns into implicit
/// features of the same name.
fn optional_dependencies(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut in_deps = false;
    let mut sub_table: Option<String> = None;
    for raw in text.lines() {
        let line = strip_toml_comment(raw).trim();
        if line.is_empty() {
            continue;
        }
        if let Some(inner) = line.strip_prefix('[').and_then(|l| l.strip_suffix(']')) {
            let inner = inner.trim();
            in_deps = inner == "dependencies";
            sub_table =
                inner.strip_prefix("dependencies.").map(|n| unquote_toml_key(n.trim()).to_string());
            continue;
        }
        if in_deps {
            if let Some((k, v)) = line.split_once('=') {
                if v.contains("optional") && v.contains("true") {
                    out.push(unquote_toml_key(k.trim()).to_string());
                }
            }
        } else if let Some(name) = &sub_table {
            if line.starts_with("optional")
                && line.split_once('=').map(|(_, v)| v.trim() == "true").unwrap_or(false)
            {
                out.push(name.clone());
            }
        }
    }
    out
}

/// The crate names in a manifest's `[dependencies]` table. Handles `name = "1"`,
/// `name = { … }`, and the `[dependencies.name]` sub-table form; skips dev and build
/// dependencies, which the verified source does not link.
///
/// The extern name is a dependency's manifest key: Rust spells a crate with
/// underscores, so a hyphenated key (`embedded-hal`) becomes the extern
/// `embedded_hal`. A hyphenated `--extern embedded-hal=...` names nothing the source
/// can `use`.
pub(super) fn extern_name(dep: &str) -> String {
    dep.replace('-', "_")
}

#[cfg(test)]
pub(super) fn dependency_names(text: &str) -> Vec<String> {
    dependency_packages(text).into_iter().map(|(k, _)| k).collect()
}

/// The `[dependencies]` table as `(extern_key, package_name)` pairs.
///
/// The extern name is the manifest key (what the source `use`s); the *package* is what
/// the rlib is named after. For a plain dependency the two agree; for a renamed one
/// (`foo = { package = "bar" }`) they differ, and the rlib is `libbar-*.rlib` linked as
/// `--extern foo=...`. Reading only the key searched for `libfoo-*.rlib`, found nothing,
/// and dropped the extern -- a lost proof for any renamed dependency.
pub(super) fn dependency_packages(text: &str) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = Vec::new();
    let mut in_deps = false;
    for raw in text.lines() {
        let line = strip_toml_comment(raw).trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') {
            let inner = line.trim_start_matches('[').trim_end_matches(']').trim();
            in_deps = inner == "dependencies";
            if let Some(rest) = inner.strip_prefix("dependencies.") {
                let name = rest.trim().trim_matches('"').trim_matches('\'').trim();
                if !name.is_empty() {
                    out.push((name.to_string(), name.to_string()));
                }
                in_deps = false;
            }
            continue;
        }
        if in_deps {
            if let Some(eq) = line.find('=') {
                let name = line[..eq]
                    .split('.')
                    .next()
                    .unwrap_or("")
                    .trim()
                    .trim_matches('"')
                    .trim_matches('\'')
                    .trim();
                if !name.is_empty() {
                    let pkg = rename_target(&line[eq + 1..]).unwrap_or_else(|| name.to_string());
                    out.push((name.to_string(), pkg));
                }
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

/// The `package = "name"` of a renamed dependency's inline table, or `None`. The
/// `package` word must be a standalone key (preceded by `{`, `,` or whitespace, not a
/// letter) so a value that merely contains `package` is not misread.
fn rename_target(value: &str) -> Option<String> {
    let bytes = value.as_bytes();
    let mut from = 0;
    while let Some(rel) = value[from..].find("package") {
        let at = from + rel;
        let boundary = at == 0 || !bytes[at - 1].is_ascii_alphanumeric() && bytes[at - 1] != b'_';
        if boundary {
            let after = value[at + "package".len()..].trim_start();
            if let Some(after) = after.strip_prefix('=') {
                let after = after.trim_start();
                for q in ['"', '\''] {
                    if let Some(rest) = after.strip_prefix(q) {
                        if let Some(end) = rest.find(q) {
                            return Some(rest[..end].to_string());
                        }
                    }
                }
            }
        }
        from = at + "package".len();
    }
    None
}

/// Whether a manifest declares a `[package]` table.
///
/// This is the tell between "a package that omitted `edition`" (Cargo's 2015
/// default applies) and "a manifest with no package" (nothing to default).
pub(super) fn declares_package(text: &str) -> bool {
    text.lines().any(|raw| {
        let line = strip_toml_comment(raw).trim();
        line.strip_prefix('[')
            .and_then(|l| l.strip_suffix(']'))
            .map(|inner| inner.trim() == "package")
            .unwrap_or(false)
    })
}

/// The nearest `Cargo.toml` at or above `file`, if any.
pub(super) fn nearest_manifest(file: &Path) -> Option<PathBuf> {
    // The *lexical* absolute path, never the canonical one: `canonicalize` resolves
    // symlinks and, on Windows, adds the extended-length `\\?\` prefix, so the path
    // handed to the profile logic would no longer match a `members`/`exclude` entry
    // the way Cargo matches it (measured: Cargo honours an exclusion that spells the
    // path the caller used, symlink and all).
    let abs = absolute(file);
    let mut dir: Option<&Path> = abs.parent();
    while let Some(d) = dir {
        let candidate = d.join("Cargo.toml");
        if candidate.is_file() {
            return Some(candidate);
        }
        dir = d.parent();
    }
    None
}

/// The workspace root for a member manifest.
///
/// Cargo's `package.workspace` key names the root explicitly, and it may point
/// *outside* the member's ancestor chain (`workspace = "../ws"`), so it is
/// resolved first: searching ancestors only would fail a valid workspace member
/// whose root is not above it. When the key is absent, the root is the nearest
/// ancestor manifest that declares `[workspace]`.
pub(super) fn workspace_root(manifest: &Path, text: &str) -> Option<PathBuf> {
    if let Some(rel) = manifest_value(text, "package", "workspace") {
        if rel != "workspace" {
            let dir = manifest.parent()?;
            let candidate = dir.join(rel).join("Cargo.toml");
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    let mut dir = manifest.parent()?;
    loop {
        let candidate = dir.join("Cargo.toml");
        if candidate.is_file() {
            let text = std::fs::read_to_string(&candidate).ok()?;
            if text.lines().any(|l| l.trim().starts_with("[workspace")) {
                return Some(candidate);
            }
        }
        dir = dir.parent()?;
    }
}

/// Cargo's effective `(overflow-checks, debug-assertions)` for a profile.
///
/// The precedence is Cargo's own, and every step is a way to verify a program that
/// does not exist if it is skipped:
///
/// 1. the profile's defaults -- on/on for `dev`, off/off for `release`;
/// 2. the workspace-wide `[profile.<name>]` table, read from the *workspace root*
///    (Cargo ignores a member's own profile table);
/// 3. a per-package override, `[profile.<name>.package.<pkg>]`, which Cargo applies
///    ahead of the workspace-wide value for *that* package. The package is the one
///    being verified -- its own manifest's name -- never the root's, or a root
///    package's override would be applied to every member.
///
/// `[profile.<name>.package."*"]` is deliberately *not* consulted: Cargo applies the
/// wildcard to **dependencies**, not to the workspace's own members, and the crate
/// being verified is always its own workspace's member. Applying it would verify a
/// member with wrapping arithmetic where Cargo panics.
///
/// An unreadable value falls back to the step below it, never to a guess, and the two
/// keys are independent.
#[cfg(feature = "std")]
pub(super) fn profile_settings(text: &str, manifest: &Path, profile: Profile) -> (bool, bool) {
    let (table, defaults) = match profile {
        Profile::Debug => ("profile.dev", (true, true)),
        Profile::Release => ("profile.release", (false, false)),
    };
    let (_root, root_text) = profile_source(manifest, text);
    // The verified package's own identity: `[profile.*.package.<name>]` and its
    // version-qualified spelling (`foo:1.2.3`) are selected by it.
    let pkg = manifest_value(text, "package", "name").map(|n| n.trim().to_string());
    // `version.workspace = true` reads back as the *inheritance* sentinel, not a
    // version -- resolving the selector with the literal `workspace` as the version
    // matched nothing, so an override keyed on the real version was dropped.
    let version = match manifest_value(text, "package", "version").map(|v| v.trim().to_string()) {
        Some(v) if v == "workspace" => {
            manifest_value(&root_text, "workspace.package", "version").map(|v| v.trim().to_string())
        }
        other => other,
    };
    let bool_of = |v: Option<String>| match v?.as_str() {
        "true" => Some(true),
        "false" => Some(false),
        _ => None,
    };
    let read = |key: &str| -> Option<bool> {
        if let Some(pkg) = &pkg {
            let mut owners = Vec::new();
            if let Some(v) = &version {
                if !v.is_empty() {
                    // Cargo's profile table spells a versioned selector `name:1.2.3`,
                    // and a *package ID* spells it `name@1.2.3`; both name the same
                    // package, so both are looked up before the unversioned entry.
                    owners.push(format!("{pkg}:{v}"));
                    owners.push(format!("{pkg}@{v}"));
                }
            }
            owners.push(pkg.clone());
            for owner in owners {
                let t = format!("{table}.package.{owner}");
                if let Some(v) = bool_of(manifest_value(&root_text, &t, key)) {
                    return Some(v);
                }
            }
        }
        bool_of(manifest_value(&root_text, table, key))
    };
    (read("overflow-checks").unwrap_or(defaults.0), read("debug-assertions").unwrap_or(defaults.1))
}

/// The manifest whose `[profile.*]` tables Cargo uses for `manifest`: the workspace
/// root when the crate is a *member* of one, else the crate's own.
///
/// Membership matters, not ancestry. A crate inside a workspace directory that the
/// workspace `exclude`s is built standalone by Cargo, with its own profile -- so
/// taking the ancestor's table would verify it under settings its build never uses
/// (measured: a parent's `overflow-checks = false` hid a panic the excluded crate
/// keeps).
#[cfg(feature = "std")]
fn profile_source(manifest: &Path, text: &str) -> (PathBuf, String) {
    let is_root = text.lines().any(|l| l.trim().starts_with("[workspace"));
    if !is_root {
        // Membership is a *lexical* question: Cargo compares the path it was given
        // against the entry, so both sides must be in one spelling (see
        // `nearest_manifest`).
        let lexical = absolute(manifest);
        if let Some(root) = workspace_root(&lexical, text) {
            if let Ok(root_text) = std::fs::read_to_string(&root) {
                let member = match (lexical.parent(), root.parent()) {
                    (Some(dir), Some(root_dir)) => workspace_has_member(&root_text, root_dir, dir),
                    _ => true,
                };
                if member {
                    return (root, root_text);
                }
            }
        }
    }
    (manifest.to_path_buf(), text.to_string())
}

/// Cargo's membership answer for the crate at `crate_dir`, from the workspace root's
/// `[workspace]` table.
///
/// The rules are Cargo's and each one is a defect if taken from the wrong list:
///
/// * only the **`[workspace]`** table participates -- `[package] exclude` chooses
///   *published files*, so reading it would drop the root's profile for a member that
///   merely excludes a directory from its `.crate`;
/// * an explicit literal **`members`** entry wins over an `exclude` entry;
/// * `exclude` entries are **literal paths**, not globs (unlike `members`), so
///   `exclude = ["tools/*"]` excludes nothing;
/// * an array may hold several entries on one line and may span lines.
#[cfg(feature = "std")]
fn workspace_has_member(root_text: &str, root_dir: &Path, crate_dir: &Path) -> bool {
    if crate_dir.strip_prefix(root_dir).is_err() {
        return true;
    }
    let (members, excludes) = workspace_lists(root_text);
    if members.iter().any(|m| entry_names(root_dir, m, crate_dir)) {
        return true;
    }
    !excludes.iter().any(|e| entry_names(root_dir, e, crate_dir))
}

/// The `[workspace]` table's `members` and `exclude` lists.
#[cfg(feature = "std")]
fn workspace_lists(root_text: &str) -> (Vec<String>, Vec<String>) {
    let mut members = Vec::new();
    let mut excludes = Vec::new();
    let mut table = String::new();
    let mut array: Option<bool> = None; // Some(true) = members, Some(false) = exclude
    for raw in root_text.lines() {
        let line = strip_toml_comment(raw).trim();
        if line.is_empty() {
            continue;
        }
        if let Some(inner) = line.strip_prefix('[').and_then(|l| l.strip_suffix(']')) {
            // A new table ends any unterminated array.
            array = None;
            table = normalise_table_path(inner);
            continue;
        }
        match array {
            Some(is_members) => {
                let out = if is_members { &mut members } else { &mut excludes };
                quoted_strings(line, out);
                if line.contains(']') {
                    array = None;
                }
            }
            None => {
                if table != "workspace" {
                    continue;
                }
                for (key, is_members) in [("members", true), ("exclude", false)] {
                    let Some(rest) = line.strip_prefix(key) else { continue };
                    let Some(rest) = rest.trim_start().strip_prefix('=') else { continue };
                    let out = if is_members { &mut members } else { &mut excludes };
                    quoted_strings(rest, out);
                    if !rest.contains(']') {
                        array = Some(is_members);
                    }
                    break;
                }
            }
        }
    }
    (members, excludes)
}

/// `p` as an absolute path in the spelling the caller used -- no symlink resolution,
/// no Windows verbatim prefix, `..` left alone.
fn absolute(p: &Path) -> PathBuf {
    if p.is_absolute() {
        p.to_path_buf()
    } else {
        std::env::current_dir().map(|cwd| cwd.join(p)).unwrap_or_else(|_| p.to_path_buf())
    }
}
