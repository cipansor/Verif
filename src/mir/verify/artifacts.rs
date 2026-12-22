//! Built artifacts: which rlib a dependency resolves to, and whether the compiler accepts it.

use crate::mir::verify::json::{json_string_end, read_json_string};
use crate::mir::verify::manifest::extern_name;
use crate::mir::verify::options::{MirOptions, Profile};
use crate::mir::verify::toml::manifest_value;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::SystemTime;

/// The `deps/` and build-script `out/` directories of the profile *not* preferred.
#[cfg(feature = "std")]
pub(super) fn other_profile_dirs(target_dir: &Path, profile: Profile) -> Vec<PathBuf> {
    let prof = match profile {
        Profile::Debug => "release",
        Profile::Release => "debug",
    };
    let mut dirs = Vec::new();
    let prof_dir = target_dir.join(prof);
    if prof_dir.join("deps").is_dir() {
        dirs.push(prof_dir.join("deps"));
    }
    if let Ok(pkgs) = std::fs::read_dir(prof_dir.join("build")) {
        for pkg in pkgs.flatten() {
            if let Ok(hashes) = std::fs::read_dir(pkg.path()) {
                for h in hashes.flatten() {
                    let out = h.path().join("out");
                    if out.is_dir() {
                        dirs.push(out);
                    }
                }
            }
        }
    }
    dirs
}

/// One artifact per manifest dependency: the first directory that has a match
/// decides, and only within it does the newest win.
#[cfg(feature = "std")]
pub(super) fn select_artifacts(
    dirs: &[PathBuf],
    deps: &[(String, String)],
) -> Vec<(String, PathBuf)> {
    let mut externs: Vec<(String, PathBuf)> = Vec::new();
    for (key, pkg) in deps {
        // The extern name is the `[dependencies]` key (what the source `use`s); the
        // rlib is named after the *package* -- a renamed dep (`foo = { package =
        // "bar" }`) links `libbar-*.rlib` as `--extern foo=...`.
        let us = extern_name(key);
        let prefix = format!("lib{}-", extern_name(pkg));
        // The *first* directory that has an artifact decides, and only within it does
        // the newest win. A newest-across-directories race would let a stale release
        // build (or an older source revision) shadow the debug build the crate's own
        // `cargo build` just produced -- and a dependency's macros and `#[inline]`
        // bodies are part of the verified code, so the artifact has to be the one the
        // crate's build made, as closely as a filename scan can tell. `dirs` is
        // ordered debug-then-release, so the default profile wins a tie.
        let mut best: Option<(PathBuf, std::time::SystemTime)> = None;
        for d in dirs {
            best = newest_artifact(d, &prefix);
            if best.is_some() {
                break;
            }
        }
        if let Some((rlib, _)) = best {
            externs.push((us.clone(), rlib));
        }
    }
    externs
}

/// The newest `lib<package>-*.rlib`/`.rmeta` in one directory, if any.
///
/// Used per directory rather than across all of them: see the call site for why the
/// directory order, not a global timestamp, decides which build is used.
#[cfg(feature = "std")]
pub(super) fn newest_artifact(
    dir: &std::path::Path,
    prefix: &str,
) -> Option<(std::path::PathBuf, std::time::SystemTime)> {
    let mut best: Option<(std::path::PathBuf, std::time::SystemTime)> = None;
    for e in std::fs::read_dir(dir).ok()?.flatten() {
        let p = e.path();
        let Some(f) = p.file_name().and_then(|s| s.to_str()) else {
            continue;
        };
        if f.starts_with(prefix) && (f.ends_with(".rlib") || f.ends_with(".rmeta")) {
            if let Ok(mt) = std::fs::metadata(&p).and_then(|m| m.modified()) {
                if best.as_ref().map(|(_, b)| mt > *b).unwrap_or(true) {
                    best = Some((p, mt));
                }
            }
        }
    }
    best
}

/// The `cfg`s the crate's own build script printed, from Cargo's record of its
/// output.
///
/// Cargo runs the script and writes its stdout to `<target>/<profile>/build/<pkg>/
/// <hash>/run/stdout` (older Cargos: `output`); the `cargo:rustc-cfg=` lines are
/// the cfgs the real compilation gets. Only the *newest* record is used, because a
/// host and a target build can each have one and their cfgs can contradict
/// (`fast_arithmetic="32"` and `"64` would both become true).
pub(super) fn build_script_cfgs(text: &str, target_dir: &Path, profile: Profile) -> Vec<String> {
    let Some(pkg) = manifest_value(text, "package", "name") else {
        return Vec::new();
    };
    let pkg = pkg.trim();
    // The *preferred* profile's record decides, and a record that emits no
    // `cargo:rustc-cfg` is still a record: falling through to the other profile there
    // would give a release run a debug build script's flags, and a profile-gated
    // import could then resolve in a configuration Cargo never built.
    let other = match profile {
        Profile::Debug => Profile::Release,
        Profile::Release => Profile::Debug,
    };
    profile_record(pkg, target_dir, profile)
        .or_else(|| profile_record(pkg, target_dir, other))
        .unwrap_or_default()
}

/// One profile's newest build-script record for `pkg`: its `cargo:rustc-cfg` flags,
/// or `None` when that profile has no record at all (which is what lets a crate built
/// only in debug still resolve, while a flag-free release record stays flag-free).
#[cfg(feature = "std")]
fn profile_record(pkg: &str, target_dir: &Path, profile: Profile) -> Option<Vec<String>> {
    let dir_name = match profile {
        Profile::Debug => "debug",
        Profile::Release => "release",
    };
    let mut best: Option<(SystemTime, Vec<String>)> = None;
    {
        let entries = std::fs::read_dir(target_dir.join(dir_name).join("build")).ok()?;
        for pkg_dir in entries.flatten() {
            let name = pkg_dir.path();
            let Some(dir_name) = name.file_name().and_then(|s| s.to_str()) else {
                continue;
            };
            // Cargo's build directory is `build/<package>-<hash>`, and a *different*
            // package can share a name prefix (`foo` and `foo-sys`). Matching on
            // `starts_with("foo-")` therefore let `foo-sys`'s record answer for `foo`
            // -- and since a flag-free record now participates, that could erase
            // `foo`'s flags entirely rather than merely contradict them. The suffix
            // must be Cargo's hash: hexadecimal only.
            let owned = dir_name == pkg
                || dir_name.strip_prefix(pkg).and_then(|r| r.strip_prefix('-')).is_some_and(
                    |hash| hash.len() >= 8 && hash.chars().all(|c| c.is_ascii_hexdigit()),
                );
            if !owned {
                continue;
            }
            let Ok(hashes) = std::fs::read_dir(pkg_dir.path()) else { continue };
            for h in hashes.flatten() {
                for f in [h.path().join("run").join("stdout"), h.path().join("output")] {
                    let Ok(body) = std::fs::read_to_string(&f) else { continue };
                    let cfgs: Vec<String> = body
                        .lines()
                        .filter_map(|l| l.strip_prefix("cargo:rustc-cfg="))
                        .map(|c| c.trim().to_string())
                        .filter(|c| !c.is_empty())
                        .collect();
                    let mt = std::fs::metadata(&f)
                        .and_then(|m| m.modified())
                        .unwrap_or(SystemTime::UNIX_EPOCH);
                    if best.as_ref().map(|(b, _)| mt > *b).unwrap_or(true) {
                        best = Some((mt, cfgs));
                    }
                }
            }
        }
    }
    best.map(|(_, c)| c)
}

/// The target directory for `crate_root`: `CARGO_TARGET_DIR` if set (cargo's own
/// precedence), else what `cargo metadata` reports (a custom `[build] target-dir` or a
/// workspace's shared `target/`), else the conventional `<crate_root>/target`.
#[cfg(feature = "std")]
pub(super) fn target_dir_for(crate_root: &Path) -> PathBuf {
    if let Ok(t) = std::env::var("CARGO_TARGET_DIR") {
        if !t.is_empty() {
            return PathBuf::from(t);
        }
    }
    cargo_target_directory(crate_root).unwrap_or_else(|| crate_root.join("target"))
}

#[cfg(feature = "std")]
fn cargo_target_directory(crate_root: &Path) -> Option<PathBuf> {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let out = std::process::Command::new(cargo)
        .arg("metadata")
        .arg("--format-version=1")
        .arg("--no-deps")
        .current_dir(crate_root)
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    target_directory_from_metadata(&String::from_utf8_lossy(&out.stdout))
}

/// The `"target_directory":"…"` field of a `cargo metadata --format-version=1` blob,
/// with the JSON string escapes (`\\`, `\"`, `\n`, `\t`) decoded.
#[cfg(feature = "std")]
pub(super) fn target_directory_from_metadata(metadata: &str) -> Option<PathBuf> {
    // Read `target_directory` only from the **top-level** object. Cargo prints each
    // package's user-defined `[package.metadata]` before the root `target_directory`, so a
    // `target_directory` nested in a package's metadata would otherwise be found first --
    // and the dependency search would look in the wrong directory. Track the brace depth
    // (skipping string contents) and accept the key only at depth 1.
    let bytes = metadata.as_bytes();
    let mut depth = 0i32;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' => {
                let start = i + 1;
                // Scan to the next *unescaped* quote: a JSON string may contain `\"`,
                // and a `[`/`]`/`{`/`}` between two escaped quotes (in a package
                // description) would otherwise change the depth and hide the root
                // `target_directory`.
                let end = json_string_end(bytes, start)?;
                if depth == 1 && &metadata[start..end] == "target_directory" {
                    return read_json_string(bytes, end + 1);
                }
                // Not the key: skip the whole string (its contents hold no braces).
                i = end + 1;
            }
            b'{' | b'[' => {
                depth += 1;
                i += 1;
            }
            b'}' | b']' => {
                depth -= 1;
                i += 1;
            }
            _ => i += 1,
        }
    }
    None
}

/// A compiler *identity*, so two spellings of one compiler compare equal.
///
/// A path cannot answer this. `rustc` on `PATH` is usually a rustup **shim** -- a
/// symlink to `rustup` itself, which dispatches to a toolchain at run time -- so
/// `~/.cargo/bin/rustc` and
/// `~/.rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/rustc` are the same
/// compiler under two paths, and `std::fs::canonicalize` reports them as different
/// (it follows the symlink to `rustup`, not the toolchain `rustup` would dispatch
/// to). What decides whether an rlib's metadata is readable is the compiler's own
/// account of which build it is: `-vV`'s `commit-hash` and `host`. Two spellings of
/// one toolchain agree on both; two toolchains cannot.
///
/// A binary that cannot answer `-vV` falls back to its canonical path, which is the
/// best identity available and still separates two files.
pub(super) fn canonical_compiler(p: &str) -> String {
    commit_identity(p).unwrap_or_else(|| {
        std::fs::canonicalize(p)
            .map(|c| c.to_string_lossy().into_owned())
            .unwrap_or_else(|_| p.to_string())
    })
}

/// `commit-hash/host` from `rustc -vV`, when the binary answers.
///
/// `commit-hash` names the build and `host` the target its metadata is written for,
/// and both are read rather than the version banner: `1.100.0` names a release while
/// the commit names a build, and metadata compatibility follows the build.
fn commit_identity(p: &str) -> Option<String> {
    let out = Command::new(p).arg("-vV").output().ok()?;
    if !out.status.success() {
        return None;
    }
    let text = String::from_utf8(out.stdout).ok()?;
    let mut commit = None;
    let mut host = None;
    for line in text.lines() {
        if let Some(v) = line.strip_prefix("commit-hash: ") {
            commit = Some(v.trim());
        } else if let Some(v) = line.strip_prefix("host: ") {
            host = Some(v.trim());
        }
    }
    Some(format!("{}/{}", commit?, host?))
}

/// Refuse to emit with a compiler other than the one the externs were probed with.
///
/// The probe's answer is about the probing compiler only, so a mismatch is not a
/// weaker proof -- it is `E0514` on a usable crate, or a dropped extern and `E0432`.
/// The error names both compilers and the fix, because the alternative is a reader
/// debugging a compiler message about a program that is fine.
pub(super) fn check_probe_compiler(rustc: &str, opts: &MirOptions) -> Result<(), String> {
    let Some(probed) = opts.probed_with.as_deref() else {
        return Ok(());
    };
    let emitting = canonical_compiler(rustc);
    if emitting == probed {
        return Ok(());
    }
    Err(format!(
        "the externs were probed with `{probed}` but MIR would be emitted with `{emitting}`: \
         an rlib's metadata is compiler-specific, so probe and emit must name one compiler \
         -- pass the same `rustc` to `extern_options_with` and `verify_file_with_opts`"
    ))
}

/// Does `rustc` accept this extern? A one-line probe compiled to metadata: cheap,
/// toolchain-accurate, and the only way to tell a current rlib from a stale one
/// without parsing rustc's metadata format.
#[cfg(feature = "std")]
pub(super) fn extern_compiles(rustc: &str, opts: &MirOptions) -> bool {
    if opts.externs.is_empty() {
        return false;
    }
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("verif-extern-probe-{}-{seq}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let src = dir.join("probe.rs");
    let mut cmd = Command::new(rustc);
    cmd.arg("--edition=2021")
        .arg("--crate-type=lib")
        .arg("--emit=metadata")
        .arg("-o")
        .arg(dir.join("probe.rmeta"));
    // Every extern, not just the first (rustc can leave a later path unloaded until
    // used), and under a *synthetic* alias: an artifact named `core`/`std`/`alloc`
    // passed as `--extern core=…` would redirect the probe's implicit prelude lookup.
    // The real MIR emit keeps the real names, so only the probe is aliased.
    let mut crates = String::new();
    for (i, (_, p)) in opts.externs.iter().enumerate() {
        let syn = format!("__verif_probe_{i}");
        crates.push_str(&format!("extern crate {syn};\n"));
        cmd.arg("--extern").arg(format!("{syn}={}", p.display()));
    }
    for d in &opts.search_paths {
        cmd.arg("-L").arg(format!("dependency={}", d.display()));
    }
    // `no_std` so the probe does not inject `std` (a `panic_halt`-style dependency
    // would otherwise clash); the synthetic aliases keep `core` free for the prelude.
    let body = format!("#![no_std]\n#![allow(unused_extern_crates)]\n{crates}");
    if std::fs::write(&src, body).is_err() {
        return false;
    }
    let ok = cmd.arg(&src).output().map(|o| o.status.success()).unwrap_or(false);
    let _ = std::fs::remove_dir_all(&dir);
    ok
}

/// The directories a build script's dependency artifacts live in.
///
/// `$OUT_DIR` is `<target>/<profile>/build/<pkg>/<hash>/out` -- but the number of
/// components between `build` and `out` is Cargo's business, not ours, so this
/// walks up to the directory *named* `build` rather than counting levels. The
/// artifacts then sit in `<profile>/deps` and in every `<profile>/build/<dep>/*/out`
/// beside it. A depth-based walk broke the first time Cargo nested a package
/// directory under `build/`, which is why this one is structural.
///
/// **Under cross-compilation the profile directory in `OUT_DIR` is the wrong one.**
/// `OUT_DIR` belongs to the package being built, so for `--target <triple>` it sits
/// under `target/<triple>/<profile>/`, while a *build dependency* is compiled for the
/// **host** and lands in `target/<profile>/`. The frontend's `rustc` runs on the
/// host too, so only the host artifact can pass its probe -- searching the target
/// directory finds rlibs for the wrong machine, every candidate fails, and
/// `extern_options` returns `None` even though the usable rlib exists. So when
/// `HOST != TARGET` the host profile directory is added, derived from the target
/// profile directory by replacing the triple component. The target directory is kept
/// as well: it costs one failed probe and it is what a non-cross build uses.
#[cfg(feature = "std")]
pub(super) fn build_script_roots() -> Option<Vec<PathBuf>> {
    let out = PathBuf::from(std::env::var("OUT_DIR").ok()?);
    let host = std::env::var("HOST").ok();
    let target = std::env::var("TARGET").ok();
    build_script_roots_from(&out, host.as_deref(), target.as_deref())
}

/// The pure core of [`build_script_roots`]: no environment, no globals.
///
/// Split out so the cross-compilation layout can be tested by passing paths and
/// names directly. The first version of the test set `OUT_DIR`/`HOST`/`TARGET` with
/// `std::env::set_var`, which needs an `unsafe` block on edition 2024 -- and gate 17
/// pins the number of `unsafe` blocks in `src/`, so a test must not need one. Making
/// the logic a function of its inputs is the fix that keeps the surface at two.
pub(super) fn build_script_roots_from(
    out: &std::path::Path,
    host: Option<&str>,
    target: Option<&str>,
) -> Option<Vec<PathBuf>> {
    let build_dir = out.ancestors().find(|a| a.file_name().is_some_and(|n| n == "build"))?;
    let profile = build_dir.parent()?;
    let mut roots = vec![profile.join("deps")];
    collect_outs(build_dir, &mut roots);
    // `target/<triple>/<profile>` -> `target/<profile>`, but only when the triple
    // component is really there (a host build has `target/<profile>` already).
    if let (Some(h), Some(t)) = (host, target) {
        if h != t {
            if let (Some(triple_dir), Some(root)) =
                (profile.parent(), profile.parent().and_then(|p| p.parent()))
            {
                if triple_dir.file_name().is_some_and(|n| n == t) {
                    if let Some(name) = profile.file_name() {
                        let host_profile = root.join(name);
                        roots.push(host_profile.join("deps"));
                        collect_outs(&host_profile.join("build"), &mut roots);
                    }
                }
            }
        }
    }
    roots.retain(|r| r.is_dir());
    if roots.is_empty() { None } else { Some(roots) }
}

/// Add every `<build>/<dep>/<hash>/out` directory under `build_dir` to `roots`.
fn collect_outs(build_dir: &std::path::Path, roots: &mut Vec<PathBuf>) {
    if let Ok(entries) = std::fs::read_dir(build_dir) {
        for e in entries.flatten() {
            if let Ok(inner) = std::fs::read_dir(e.path()) {
                for i in inner.flatten() {
                    roots.push(i.path().join("out"));
                }
            }
        }
    }
}
