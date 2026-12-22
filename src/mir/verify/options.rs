//! What the frontend passes to `rustc`, and the cfg set that implies.

use crate::mir::verify::artifacts::{
    build_script_cfgs, build_script_roots, canonical_compiler, extern_compiles, other_profile_dirs,
    select_artifacts, target_dir_for,
};
use crate::mir::verify::edition::Edition;
use crate::mir::verify::manifest::{
    dependency_packages, enabled_features, lib_crate_name, nearest_manifest, package_env,
    profile_settings,
};
use std::path::{Path, PathBuf};

impl Default for MirOptions {
    /// Every field is empty, **including the exploration budget**: a wall-clock
    /// bound makes a *verdict* depend on the machine, so the library is
    /// deterministic by default and the whole-crate tools (`cargo verif`,
    /// `mir_coverage`) opt in with [`tool_time_budget`](crate::mir::verify::tool_time_budget). A caller who
    /// wants the guard asks for it; a caller who wants a reproducible number gets
    /// one without asking.
    fn default() -> Self {
        Self {
            time_budget: None,
            edition: None,
            externs: Vec::new(),
            search_paths: Vec::new(),
            probed_with: None,
            rustc_args: Vec::new(),
            rustc_env: Vec::new(),
            cache: None,
        }
    }
}

/// Options that shape a frontend run.
#[derive(Clone, Debug)]
pub struct MirOptions {
    /// How long one function may be explored before the run reports
    /// `Incomplete` rather than waiting it out.
    ///
    /// `None` (the default) means no budget: a *wall-clock* bound makes a verdict
    /// depend on the machine, so the library does not impose one. The whole-crate
    /// tools enable it with [`tool_time_budget`](crate::mir::verify::tool_time_budget), which reads
    /// `VERIF_TIME_BUDGET_MS` (`0` = none) and falls back to
    /// [`DEFAULT_TIME_BUDGET`](crate::mir::exec::DEFAULT_TIME_BUDGET). It only ever *loses* a proof.
    pub time_budget: Option<std::time::Duration>,
    /// The Rust edition to compile under.
    ///
    /// `None` resolves it: from the nearest `Cargo.toml`'s `package.edition`
    /// first, then `VERIF_EDITION`. A file with neither is an *error*, never a
    /// silent default -- see [`resolve_edition`](crate::mir::verify::resolve_edition).
    pub edition: Option<Edition>,
    /// Crates to make resolvable when `rustc` compiles the file, as
    /// `(crate name, rlib path)` pairs.
    ///
    /// This is what lets a source file *name* `verif` -- `use verif::spec;` above
    /// an in-code contract block -- compile at all. The frontend runs `rustc` on a
    /// single file with no Cargo graph behind it, so without an `--extern` entry
    /// every `use verif::…` is `E0432: unresolved import`.
    ///
    /// The paths are the caller's to find: a `build.rs` locates the rlib it is
    /// already linked against ([`extern_options`] does that), and a test passes a
    /// known artifact. The frontend deliberately does not guess a path, because a
    /// guessed rlib is either the wrong compiler's or the wrong features', and
    /// both surface as a compiler error about a program that is fine.
    pub externs: Vec<(String, PathBuf)>,
    /// Extra `-L dependency=` directories `rustc` searches when resolving an
    /// extern's own dependencies.
    ///
    /// An `--extern` names one crate; that crate's *transitive* dependencies are
    /// found only through a search path. `verif` depends on `verif-arithmetic`, so
    /// naming `verif` without a search path for `verif-arithmetic` resolves the
    /// outer crate and then fails on the inner one -- an error naming a crate the
    /// caller never mentioned. [`extern_options`] fills this in.
    pub search_paths: Vec<PathBuf>,
    /// The compiler the externs were *probed* with, when they came from
    /// [`extern_options`] or [`extern_options_with`].
    ///
    /// An rlib's metadata is compiler-specific, so the probe's answer is only about
    /// *that* compiler: a candidate it accepts is not thereby readable by another.
    /// Probing with one toolchain and emitting MIR with another therefore fails
    /// `E0514` -- or worse, silently drops the extern and reports `E0432` for a crate
    /// that is perfectly usable. Recording the probe compiler lets
    /// [`verify_file_with_opts`](crate::mir::verify::verify_file_with_opts) refuse the mismatch and name both, rather than
    /// leaving it to a compiler error about a program that is fine.
    ///
    /// `None` means "the caller supplied these by hand", which is not checked: a
    /// hand-built [`MirOptions`] may legitimately name a prebuilt rlib.
    pub probed_with: Option<String>,
    /// A directory for the proof cache (U7), or `None` to verify every run.
    ///
    /// When set, a function whose *decided* verdict (`Verified`/`Failed`) is already
    /// in the cache for this file's key is reused instead of re-verified. The key
    /// covers the MIR text, the source text, the edition and the engine hash, so any
    /// change to the program or the engine is a miss — never a stale hit. Only the
    /// library-side option is here; `cargo verif` sets it from `--cache`.
    pub cache: Option<PathBuf>,
    /// Extra arguments passed verbatim to the MIR-emitting `rustc` invocation.
    ///
    /// The `RUSTC_WRAPPER` entry point fills this with the *semantic* flags Cargo
    /// passes the real compilation -- `--cfg` and `--target` -- so the MIR it emits
    /// is the program Cargo is actually building. Without them, `cfg!(feature =
    /// "fast")` would evaluate to `false` during verification and `true` in the
    /// artifact, and the verifier could approve a contract the build violates (a
    /// false pass). Edition and `--extern` are handled separately (they are part of
    /// [`MirOptions`] proper).
    ///
    /// [`crate_options`] fills it too, from the crate's own manifest and build
    /// script, because `cargo verif --file src/lib.rs` is the *other* way a real
    /// crate reaches the frontend and it has no `RUSTC_WRAPPER` to borrow Cargo's
    /// flags from. A crates.io tarball publishes its dependencies as
    /// `[dependencies.foo]` tables and enables its default features through
    /// `[features]`, and `serde_json` refuses to compile without
    /// `--cfg feature="std"` -- so without this, every published crate failed
    /// `compile_error!` before a single function was read.
    pub rustc_args: Vec<String>,
    /// Environment variables the MIR-emitting `rustc` runs with, as
    /// `(name, value)` pairs.
    ///
    /// Cargo exports the package's metadata to the compiler (`CARGO_PKG_VERSION`
    /// and friends, `CARGO_MANIFEST_DIR`, `CARGO_CRATE_NAME`), and a crate that
    /// reads one with `env!` fails to compile without it. [`crate_options`] derives
    /// the set from the manifest, so a real crate compiles as it does under Cargo.
    /// A caller that needs nothing here leaves it empty; the process environment is
    /// inherited either way.
    pub rustc_env: Vec<(String, String)>,
}

/// Everything a build script needs to let its own source name a crate: the
/// `--extern` entry for `verif`, and the search paths its dependencies live on.
///
/// A `build.rs` is compiled against its `[build-dependencies]`, and Cargo lays those
/// artifacts out under the `build` directory above `$OUT_DIR`. This finds
/// `lib<name>-<hash>.rlib` there and returns it together with the directories the
/// crate's own dependencies live in, so [`MirOptions`] can name `verif` *and*
/// resolve `verif-arithmetic` through it.
///
/// **Two rlibs for one crate name is normal, not an error.** Cargo builds a crate
/// once per unit, so a crate that is both a `[dependencies]` and a
/// `[build-dependencies]` entry (which is what the zero-cost recipe is) has two
/// rlibs of the same name. They are interchangeable for the one job this needs --
/// resolving the crate name so `use verif::spec;` parses -- but they are not
/// interchangeable across *toolchains*, so the choice is **verified rather than
/// guessed**: each candidate in turn is handed to `rustc` on a one-line probe, and
/// the first that compiles is the one returned. A stale rlib from another compiler
/// fails the probe (`E0514`) and the next candidate is tried. `None` means no
/// candidate compiled, which the caller turns into a skipped verification rather
/// than a wrong one.
///
/// The typical `build.rs`:
///
/// ```ignore
/// let opts = verif::mir::verify::extern_options("verif").unwrap_or_default();
/// let report = verif::mir::verify::verify_file_with_opts("rustc", Path::new("src/lib.rs"), &[], &opts)?;
/// ```
#[cfg(feature = "std")]
pub fn extern_options(name: &str) -> Option<MirOptions> {
    // The probe must use the compiler that will *consume* the rlib, which is the
    // MIR emitter -- so this resolves the same way [`verify_file_opts`] does. A
    // rlib's metadata is compiler-specific: an rlib the producing compiler accepts
    // is not thereby acceptable to a different one, so probing with any compiler
    // but the emitter only proves the wrong thing. When the emitter names another
    // toolchain, a candidate it cannot read fails the probe (`E0514`) and the next
    // is tried; `None` then means "no rlib this emitter can read", which is the
    // honest answer. A caller whose emitter is not `VERIF_RUSTC` must use
    // [`extern_options_with`] so lookup and emission name one compiler.
    let rustc = std::env::var("VERIF_RUSTC").unwrap_or_else(|_| "rustc".into());
    extern_options_with(&rustc, name)
}

/// [`extern_options`] with the compiler named explicitly.
///
/// The rlib returned is the one **this** compiler accepts, so the caller must pass
/// the same compiler to [`verify_file_with_opts`](crate::mir::verify::verify_file_with_opts)/[`emit_mir_with_opts`](crate::mir::verify::emit_mir_with_opts). Use this
/// when the emitter is chosen by the caller rather than by `VERIF_RUSTC` -- a test
/// that pins a specific toolchain, or a build script that resolved its own
/// `rustc`. Mixing the two (probe with one compiler, emit with another) is the
/// `E0514` failure this parameter exists to prevent.
#[cfg(feature = "std")]
pub fn extern_options_with(rustc: &str, name: &str) -> Option<MirOptions> {
    let roots = build_script_roots()?;
    let prefix = format!("lib{}-", name.replace('-', "_"));
    let mut found: Vec<PathBuf> = Vec::new();
    for root in &roots {
        let Ok(entries) = std::fs::read_dir(root) else {
            continue;
        };
        for e in entries.flatten() {
            let p = e.path();
            let Some(f) = p.file_name().and_then(|s| s.to_str()) else {
                continue;
            };
            if f.starts_with(&prefix) && (f.ends_with(".rlib") || f.ends_with(".rmeta")) {
                found.push(p);
            }
        }
    }
    found.sort();
    found.dedup();
    // Newest first, so a stale artifact from an earlier build is tried last.
    found.sort_by_key(|p| std::cmp::Reverse(std::fs::metadata(p).and_then(|m| m.modified()).ok()));
    let search: Vec<PathBuf> = roots;
    // One identity for the whole loop: `canonical_compiler` runs `rustc -vV`, and the
    // probing compiler does not change between candidates.
    let probed_with = Some(canonical_compiler(rustc));
    for cand in found {
        let mut opts = MirOptions {
            externs: vec![(name.to_string(), cand.clone())],
            search_paths: search.clone(),
            probed_with: probed_with.clone(),
            ..MirOptions::default()
        };
        opts.search_paths.retain(|r| r.is_dir());
        if extern_compiles(rustc, &opts) {
            return Some(opts);
        }
    }
    None
}

/// `MirOptions` that make a crate's *own dependencies* resolvable when the frontend
/// compiles one of its files, so `cargo verif --file src/lib.rs` works on a crate that
/// `use`s another crate.
///
/// The rlibs live in the crate's own `target/<profile>/deps`; the crate names come
/// from the manifest's `[dependencies]` table (dev/build deps are not linked by the
/// verified source, so they are skipped). Each name's newest `lib<name>-*.rlib` (or
/// `*.rmeta` -- cargo's pipelined build writes a dependency's `.rmeta` before its
/// `.rlib`, and a dependent crate compiles against either, so a `RUSTC_WRAPPER` that
/// verifies mid-build must accept both or race the `.rlib`) is picked and the whole
/// set is *probed* with the emitting compiler (`extern_compiles`);
/// if the probe fails -- no rlib built yet, or a stale one from another toolchain --
/// this returns `MirOptions::default()`, so the caller falls back to a compile error
/// that names the unresolved import rather than a guessed path. A guessed rlib is
/// either the wrong compiler's or the wrong features', and both surface as a compiler
/// error about a program that is fine.
#[cfg(feature = "std")]
pub fn crate_options(file: &Path) -> MirOptions {
    crate_options_for(file, &[], Profile::Debug)
}

/// Which Cargo profile a run models.
///
/// It decides three things, and the second and third are not visible from the name:
///
/// 1. **which dependency artifacts are preferred** -- a *preference*, not a filter, so
///    a dependency built only in the other profile still resolves;
/// 2. **which build-script `cfg` record is read** (`[profile.<name>]` in the workspace
///    root, a flag-free record being a record rather than a missing one); and
/// 3. **which compiler settings apply** -- Cargo's effective `overflow-checks` and
///    `debug-assertions` for the profile, which decide whether `a + b` panics and
///    which branch `cfg!(debug_assertions)` takes.
///
/// Without (1) the scan had to pick one order for every run, and any fixed choice is
/// wrong half the time: a stale debug artifact shadowed a fresh release build
/// (measured -- the artifact's macro expansion decided the verdict) and the reverse
/// was true for the previous order.
#[cfg(feature = "std")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Profile {
    /// `target/debug` -- Cargo's default, and the default here.
    Debug,
    /// `target/release`.
    Release,
}

/// [`crate_options`] with an explicit profile preference.
#[cfg(feature = "std")]
pub fn crate_options_for(
    file: &Path,
    extra_search_paths: &[std::path::PathBuf],
    profile: Profile,
) -> MirOptions {
    crate_options_at(file, extra_search_paths, profile, None)
}

/// [`crate_options`] with extra `-L dependency=` directories the caller supplies.
///
/// They are added **before** the probe, not after: a dependency whose own transitive
/// crate lives only in a caller-supplied directory fails `extern_compiles` without
/// them, and the probe then drops the mapping entirely -- so passing the directories
/// only to the final `rustc` would arrive too late to recover anything. They stay in
/// the returned `search_paths` too, because the final invocation needs them for the
/// same reason the probe did.
#[cfg(feature = "std")]
pub fn crate_options_with(file: &Path, extra_search_paths: &[std::path::PathBuf]) -> MirOptions {
    crate_options_for(file, extra_search_paths, Profile::Debug)
}

/// The body of [`crate_options_for`], with the target directory injectable so a test
/// can pin it: `target_dir_for` prefers `CARGO_TARGET_DIR`, and an ambient value
/// pointing somewhere empty would make a fixture silently check nothing.
#[cfg(feature = "std")]
pub(super) fn crate_options_at(
    file: &Path,
    extra_search_paths: &[std::path::PathBuf],
    profile: Profile,
    target_dir_override: Option<&Path>,
) -> MirOptions {
    let with_extra =
        |base: MirOptions| MirOptions { search_paths: extra_search_paths.to_vec(), ..base };
    let Some(manifest) = nearest_manifest(file) else {
        return with_extra(MirOptions::default());
    };
    let crate_root = manifest.parent().map(|p| p.to_path_buf()).unwrap_or_default();
    let Ok(text) = std::fs::read_to_string(&manifest) else {
        return with_extra(MirOptions::default());
    };
    let deps = dependency_packages(&text);
    // The crate's own compilation environment, which Cargo supplies and a bare
    // `rustc` does not: the features its manifest enables by default, the `cfg`s
    // its build script printed, its crate name, and the `CARGO_PKG_*` variables a
    // source may read with `env!`. Without these a published crate fails
    // `compile_error!`/`E0425` before a function is read -- `serde_json` is the
    // measured example (`requires that either std or alloc feature is enabled`,
    // then `cannot find type Chunk`, which is `#[cfg(fast_arithmetic = "64")]`).
    let target_dir = match target_dir_override {
        Some(d) => d.to_path_buf(),
        None => target_dir_for(&crate_root),
    };
    let crate_name = lib_crate_name(&text);
    let mut rustc_args = cfg_args(&text, &target_dir, profile);
    // Both settings change what the code *means* -- `debug_assertions` picks a `cfg!`
    // branch, `overflow-checks` decides whether `a + b` panics or wraps -- so they are
    // taken from the manifest's effective profile, not assumed. Cargo's *defaults* are
    // on/on for `dev` and off/off for `release`, but a crate may override either
    // (`[profile.release] overflow-checks = true`), and reading a crate under settings
    // it does not build with would verify a program that does not exist. They are
    // passed explicitly for both profiles so the result does not depend on a bare
    // `rustc`'s defaults either.
    let (overflow_checks, debug_assertions) = profile_settings(&text, &manifest, profile);
    rustc_args.push(format!("-Coverflow-checks={}", if overflow_checks { "on" } else { "off" }));
    rustc_args.push(format!("-Cdebug-assertions={}", if debug_assertions { "on" } else { "off" }));
    if let Some(name) = &crate_name {
        rustc_args.push("--crate-name".to_string());
        rustc_args.push(name.clone());
    }
    let base = MirOptions {
        rustc_args,
        rustc_env: package_env(&manifest, &text, crate_name.as_deref()),
        ..MirOptions::default()
    };
    if deps.is_empty() {
        return with_extra(base);
    }
    // Where a dependency's rlib can land: `<profile>/deps` (a normal build) and every
    // `<profile>/build/<pkg>/<hash>/out` (a build-script output, which some toolchains
    // and this container's cargo use for a path dependency too). Searching both is the
    // same set `build_script_roots` walks for a build script.
    // The real target directory: a custom `[build] target-dir`, `CARGO_TARGET_DIR`,
    // or a workspace's shared `target/`, none of which is `<crate_root>/target`.
    // Direct-artifact *discovery* is scoped to the crate's own Cargo target
    // directories. A caller-supplied `--search-path` is for finding a dependency's
    // *transitive* crates, and letting it into this scan would let a newer build of
    // the same package from another directory displace the artifact Cargo actually
    // selected -- verifying code the crate does not build (measured: a newer
    // `libdep-zzz.rlib` in the supplied directory switched the macro expansion and
    // turned a `verified` into a `panic`). Overriding a direct artifact is what
    // `--extern` is for, explicitly.
    let mut dirs: Vec<PathBuf> = Vec::new();
    let profiles = match profile {
        Profile::Debug => ["debug", "release"],
        Profile::Release => ["release", "debug"],
    };
    for prof in profiles {
        let prof_dir = target_dir.join(prof);
        let dep_dir = prof_dir.join("deps");
        if dep_dir.is_dir() {
            dirs.push(dep_dir);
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
    }
    if dirs.is_empty() {
        return with_extra(base);
    }
    let rustc = std::env::var("VERIF_RUSTC").unwrap_or_else(|_| "rustc".into());
    let select = |dirs: &[PathBuf]| select_artifacts(dirs, &deps);
    let externs = select(&dirs);
    if externs.is_empty() {
        return with_extra(base);
    }
    // The probe and the final invocation both need the caller's directories on
    // `-L`, or a dependency's own transitive crate cannot be loaded. Both profiles'
    // directories go on it: `-L` is only a search path, and a dependency's own
    // transitive crate may live in either.
    let other: Vec<PathBuf> = other_profile_dirs(&target_dir, profile);
    let mut search = dirs.clone();
    search.extend(other.iter().cloned());
    search.extend(extra_search_paths.iter().cloned());
    let opts = MirOptions {
        externs: externs.clone(),
        search_paths: search.clone(),
        probed_with: Some(canonical_compiler(&rustc)),
        ..base.clone()
    };
    if extern_compiles(&rustc, &opts) {
        return opts;
    }
    // The preferred profile's artifacts may be unusable (built by another compiler,
    // or a partial write), and a dependency whose rlib is in *both* profiles should
    // still resolve. Try the other profile's artifacts before giving up: dropping every
    // mapping on the first failure turns a usable build into "the tool could not run".
    let retry = select(&other);
    // A failed probe says only that *at least one* artifact in the set cannot be
    // loaded, so the retry must not throw the whole preferred profile away: a
    // dependency that exists only in the preferred profile would vanish, and one that
    // exists in both would be replaced by the other profile's (possibly older) build.
    // The candidates are the preferred set, that set plus whatever only the other
    // profile has, then one substitution at a time -- and every candidate is probed as
    // a whole before it is accepted.
    let mut candidates: Vec<Vec<(String, PathBuf)>> = vec![externs.clone()];
    let mut merged = externs.clone();
    for (k, p) in &retry {
        if !merged.iter().any(|(n, _)| n == k) {
            merged.push((k.clone(), p.clone()));
        }
    }
    if merged != externs {
        candidates.push(merged);
    }
    for (k, p) in &retry {
        let mut one = externs.clone();
        match one.iter_mut().find(|(n, _)| n == k) {
            Some(slot) => slot.1 = p.clone(),
            None => one.push((k.clone(), p.clone())),
        }
        if !candidates.contains(&one) {
            candidates.push(one);
        }
    }
    for cand in candidates {
        let opts = MirOptions {
            externs: cand,
            search_paths: search.clone(),
            probed_with: Some(canonical_compiler(&rustc)),
            ..base.clone()
        };
        if extern_compiles(&rustc, &opts) {
            return opts;
        }
    }
    // Nothing loads, so the externs are dropped and the caller gets a compiler error
    // naming the unresolved import. The *cfgs* are still correct -- they come from the
    // manifest, not from the artifacts -- so they are kept: a crate with no
    // dependencies at all still needs its feature flags to compile.
    with_extra(base)
}

/// The `--cfg` flags a crate's own source needs to compile the way Cargo compiles
/// it: the features its manifest enables by default, and the `cfg`s its build
/// script printed.
///
/// Both are part of the program, not decoration. `serde_json`'s `lib.rs` is
/// `compile_error!` without `feature="std"`, and its `Chunk` type is declared under
/// `#[cfg(fast_arithmetic = "64")]`, which only the build script emits. Without
/// them `cargo verif --file` fails on every published crate before reading a
/// function -- a tool that could not run on the code it is for.
fn cfg_args(text: &str, target_dir: &Path, profile: Profile) -> Vec<String> {
    let mut out = Vec::new();
    for f in enabled_features(text) {
        out.push("--cfg".to_string());
        out.push(format!("feature=\"{f}\""));
    }
    for c in build_script_cfgs(text, target_dir, profile) {
        out.push("--cfg".to_string());
        out.push(c);
    }
    out
}
