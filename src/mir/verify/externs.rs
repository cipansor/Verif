//! Finding a library a build script was itself linked against.

use crate::mir::verify::edition::Edition;
use crate::mir::verify::options::MirOptions;
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Options that let the source a `build.rs` verifies name one of its build dependencies.
///
/// `use verif::spec;` compiles only if `rustc` is told where `verif` is. Cargo built it for
/// the build script, so its library is somewhere under the target directory `OUT_DIR` is
/// in; often more than once, and maybe by another compiler. Each candidate is tried with
/// `rustc`, newest first, and the first one it accepts is used. `None` means there is none.
///
/// ```ignore
/// let rustc = std::env::var("RUSTC").unwrap();
/// let opts = verify::extern_options(&rustc, "verif").expect("verif is a build dependency");
/// let report = verify::verify_file(Path::new("src/lib.rs"), &[], &opts)?;
/// ```
pub fn extern_options(rustc: &str, name: &str) -> Option<MirOptions> {
    let var = |k: &str| std::env::var(k).ok();
    let out = PathBuf::from(var("OUT_DIR")?);
    let dirs = library_dirs(&out, var("HOST").as_deref(), var("TARGET").as_deref());
    library_in(rustc, name, dirs)
}

/// Options that name the newest library of a crate in these directories that the compiler
/// can read.
pub(super) fn library_in(
    rustc: &str,
    name: &str,
    search_paths: Vec<PathBuf>,
) -> Option<MirOptions> {
    let name = name.replace('-', "_");
    let prefix = format!("lib{name}-");
    let mut found: Vec<PathBuf> = search_paths.iter().flat_map(|d| entries(d)).collect();
    found.retain(|p| {
        let named = p.file_name().and_then(OsStr::to_str).is_some_and(|f| f.starts_with(&prefix));
        named && p.extension().is_some_and(|e| e == "rlib" || e == "rmeta")
    });
    found.sort_by_key(|p| std::cmp::Reverse(p.metadata().and_then(|m| m.modified()).ok()));
    let options = |library: PathBuf| MirOptions {
        rustc: rustc.to_string(),
        externs: vec![(name.clone(), library)],
        search_paths: search_paths.clone(),
        ..MirOptions::default()
    };
    found.into_iter().map(options).find(loads)
}

/// Whether the compiler accepts the libraries it is given.
fn loads(opts: &MirOptions) -> bool {
    let Ok(dir) = ScratchDir::new() else { return false };
    let names = opts.externs.iter().map(|(n, _)| format!("extern crate {n};\n"));
    let source = dir.0.join("probe.rs");
    if std::fs::write(&source, names.collect::<String>()).is_err() {
        return false;
    }
    let mut cmd = Command::new(&opts.rustc);
    cmd.args(["--edition", Edition::Rust2021.as_str(), "--crate-type=lib", "--emit=metadata"]);
    cmd.arg("-o").arg(dir.0.join("probe.rmeta")).args(library_args(opts)).arg(&source);
    cmd.output().is_ok_and(|o| o.status.success())
}

/// `--extern` and `-L`, as `rustc` takes them.
pub(super) fn library_args(opts: &MirOptions) -> Vec<String> {
    let named = opts.externs.iter().map(|(n, p)| format!("--extern={n}={}", p.display()));
    let searched = opts.search_paths.iter().map(|d| format!("-Ldependency={}", d.display()));
    named.chain(searched).collect()
}

/// The directories Cargo puts libraries in, for a build script with this `OUT_DIR`.
///
/// Above `OUT_DIR` is the directory of the profile, with `deps` and `build` in it. In a
/// cross build that is the target's, and what the script itself is linked against is the
/// host's, a level up.
pub(super) fn library_dirs(out: &Path, host: Option<&str>, target: Option<&str>) -> Vec<PathBuf> {
    let build = out.ancestors().find(|a| a.file_name().is_some_and(|n| n == "build"));
    let Some(profile) = build.and_then(Path::parent) else { return Vec::new() };
    let mut profiles = vec![profile.to_path_buf()];
    if let (Some(name), Some(above), true) = (profile.file_name(), profile.parent(), host != target)
    {
        if above.file_name() == target.map(OsStr::new) {
            profiles.extend(above.parent().map(|root| root.join(name)));
        }
    }
    let mut dirs = Vec::new();
    for profile in profiles {
        dirs.push(profile.join("deps"));
        let units = entries(&profile.join("build")).into_iter().flat_map(|p| entries(&p));
        dirs.extend(units.map(|unit| unit.join("out")));
    }
    dirs.retain(|d| d.is_dir());
    dirs
}

fn entries(dir: &Path) -> Vec<PathBuf> {
    std::fs::read_dir(dir).map_or(Vec::new(), |d| d.flatten().map(|e| e.path()).collect())
}

/// A directory of its own in the system's temporary one, removed with the value.
pub(super) struct ScratchDir(pub(super) PathBuf);

impl ScratchDir {
    pub(super) fn new() -> std::io::Result<ScratchDir> {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT: AtomicU64 = AtomicU64::new(0);
        loop {
            let n = NEXT.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!("verif-{}-{n}", std::process::id()));
            match std::fs::create_dir(&dir) {
                // Somebody else's: a process that had this number and did not clean up.
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
                made => return made.map(|()| ScratchDir(dir)),
            }
        }
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}
