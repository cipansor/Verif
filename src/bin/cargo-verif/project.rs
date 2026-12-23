//! What Cargo builds, and the dumps of it.

use crate::args::Args;
use crate::json::Json;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use verif::mir::spec::Specs;
use verif::mir::verify::{Dump, MirOptions};

/// This program is run by Cargo, in place of `rustc`, when this is set.
pub const AS_WRAPPER: &str = "VERIF_AS_RUSTC_WRAPPER";

/// One crate to check.
pub struct Unit {
    pub label: String,
    pub dump: Dump,
    pub specs: Specs,
    /// The only files to check, or none for all of them.
    pub files: Vec<PathBuf>,
}

/// What a command asks for.
pub struct Plan {
    pub units: Vec<Unit>,
    /// Where the build went, when Cargo made one.
    pub build_dir: Option<PathBuf>,
}

/// Build what the arguments ask for.
pub fn plan(args: &Args) -> Result<Plan, String> {
    let mut plan = Plan { units: Vec::new(), build_dir: None };
    if args.files.is_empty() {
        let here = std::env::current_dir().map_err(|e| format!("no current directory: {e}"))?;
        let manifest = match &args.manifest {
            Some(m) => m.clone(),
            None => manifest_above(&here)
                .ok_or(format!("no Cargo.toml in {} or above it", here.display()))?,
        };
        let project = Project::at(&manifest, args)?;
        let packages = project.selected(&manifest, args)?;
        plan.units = project.build(&packages, &args.targets, args)?;
        plan.build_dir = Some(project.build_dir);
    }
    for file in &args.files {
        if !file.is_file() {
            return Err(format!("there is no file {}", file.display()));
        }
        match in_project(file, args)? {
            Some((units, build_dir)) => {
                plan.units.extend(units);
                plan.build_dir = Some(build_dir);
            }
            None => plan.units.push(alone(file, args)?),
        }
    }
    Ok(plan)
}

/// A file as a crate of its own.
fn alone(file: &Path, args: &Args) -> Result<Unit, String> {
    let opts = MirOptions {
        edition: args.edition,
        rustc_args: args.rustc.clone(),
        ..MirOptions::default()
    };
    let dump = Dump::of_file(file, &opts)?;
    let specs = dump.specs()?;
    Ok(Unit { label: file.display().to_string(), dump, specs, files: Vec::new() })
}

/// The crates of a package that a file is the root of, or in, and where they were built.
fn in_project(file: &Path, args: &Args) -> Result<Option<(Vec<Unit>, PathBuf)>, String> {
    if args.edition.is_some() || !args.rustc.is_empty() {
        return Ok(None);
    }
    let file = real(file);
    let Some(manifest) = file.parent().and_then(manifest_above) else { return Ok(None) };
    let project = Project::at(&manifest, args)?;
    let Some(package) = project.packages.iter().find(|p| p.manifest == manifest) else {
        return Ok(None);
    };
    if let Some(t) = package.targets.iter().find(|t| t.source == file) {
        if let Some(flags) = t.flags() {
            let units = project.build(&[package], &flags, args)?;
            return Ok(Some((units, project.build_dir)));
        }
    }
    let mut units = project.build(&[package], &[], args)?;
    units.retain(|u| u.specs.files().any(|f| real(f) == file));
    units.iter_mut().for_each(|u| u.files = vec![file.clone()]);
    if units.is_empty() {
        let (file, name) = (file.display(), &package.name);
        eprintln!(
            "cargo-verif: {file} is in no library or program of `{name}`; compiling it alone"
        );
        return Ok(None);
    }
    Ok(Some((units, project.build_dir)))
}

struct Project {
    /// The manifest of the workspace, or of the only package.
    root: PathBuf,
    packages: Vec<Package>,
    /// The packages a command at the root is about, by their id.
    default: Vec<String>,
    /// A target directory of this tool's own. The one of `cargo check` is locked while an
    /// editor uses it.
    build_dir: PathBuf,
}

struct Package {
    id: String,
    name: String,
    manifest: PathBuf,
    targets: Vec<Target>,
}

struct Target {
    kind: String,
    name: String,
    source: PathBuf,
}

impl Target {
    /// Cargo's flags for this target, unless it is one that is not checked.
    fn flags(&self) -> Option<Vec<String>> {
        match self.kind.as_str() {
            "bin" | "example" => Some(vec![format!("--{}", self.kind), self.name.clone()]),
            "custom-build" | "test" | "bench" => None,
            _ => Some(vec!["--lib".into()]),
        }
    }
}

/// Whether Cargo's flags ask for a target, which may instead be there because another one
/// needs it.
fn asked_for(flags: &[String], kind: &str, name: &str) -> bool {
    let mut flags = flags.iter().map(String::as_str);
    let library = !matches!(kind, "bin" | "example");
    if flags.len() == 0 {
        return kind != "example";
    }
    while let Some(flag) = flags.next() {
        let hit = match flag {
            "--lib" => library,
            "--bins" => kind == "bin",
            "--examples" => kind == "example",
            _ => flags.next() == Some(name) && flag.strip_prefix("--") == Some(kind),
        };
        if hit {
            return true;
        }
    }
    false
}

impl Project {
    /// Ask Cargo about the workspace a manifest belongs to.
    fn at(manifest: &Path, args: &Args) -> Result<Project, String> {
        let mut cmd = cargo("metadata");
        cmd.args(["--no-deps", "--format-version=1", "--manifest-path"]).arg(manifest);
        let network = |a: &&String| matches!(a.as_str(), "--locked" | "--offline" | "--frozen");
        cmd.args(args.cargo.iter().filter(network));
        let json = Json::read(&stdout(cmd)?).map_err(|e| format!("cargo metadata: {e}"))?;
        let path = |v: &Json| PathBuf::from(v.text());
        let target = |t: &Json| Target {
            kind: t.get("kind").list().first().map_or("", Json::text).to_string(),
            name: t.get("name").text().to_string(),
            source: real(&path(t.get("src_path"))),
        };
        let package = |p: &Json| Package {
            id: p.get("id").text().to_string(),
            name: p.get("name").text().to_string(),
            manifest: real(&path(p.get("manifest_path"))),
            targets: p.get("targets").list().iter().map(target).collect(),
        };
        let target_dir = args.target_dir.clone().unwrap_or(path(json.get("target_directory")));
        let default = json.get("workspace_default_members").list().iter();
        Ok(Project {
            root: real(&path(json.get("workspace_root")).join("Cargo.toml")),
            packages: json.get("packages").list().iter().map(package).collect(),
            default: default.map(|id| id.text().to_string()).collect(),
            build_dir: target_dir.join("cargo-verif"),
        })
    }

    /// The packages a command run at a manifest is about.
    fn selected(&self, manifest: &Path, args: &Args) -> Result<Vec<&Package>, String> {
        if args.workspace {
            return Ok(self.packages.iter().collect());
        }
        if !args.packages.is_empty() {
            let named = args.packages.iter().map(|want| {
                let hit = self.packages.iter().find(|p| p.name == *want || p.id == *want);
                hit.ok_or_else(|| {
                    let all: Vec<&str> = self.packages.iter().map(|p| p.name.as_str()).collect();
                    format!("no package `{want}` in this workspace, which has {}", all.join(", "))
                })
            });
            return named.collect();
        }
        let manifest = real(manifest);
        let here = self.packages.iter().filter(|p| match manifest == self.root {
            true => self.default.contains(&p.id),
            false => p.manifest == manifest,
        });
        Ok(here.collect())
    }

    /// Have Cargo compile some targets of some packages, and read the dump of each.
    fn build(
        &self,
        packages: &[&Package],
        targets: &[String],
        args: &Args,
    ) -> Result<Vec<Unit>, String> {
        let exe = std::env::current_exe().map_err(|e| format!("where is this program? {e}"))?;
        for attempt in 0..2 {
            let mut cmd = cargo("check");
            cmd.arg("--message-format=json-render-diagnostics");
            cmd.arg("--manifest-path").arg(&self.root).arg("--target-dir").arg(&self.build_dir);
            cmd.args(packages.iter().flat_map(|p| ["--package", &p.id]));
            cmd.args(targets).args(&args.cargo);
            cmd.args(args.profile.iter().flat_map(|p| ["--profile", p]));
            cmd.env(AS_WRAPPER, "1").env("RUSTC_WORKSPACE_WRAPPER", &exe);
            // Another wrapper would run `rustc` in its own way, or not at all.
            cmd.env("RUSTC_WRAPPER", "");
            if let Some(rustc) = std::env::var_os("VERIF_RUSTC").filter(|r| !r.is_empty()) {
                cmd.env("RUSTC", rustc);
            }
            let units = self.units(packages, targets, &stdout(cmd)?)?;
            if let Some(units) = units {
                return Ok(units);
            }
            // Cargo takes a crate for built that another version of this program compiled.
            if attempt == 0 {
                std::fs::remove_dir_all(&self.build_dir)
                    .map_err(|e| format!("could not clean {}: {e}", self.build_dir.display()))?;
            }
        }
        Err("Cargo compiled the crate, but not through this program".into())
    }

    /// The crates Cargo says it built, or `None` when the dump of one is not there.
    fn units(
        &self,
        packages: &[&Package],
        targets: &[String],
        messages: &str,
    ) -> Result<Option<Vec<Unit>>, String> {
        let mut units = Vec::new();
        for line in messages.lines().filter(|l| l.starts_with('{')) {
            let m = Json::read(line).map_err(|e| format!("cargo check: {e}"))?;
            let package = packages.iter().find(|p| p.id == m.get("package_id").text());
            let (Some(package), "compiler-artifact") = (package, m.get("reason").text()) else {
                continue;
            };
            let target = m.get("target");
            let kind = target.get("kind").list().first().map_or("", Json::text);
            let name = target.get("name").text();
            if kind == "custom-build" || !asked_for(targets, kind, name) {
                continue;
            }
            let file = m.get("filenames").list().first().map_or("", Json::text);
            let Some(dump) = Dump::beside(Path::new(file)) else { return Ok(None) };
            let label = match kind {
                "bin" | "example" => format!("{} ({kind} {name})", package.name),
                _ => format!("{} ({kind})", package.name),
            };
            units.push(Unit { label, specs: dump.specs()?, dump, files: Vec::new() });
        }
        Ok(Some(units))
    }
}

fn cargo(command: &str) -> Command {
    // Cargo sets this for the subcommands it runs.
    let mut cmd = Command::new(std::env::var_os("CARGO").unwrap_or("cargo".into()));
    cmd.arg(command);
    cmd
}

/// Run a command and return what it prints. What it has to say goes to the user as it is.
fn stdout(mut cmd: Command) -> Result<String, String> {
    let out = cmd.stderr(Stdio::inherit()).output();
    let out = out.map_err(|e| format!("could not run {:?}: {e}", cmd.get_program()))?;
    if !out.status.success() {
        let what = cmd.get_args().next().unwrap_or_default();
        return Err(format!("cargo {} failed", what.to_string_lossy()));
    }
    String::from_utf8(out.stdout).map_err(|e| format!("cargo printed what is not text: {e}"))
}

fn manifest_above(dir: &Path) -> Option<PathBuf> {
    dir.ancestors().map(|d| d.join("Cargo.toml")).find(|m| m.is_file())
}

/// The one path of a file that has several.
pub fn real(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}
