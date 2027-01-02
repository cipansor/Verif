//! One crate, as one build of it is.

use crate::mir::spec::krate::Crate;
use crate::mir::spec::{Build, CfgSet, Specs, read_crate};
use crate::mir::verify::edition::{Edition, resolve_edition};
use crate::mir::verify::externs::{ScratchDir, library_args};
use crate::mir::verify::options::MirOptions;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

/// The MIR of a crate, and how it was built.
///
/// It is all a verdict depends on besides the source, so it can be saved and checked later
/// without a compiler.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dump {
    /// The crate's root file.
    pub source: PathBuf,
    /// The edition it was compiled under.
    pub edition: Edition,
    /// The configuration it was compiled with.
    pub cfg: CfgSet,
    /// Whether an overflow panics in this build.
    pub overflow_checks: bool,
    /// The MIR, as the compiler prints it.
    pub mir: String,
    /// What the crate is called.
    pub name: String,
    /// The libraries it is given by name, each with the name it has in the source.
    pub externs: Vec<(String, PathBuf)>,
    /// Every library that the compiler read, without those that come with it.
    pub libraries: Vec<PathBuf>,
    /// The crates it is built with of which there is a dump too: see [`Dump::beside`]. Their
    /// functions are run where this one calls them.
    pub with: Vec<Dump>,
    /// Why one of which there is a dump is not among these.
    pub apart: Vec<String>,
    /// The dumps of the crates of which there are two with one name.
    pub several: Vec<Dump>,
}

/// The first line of a saved dump. A file that starts otherwise is another version's.
const FORMAT: &str = "verif dump 4";

impl Dump {
    /// Compile a file, as a library unless the arguments say otherwise.
    ///
    /// The error says why there is no MIR. It is never a statement about the program.
    pub fn of_file(source: &Path, opts: &MirOptions) -> Result<Dump, String> {
        let rustc = &opts.rustc;
        let edition = resolve_edition(source, opts.edition)?;
        let cfg = CfgSet::of_compiler(rustc, &opts.rustc_args)?;
        let scratch = ScratchDir::new().map_err(|e| format!("no temporary directory: {e}"))?;
        let out_file = scratch.0.join("dump.mir");
        let mut cmd = Command::new(rustc);
        // The text `--emit=mir` writes, without generating code first. That takes longer, and
        // it needs the dependencies compiled in full where `cargo check` leaves metadata.
        cmd.args(["--edition", edition.as_str(), "-Zunpretty=mir"]);
        // As it was written. An optimized function has lost what nothing comes of, like where a
        // variable ends or a read whose value is not used, and that can be what is wrong with it.
        cmd.arg("-Zmir-opt-level=0");
        // Each name with its whole path. Otherwise one that no other item has is printed without,
        // and which those are depends on the crates that this one is built with.
        cmd.arg("-Ztrim-diagnostic-paths=no");
        // Each statement with its place in the source.
        cmd.args(["-Zmir-include-spans=on", "-o"]).arg(&out_file);
        // The libraries that it read are among what the crate depends on.
        let read_file = scratch.0.join("dump.d");
        cmd.arg(format!("--emit=dep-info={}", read_file.display())).arg("-Zbinary-dep-depinfo");
        // A stable compiler takes the option with this.
        cmd.env("RUSTC_BOOTSTRAP", "1");
        if !opts.rustc_args.iter().any(|a| a.starts_with("--crate-type")) {
            cmd.arg("--crate-type=lib");
        }
        let out = cmd.args(library_args(opts)).args(&opts.rustc_args).arg(source).output();
        let out = out.map_err(|e| format!("could not run `{rustc}`: {e}"))?;
        if !out.status.success() {
            let why = String::from_utf8_lossy(&out.stderr);
            return Err(format!(
                "rustc failed on {} under {edition}: {}",
                source.display(),
                why.trim()
            ));
        }
        let mir = std::fs::read_to_string(&out_file)
            .map_err(|e| format!("rustc wrote no MIR for {}: {e}", source.display()))?;
        let overflow_checks = Checks::of(&opts.rustc_args).overflow;
        let mut dump = Dump {
            source: source.to_path_buf(),
            edition,
            cfg,
            overflow_checks,
            mir,
            name: source.file_stem().map_or(String::new(), |s| s.to_string_lossy().into_owned()),
            externs: opts.externs.clone(),
            libraries: std::fs::read_to_string(&read_file).map_or_else(
                |e| Err(format!("rustc did not say what it read for {}: {e}", source.display())),
                |text| Ok(libraries(&text)),
            )?,
            with: Vec::new(),
            apart: Vec::new(),
            several: Vec::new(),
        };
        dump.read_arguments(&opts.rustc_args);
        dump.name = dump.name.replace('-', "_");
        Ok(dump)
    }

    /// Take the name of the crate and the libraries from what `rustc` was given.
    fn read_arguments(&mut self, args: &[String]) {
        let mut args = args.iter();
        while let Some(a) = args.next() {
            let flags = ["--crate-name", "--extern"];
            let Some(flag) = flags.into_iter().find(|f| a.starts_with(f)) else { continue };
            let value = match &a[flag.len()..] {
                "" => args.next().map_or("", String::as_str),
                v => v.strip_prefix('=').unwrap_or(v),
            };
            match flag {
                "--crate-name" => self.name = value.to_string(),
                // `priv:name=path`, and a name alone is looked for in the directories.
                _ => {
                    if let Some((name, path)) = value.split_once('=') {
                        // The standard library that Cargo builds itself is `noprelude:core=path`,
                        // and is no more another crate than the one that comes with `rustc`.
                        let (how, name) = name.rsplit_once(':').unwrap_or(("", name));
                        let path = PathBuf::from(path);
                        match how.split(',').any(|o| o == "noprelude") {
                            true => self.libraries.retain(|l| l.file_stem() != path.file_stem()),
                            false => self.externs.push((name.to_string(), path)),
                        }
                    }
                }
            }
        }
    }

    /// The crate's source, read as this build has it: what a `#[cfg]` leaves out of one is
    /// left out of both.
    ///
    /// The crates that this one is built [`with`](Dump::with) are read too, and make one program
    /// with it. One that cannot be told apart from the others is left out, and what is in it is
    /// not known.
    pub fn specs(&self) -> Result<Specs, String> {
        let alike = |d: &Dump| {
            let same = |key: &str| d.cfg.value(key) == self.cfg.value(key);
            d.overflow_checks == self.overflow_checks
                && same("target_pointer_width")
                && same("target_endian")
        };
        let (mut others, mut apart) = (Vec::new(), self.apart.clone());
        // One that cannot be read is not checked either, so nobody takes what it says to be true.
        let mut owed: Vec<(String, String)> =
            self.several.iter().filter_map(|d| d.read().ok()).flat_map(|k| k.promises()).collect();
        for d in &self.with {
            match d.read() {
                Ok(krate) if alike(d) => others.push(krate),
                Ok(krate) => {
                    owed.extend(krate.promises());
                    apart.push(format!(
                        "`{}`: it is compiled for another processor, or for only one of the two \
                         an overflow panics",
                        d.name
                    ));
                }
                Err(why) => apart.push(format!("`{}`: {why}", d.name)),
            }
        }
        let mut specs = Specs::of_all(self.read()?, others);
        specs.apart.extend(apart);
        specs.owed_apart.extend(owed);
        Ok(specs)
    }

    /// The source alone. What it calls each of the others is said by the names that they have.
    fn read(&self) -> Result<Crate, String> {
        let text = std::fs::read_to_string(&self.source)
            .map_err(|e| format!("could not read {}: {e}", self.source.display()))?;
        let edition_2015 = self.edition == Edition::Rust2015;
        let build = Build { cfg: self.cfg.clone(), edition_2015 };
        let mut krate = read_crate(Some(&self.source), &text, &build);
        krate.whole = true;
        krate.has_no_derives =
            self.libraries.iter().all(|path| matches!(extension(path), "rmeta" | "rlib"));
        let called = |(name, path): &(String, PathBuf)| {
            (name.clone(), library_name(path).unwrap_or_else(|| name.clone()))
        };
        let libraries = self.libraries.iter().filter_map(|path| library_name(path));
        krate.be_called(&self.name, self.externs.iter().map(called).collect(), libraries.collect());
        Ok(krate)
    }

    /// Write the dump to a file.
    pub fn save(&self, to: &Path) -> std::io::Result<()> {
        let head = [
            FORMAT.to_string(),
            self.source.display().to_string(),
            self.edition.as_str().to_string(),
            self.overflow_checks.to_string(),
        ];
        // A path with the end of a line in it would be read as two.
        let line = |text: String| Some(text).filter(|t| !t.contains('\n'));
        let externs = self.externs.iter().map(|(name, path)| format!("{name}={}", path.display()));
        let externs: Vec<String> = externs.filter_map(line).collect();
        let libraries = self.libraries.iter().map(|d| d.display().to_string());
        let libraries: Vec<String> = libraries.filter_map(line).collect();
        let counts = [self.name.clone(), externs.len().to_string(), libraries.len().to_string()];
        let head: Vec<String> = [&head[..], &counts, &externs, &libraries].concat();
        let cfg = self.cfg.describe();
        std::fs::write(to, format!("{}\n{cfg}\n{}", head.join("\n"), self.mir))
    }

    /// Read a dump [`Dump::save`] wrote, or `None` when this version did not write it.
    pub fn load(from: &Path) -> Option<Dump> {
        let text = std::fs::read_to_string(from).ok()?;
        let (head, mir) = text.split_once("\n\n")?;
        let mut head = head.lines();
        if head.next() != Some(FORMAT) {
            return None;
        }
        let source = PathBuf::from(head.next()?);
        let edition = Edition::parse(head.next()?)?;
        let overflow_checks = head.next()?.parse().ok()?;
        let name = head.next()?.to_string();
        let (externs, libraries): (usize, usize) =
            (head.next()?.parse().ok()?, head.next()?.parse().ok()?);
        let externs = head.by_ref().take(externs).map(|l| {
            let (name, path) = l.split_once('=')?;
            Some((name.to_string(), PathBuf::from(path)))
        });
        let externs = externs.collect::<Option<Vec<_>>>()?;
        let libraries = head.by_ref().take(libraries).map(PathBuf::from).collect();
        Some(Dump {
            source,
            edition,
            overflow_checks,
            cfg: CfgSet::complete(head),
            mir: mir.to_string(),
            name,
            externs,
            libraries,
            with: Vec::new(),
            apart: Vec::new(),
            several: Vec::new(),
        })
    }

    /// Find the dumps of the crates that this one is built with, and of those that they are.
    ///
    /// A path in a dump says what its crate is called and no more, so of two crates with one name
    /// none is taken.
    pub(super) fn find_others(&mut self) {
        let mut names: BTreeMap<String, usize> = BTreeMap::new();
        for name in self.libraries.iter().filter_map(|path| library_name(path)) {
            *names.entry(name).or_default() += 1;
        }
        // A macro of its own is no part of the program.
        let is_library = |path: &&PathBuf| matches!(extension(path), "rmeta" | "rlib");
        let dumps = self.libraries.iter().filter(is_library).filter_map(|path| {
            let dump = Dump::load(&dump_beside(path)?)?;
            (Some(&dump.name) == library_name(path).as_ref()).then_some(dump)
        });
        let (one, several): (Vec<Dump>, _) = dumps.partition(|d| names[&d.name] == 1);
        let of_several: BTreeSet<&str> = several.iter().map(|d| d.name.as_str()).collect();
        let why = "there are two libraries of this name";
        self.apart = of_several.iter().map(|name| format!("`{name}`: {why}")).collect();
        (self.with, self.several) = (one, several);
    }
}

/// Where a wrapper leaves the dump of the crate that a library is: `x-1.verif` for
/// `libx-1.rmeta`.
pub(super) fn dump_beside(library: &Path) -> Option<PathBuf> {
    let stem = library.file_stem()?.to_str()?;
    Some(library.with_file_name(format!("{}.verif", stem.strip_prefix("lib").unwrap_or(stem))))
}

fn extension(path: &Path) -> &str {
    path.extension().and_then(|e| e.to_str()).unwrap_or_default()
}

/// What the crate is called that a library is: `x` for `libx-1a2b.rmeta`.
fn library_name(library: &Path) -> Option<String> {
    let name = library.file_stem()?.to_str()?;
    let name = name.strip_prefix("lib").unwrap_or(name);
    Some(name.split('-').next().unwrap_or(name).to_string())
}

/// The libraries among the files that `rustc` read, without those of its own. Each has a line
/// with its path, a `:` and nothing else.
fn libraries(read: &str) -> Vec<PathBuf> {
    let files = read.lines().filter_map(|l| l.strip_suffix(':')).map(|l| l.replace("\\ ", " "));
    let is_library =
        |path: &PathBuf| matches!(extension(path), "rmeta" | "rlib" | "so" | "dylib" | "dll");
    let is_own = |path: &PathBuf| path.iter().any(|part| part == "rustlib");
    files.map(PathBuf::from).filter(|path| is_library(path) && !is_own(path)).collect()
}

/// The runtime checks some compiler arguments leave in.
///
/// They change the crate's own MIR, and they decide whether `abs` or `pow` from `core`
/// panics.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Checks {
    pub(super) overflow: bool,
    pub(super) debug_assertions: bool,
}

impl Checks {
    pub(super) fn of(args: &[String]) -> Checks {
        let (mut overflow, mut debug, mut optimized) = (None, None, false);
        let mut args = args.iter();
        while let Some(a) = args.next() {
            let setting = match a.strip_prefix("-C").or(a.strip_prefix("--codegen")) {
                Some("") => args.next().map_or("", String::as_str),
                Some(s) => s.strip_prefix('=').unwrap_or(s),
                None => {
                    optimized |= a == "-O";
                    continue;
                }
            };
            let (key, value) = setting.split_once('=').unwrap_or((setting, "on"));
            let on = !matches!(value, "off" | "no" | "n" | "false" | "0");
            match key {
                "overflow-checks" => overflow = Some(on),
                "debug-assertions" => debug = Some(on),
                "opt-level" => optimized = on,
                _ => {}
            }
        }
        let debug_assertions = debug.unwrap_or(!optimized);
        Checks { overflow: overflow.unwrap_or(debug_assertions), debug_assertions }
    }
}
