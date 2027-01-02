//! One crate, as one build of it is.

use crate::mir::spec::{Build, CfgSet, Specs};
use crate::mir::verify::edition::{Edition, resolve_edition};
use crate::mir::verify::externs::{ScratchDir, library_args};
use crate::mir::verify::options::MirOptions;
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
}

/// The first line of a saved dump. A file that starts otherwise is another version's.
const FORMAT: &str = "verif dump 3";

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
        Ok(Dump { source: source.to_path_buf(), edition, cfg, overflow_checks, mir })
    }

    /// The crate's source, read as this build has it: what a `#[cfg]` leaves out of one is
    /// left out of both.
    pub fn specs(&self) -> Result<Specs, String> {
        let text = std::fs::read_to_string(&self.source)
            .map_err(|e| format!("could not read {}: {e}", self.source.display()))?;
        let edition_2015 = self.edition == Edition::Rust2015;
        let build = Build { cfg: self.cfg.clone(), edition_2015 };
        Ok(Specs::read(Some(&self.source), &text, &build))
    }

    /// Write the dump to a file.
    pub fn save(&self, to: &Path) -> std::io::Result<()> {
        let head = [
            FORMAT.to_string(),
            self.source.display().to_string(),
            self.edition.as_str().to_string(),
            self.overflow_checks.to_string(),
        ];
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
        Some(Dump {
            source: PathBuf::from(head.next()?),
            edition: Edition::parse(head.next()?)?,
            overflow_checks: head.next()?.parse().ok()?,
            cfg: CfgSet::complete(head),
            mir: mir.to_string(),
        })
    }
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
