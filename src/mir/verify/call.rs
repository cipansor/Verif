//! A run of `rustc`, as Cargo asks for it.

use crate::mir::verify::dump::{Checks, Dump, dump_beside};
use crate::mir::verify::edition::Edition;
use crate::mir::verify::options::MirOptions;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

/// One crate Cargo has `rustc` compile.
///
/// The command has everything that decides what the program is: its features, the
/// configuration a build script asked for, the libraries it is linked to, the target, the
/// checks its profile leaves in. A wrapper is given the command and runs in the environment
/// that goes with it, so nothing has to be worked out from the manifest again.
#[derive(Clone, Debug)]
pub struct Call {
    source: PathBuf,
    rustc: String,
    edition: Edition,
    /// The arguments that decide what the program is, without the ones that say what to
    /// write and where.
    args: Vec<String>,
    /// Where the dump is kept.
    dump_path: Option<PathBuf>,
}

/// Be a `RUSTC_WRAPPER`: run the command Cargo gave, and when that compiled a crate, do
/// something with it.
///
/// `args` is all of the command, with `rustc` first. The compiler runs before anything
/// else, so an error in the program is reported the way it always is.
pub fn wrap(
    mut args: impl Iterator<Item = OsString>,
    then: impl FnOnce(&Call) -> Result<(), String>,
) -> ExitCode {
    let Some(rustc) = args.next() else {
        eprintln!("verif: no compiler given; Cargo runs this program, as its RUSTC_WRAPPER");
        return ExitCode::from(2);
    };
    let args: Vec<OsString> = args.collect();
    match Command::new(&rustc).args(&args).status() {
        Ok(s) if s.success() => {}
        Ok(s) => return ExitCode::from(s.code().and_then(|c| c.try_into().ok()).unwrap_or(101)),
        Err(e) => {
            eprintln!("verif: could not run {}: {e}", rustc.to_string_lossy());
            return ExitCode::from(2);
        }
    }
    match Call::read(&rustc, &args).and_then(|call| call.as_ref().map_or(Ok(()), then)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("verif: {e}");
            ExitCode::FAILURE
        }
    }
}

/// The flags whose value can be an argument of its own.
const TAKE_VALUE: [&str; 33] = [
    "--allow",
    "--cap-lints",
    "--cfg",
    "--check-cfg",
    "--codegen",
    "--color",
    "--crate-name",
    "--crate-type",
    "--deny",
    "--diagnostic-width",
    "--edition",
    "--emit",
    "--env-set",
    "--error-format",
    "--explain",
    "--extern",
    "--forbid",
    "--force-warn",
    "--json",
    "--out-dir",
    "--print",
    "--remap-path-prefix",
    "--sysroot",
    "--target",
    "--warn",
    "-A",
    "-C",
    "-D",
    "-F",
    "-L",
    "-W",
    "-Z",
    "-l",
];

impl Call {
    /// Read a command, or `None` when it compiles no file: Cargo also asks `rustc` for its
    /// version and its configuration.
    pub fn read(rustc: &OsString, args: &[OsString]) -> Result<Option<Call>, String> {
        let text = |a: &OsString| {
            a.clone().into_string().map_err(|a| format!("{} is not UTF-8", a.to_string_lossy()))
        };
        let mut all = Vec::new();
        for a in args {
            let a = text(a)?;
            // A command too long for the system is passed in a file, a line an argument.
            match a.strip_prefix('@') {
                Some(file) => {
                    let lines = std::fs::read_to_string(file);
                    let lines = lines.map_err(|e| format!("could not read {file}: {e}"))?;
                    all.extend(lines.lines().map(String::from));
                }
                None => all.push(a),
            }
        }
        let mut call = Call {
            source: PathBuf::new(),
            rustc: text(rustc)?,
            edition: Edition::Rust2015,
            args: Vec::new(),
            dump_path: None,
        };
        let (mut name, mut extra, mut dir) = (String::new(), String::new(), None);
        let mut sources = 0;
        let mut rest = all.iter().cloned();
        while let Some(a) = rest.next() {
            if a == "-" || !a.starts_with('-') {
                (call.source, sources) = (PathBuf::from(&a), sources + usize::from(a != "-"));
                continue;
            }
            let (flag, value) = match a.split_once('=') {
                Some((flag, value)) if a.starts_with("--") => (flag, Some(value.to_string())),
                _ => match TAKE_VALUE.contains(&a.as_str()) || a == "-o" {
                    true => (a.as_str(), rest.next()),
                    // `-Copt-level=3`
                    false => match a.split_at_checked(2) {
                        Some((flag, value)) if !a.starts_with("--") && !value.is_empty() => {
                            (flag, Some(value.to_string()))
                        }
                        _ => (a.as_str(), None),
                    },
                },
            };
            let v = value.as_deref().unwrap_or("");
            match (flag, v.split_once('=').unwrap_or((v, ""))) {
                ("--edition", _) => {
                    call.edition = Edition::parse(v)
                        .ok_or_else(|| format!("`{v}` is not an edition this version knows"))?;
                    continue;
                }
                ("--out-dir", _) => dir = Some(PathBuf::from(v)),
                ("--emit" | "-o" | "--print" | "--explain" | "-O" | "-g", _) => {}
                ("--error-format" | "--json" | "--color" | "--diagnostic-width", _) => {}
                ("-C" | "--codegen", ("extra-filename", v)) => extra = v.to_string(),
                // Optimised MIR is another program text, and the directory for incremental
                // builds is in use.
                ("-C" | "--codegen", ("opt-level" | "incremental", _)) => {}
                _ => {
                    if flag == "--crate-name" {
                        name = v.to_string();
                    }
                    call.args.push(flag.to_string());
                    call.args.extend(value);
                }
            }
        }
        match sources {
            0 => return Ok(None),
            1 => {}
            _ => return Err("the command has more than one input file".into()),
        }
        let on = |on: bool| if on { "on" } else { "off" };
        let checks = Checks::of(&all);
        call.args.push(format!("-Coverflow-checks={}", on(checks.overflow)));
        call.args.push(format!("-Cdebug-assertions={}", on(checks.debug_assertions)));
        call.dump_path = dir.map(|d| d.join(format!("{name}{extra}.verif")));
        call.source = std::path::absolute(&call.source)
            .map_err(|e| format!("could not find {}: {e}", call.source.display()))?;
        Ok(Some(call))
    }

    /// The crate's root file.
    pub fn source(&self) -> &Path {
        &self.source
    }

    /// Where the dump of the crate is kept: beside what `rustc` writes, so that it is there
    /// exactly as long as Cargo takes the crate for built.
    pub fn dump_path(&self) -> Option<&Path> {
        self.dump_path.as_deref()
    }

    #[cfg(test)]
    pub(super) fn args(&self) -> &[String] {
        &self.args
    }

    /// Compile the crate again, for its MIR.
    pub fn dump(&self) -> Result<Dump, String> {
        let opts = MirOptions {
            rustc: self.rustc.clone(),
            edition: Some(self.edition),
            rustc_args: self.args.clone(),
            ..MirOptions::default()
        };
        Dump::of_file(&self.source, &opts)
    }
}

impl Dump {
    /// The dump a wrapper left beside a file Cargo built: crate `x`'s library is
    /// `libx-1.rmeta`, and its dump `x-1.verif`. Those of the crates that it is built with are in
    /// [`Dump::with`].
    pub fn beside(artifact: &Path) -> Option<Dump> {
        let mut dump = Dump::load(&dump_beside(artifact)?)?;
        dump.find_others();
        Some(dump)
    }
}
