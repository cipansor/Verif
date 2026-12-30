//! The command line.

use crate::output::Format;
use std::path::PathBuf;
use verif::mir::verify::Edition;

pub const HELP: &str = "\
Check the contracts of a crate, for every input.

Usage: cargo verif [OPTIONS]                  the current package, as `cargo check` builds it
       cargo verif [OPTIONS] FILE...          these source files
       cargo verif [OPTIONS] FILE -- ARGS...  a file on its own, with arguments for rustc

What to check:
      --function NAME       only this function, with or without a contract (repeatable)
      --all-functions       also those without a contract: that no input makes one panic
      --linear              also that none takes more steps than so many for each element and
                            each unit of a number that it is given
      --no-search           know no more of a struct than its `invariant:` says, instead of
                            looking for what every function of the crate keeps true of it
  -p, --package NAME        a package of the workspace (repeatable)
      --workspace           every package of the workspace
      --lib, --bins, --examples, --bin NAME, --example NAME
                            these targets of the package; its library and programs otherwise

Which build of it:
      --release, --profile NAME
                            the Cargo profile, which decides whether an overflow panics
  -F, --features LIST, --all-features, --no-default-features
      --target TRIPLE, --target-dir DIR, --manifest-path FILE, --config KEY=VALUE
      --locked, --offline, --frozen
                            as in Cargo
      --edition YEAR        for a file that is in no package

What to do with the result:
      --format FORMAT       human, json or sarif
      --emit-test NAME      print a #[test] that fails while NAME panics
  -j, --jobs N              functions to check at once; as many as there are processors
      --cache DIR           where to keep verdicts between runs
      --no-cache            keep none
  -q, --quiet               no messages from Cargo
  -V, --version             the version of this tool

VERIF_RUSTC names the compiler, and VERIF_TIME_BUDGET_MS limits the time for one function.

It exits with 0 when every contract holds, 1 when one does not or was not decided, and 2
when nothing could be checked: the crate does not compile, or the command is wrong.
";

/// Where verdicts are kept between runs.
#[derive(Debug, Default, PartialEq)]
pub enum Cache {
    /// Beside the build they are of.
    #[default]
    Build,
    Dir(PathBuf),
    Off,
}

#[derive(Debug, Default, PartialEq)]
pub struct Args {
    pub help: bool,
    pub version: bool,
    pub files: Vec<PathBuf>,
    pub functions: Vec<String>,
    pub all_functions: bool,
    pub linear: bool,
    pub no_search: bool,
    pub format: Format,
    pub emit_test: Option<String>,
    pub cache: Cache,
    pub edition: Option<Edition>,
    pub jobs: Option<usize>,
    pub packages: Vec<String>,
    pub workspace: bool,
    pub manifest: Option<PathBuf>,
    pub target_dir: Option<PathBuf>,
    /// The Cargo profile, or `None` for Cargo's own choice.
    pub profile: Option<String>,
    /// Which targets, as Cargo's own flags.
    pub targets: Vec<String>,
    /// Flags that are only passed on to Cargo.
    pub cargo: Vec<String>,
    /// Arguments for `rustc`, for a file on its own.
    pub rustc: Vec<String>,
}

impl Args {
    /// Read the arguments after the program's name.
    pub fn read(args: impl IntoIterator<Item = String>) -> Result<Args, String> {
        let mut out = Args::default();
        let mut args = args.into_iter().peekable();
        // `cargo verif` runs `cargo-verif verif`.
        args.next_if(|a| a == "verif");
        let mut seen: Vec<String> = Vec::new();
        while let Some(a) = args.next() {
            if a == "--" {
                out.rustc = args.by_ref().collect();
                break;
            }
            if !a.starts_with('-') {
                out.files.push(a.into());
                continue;
            }
            let (flag, attached) = match a.split_once('=') {
                Some((flag, v)) if a.starts_with("--") => (flag.to_string(), Some(v.to_string())),
                // `-j4`
                _ => match a.char_indices().nth(2) {
                    Some((i, _)) if !a.starts_with("--") => {
                        (a[..i].to_string(), Some(a[i..].to_string()))
                    }
                    _ => (a, None),
                },
            };
            let has_value = attached.is_some();
            // A value that looks like a flag is one, and the real value was forgotten.
            let mut value = || match attached.clone() {
                Some(v) => Ok(v),
                None => {
                    args.next_if(|v| !v.starts_with('-')).ok_or(format!("{flag} needs a value"))
                }
            };
            // Of two that contradict each other, neither is right.
            let mut once = |name: &str| match seen.iter().any(|s| s == name) {
                true => Err(format!("{name} is given more than once")),
                false => {
                    seen.push(name.to_string());
                    Ok(())
                }
            };
            let mut plain = true;
            match flag.as_str() {
                "-h" | "--help" => out.help = true,
                "-V" | "--version" => out.version = true,
                "--workspace" | "--all" => out.workspace = true,
                "--all-functions" => out.all_functions = true,
                "--linear" => out.linear = true,
                "--no-search" => out.no_search = true,
                "--no-cache" => {
                    once("--cache")?;
                    out.cache = Cache::Off;
                }
                "-r" | "--release" => {
                    once("--profile")?;
                    out.profile = Some("release".into());
                }
                "--lib" | "--bins" | "--examples" => out.targets.push(flag.clone()),
                "--all-features"
                | "--no-default-features"
                | "--locked"
                | "--offline"
                | "--frozen"
                | "-q"
                | "--quiet" => out.cargo.push(flag.clone()),
                _ => plain = false,
            }
            if plain {
                if has_value {
                    return Err(format!("{flag} takes no value"));
                }
                continue;
            }
            match flag.as_str() {
                "-f" | "--file" => out.files.push(value()?.into()),
                "--fn" | "--function" => out.functions.push(value()?),
                "-p" | "--package" => out.packages.push(value()?),
                "--bin" | "--example" => out.targets.extend([flag.clone(), value()?]),
                "-F" | "--features" | "--config" | "--target" => {
                    out.cargo.extend([flag.clone(), value()?]);
                }
                "--format" => {
                    once("--format")?;
                    let name = value()?;
                    out.format = Format::parse(&name)
                        .ok_or(format!("--format is human, json or sarif, not `{name}`"))?;
                }
                "--emit-test" => {
                    once("--emit-test")?;
                    out.emit_test = Some(value()?);
                }
                "--cache" => {
                    once("--cache")?;
                    out.cache = Cache::Dir(value()?.into());
                }
                "--edition" => {
                    once("--edition")?;
                    let year = value()?;
                    out.edition =
                        Some(Edition::parse(&year).ok_or(format!("`{year}` is not an edition"))?);
                }
                "-j" | "--jobs" => {
                    once("--jobs")?;
                    let n = value()?;
                    let jobs = n.parse().ok().filter(|n| *n > 0);
                    out.jobs = Some(jobs.ok_or(format!("--jobs is a number, not `{n}`"))?);
                }
                "--manifest-path" => {
                    once("--manifest-path")?;
                    out.manifest = Some(value()?.into());
                }
                "--target-dir" => {
                    once("--target-dir")?;
                    out.target_dir = Some(value()?.into());
                }
                "--profile" => {
                    once("--profile")?;
                    // The directory of the profile `dev` is called `debug`.
                    let name = value()?;
                    out.profile = Some(if name == "debug" { "dev".into() } else { name });
                }
                _ => return Err(format!("unknown option {flag} (see --help)")),
            }
        }
        out.consistent()?;
        Ok(out)
    }

    /// Refuse a combination one half of which would be ignored.
    fn consistent(&self) -> Result<(), String> {
        let of_a_package = self.workspace
            || self.manifest.is_some()
            || !(self.packages.is_empty() && self.targets.is_empty());
        if !self.files.is_empty() && of_a_package {
            return Err("a file and a choice of packages or targets do not go together".into());
        }
        if self.workspace && !self.packages.is_empty() {
            return Err("--workspace is every package, and --package is one".into());
        }
        let alone = !self.rustc.is_empty() || self.edition.is_some();
        if alone && self.files.is_empty() {
            return Err("--edition and arguments for rustc are for a FILE on its own; Cargo \
                        knows them for a package"
                .into());
        }
        if alone && !(self.cargo.is_empty() && self.profile.is_none()) {
            return Err("a file with its own --edition or arguments for rustc is compiled \
                        without Cargo, so Cargo's options do nothing"
                .into());
        }
        if self.all_functions && !(self.functions.is_empty() && self.emit_test.is_none()) {
            return Err("--all-functions is every function, and the command names one".into());
        }
        if self.emit_test.is_some() && self.linear {
            return Err("--emit-test prints a panic, and --linear looks for a bound".into());
        }
        if self.emit_test.is_some() && !(self.functions.is_empty() && self.format == Format::Human)
        {
            return Err("--emit-test names the one function, and prints a test".into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(line: &str) -> Result<Args, String> {
        Args::read(line.split_whitespace().map(String::from))
    }

    #[test]
    fn values_are_attached_or_the_next_argument() {
        let a = read("verif a.rs --function=x --fn y -j 2 b.rs --format json -- --cfg x").unwrap();
        assert_eq!(a.files, [PathBuf::from("a.rs"), "b.rs".into()]);
        assert_eq!(a.functions, ["x", "y"]);
        assert_eq!((a.jobs, a.format), (Some(2), Format::Json));
        assert_eq!(a.rustc, ["--cfg", "x"]);
        // Only the first argument can be the name of the subcommand.
        assert_eq!(read("verif --cache verif").unwrap().cache, Cache::Dir("verif".into()));
        assert_eq!(read("--profile debug").unwrap().profile.as_deref(), Some("dev"));
        assert!(read("a.rs --no-search").unwrap().no_search && !a.no_search);
    }

    #[test]
    fn what_cargo_has_to_know_is_passed_on() {
        let a = read("-F a,b --all-features --target=x --bin p --lib -pone -p two").unwrap();
        assert_eq!(a.cargo, ["-F", "a,b", "--all-features", "--target", "x"]);
        assert_eq!(a.targets, ["--bin", "p", "--lib"]);
        assert_eq!(a.packages, ["one", "two"]);
    }

    #[test]
    fn a_command_that_would_not_do_what_it_says_is_refused() {
        for line in [
            "--function",
            "--cache --format=json",
            "--format xml",
            "--format json --format sarif",
            "--cache d --no-cache",
            "--release --profile dev",
            "--lib=x",
            "-rq",
            "--jobs 0",
            "--edition 2020 a.rs",
            "--edition 2021",
            "a.rs --lib",
            "a.rs -p x",
            "a.rs --edition 2021 --release",
            "-p x --workspace",
            "--emit-test f --function g",
            "--emit-test f --format json",
            "--all-functions --function f",
            "--linear --emit-test f",
            "--nonsense",
            "-- --cfg x",
        ] {
            assert!(read(line).is_err(), "{line}");
        }
    }
}
