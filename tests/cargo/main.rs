//! `cargo verif` and `verif-wrap`, run on crates that Cargo builds.
#![cfg(feature = "std")]

mod build_script;
mod command;
#[path = "../../src/bin/cargo-verif/json.rs"]
mod json;
mod wrapper;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU32, Ordering};

/// Some files in a directory of their own, removed with the value.
struct Project(PathBuf);

/// How a command ended, and what it printed.
struct Run {
    code: Option<i32>,
    stdout: String,
    stderr: String,
}

impl Project {
    fn new(files: &[(&str, &str)]) -> Project {
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("verif-cargo-{}-{n}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let out = Project(std::fs::canonicalize(dir).unwrap());
        files.iter().for_each(|(name, text)| out.write(name, text));
        out
    }

    /// A package named `demo` with this library.
    fn library(text: &str) -> Project {
        Project::new(&[("Cargo.toml", &manifest("demo", "")), ("src/lib.rs", text)])
    }

    fn path(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    /// The library that a build made. Not every Cargo puts it beside the programs.
    fn built_library(&self) -> Option<PathBuf> {
        let mut dirs = vec![self.path("target/debug")];
        while let Some(dir) = dirs.pop() {
            for entry in std::fs::read_dir(dir).ok()? {
                let path = entry.ok()?.path();
                let name = path.file_name()?.to_string_lossy().into_owned();
                if name.starts_with("libdemo") && name.ends_with(".rlib") {
                    return Some(path);
                }
                if path.is_dir() {
                    dirs.push(path);
                }
            }
        }
        None
    }

    fn write(&self, name: &str, text: &str) {
        let path = self.path(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }

    /// Run a program in a directory of the project, with nothing of this test's own build
    /// in its environment.
    fn run(&self, dir: &str, mut cmd: Command) -> Run {
        let set: Vec<_> = cmd.get_envs().map(|(k, _)| k.to_os_string()).collect();
        for var in ["CARGO_TARGET_DIR", "CARGO_BUILD_TARGET_DIR", "RUSTC_WRAPPER"] {
            if !set.iter().any(|k| k == var) {
                cmd.env_remove(var);
            }
        }
        let out = cmd.env("CARGO_TERM_COLOR", "never").current_dir(self.path(dir)).output();
        let out = out.expect("the program starts");
        let text = |bytes: Vec<u8>| String::from_utf8(bytes).expect("text");
        Run { code: out.status.code(), stdout: text(out.stdout), stderr: text(out.stderr) }
    }

    /// `cargo verif ARGS` in a directory of the project.
    fn verif_in(&self, dir: &str, args: &str) -> Run {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_cargo-verif"));
        cmd.arg("verif").args(args.split_whitespace());
        self.run(dir, cmd)
    }

    fn verif(&self, args: &str) -> Run {
        self.verif_in(".", args)
    }

    /// `cargo ARGS` with `verif-wrap` as the wrapper this variable names.
    fn wrapped(&self, variable: &str, args: &str) -> Run {
        let mut cmd = Command::new(std::env::var_os("CARGO").unwrap_or("cargo".into()));
        cmd.args(args.split_whitespace()).env(variable, env!("CARGO_BIN_EXE_verif-wrap"));
        self.run(".", cmd)
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Run {
    #[track_caller]
    fn exits(self, code: i32) -> Run {
        let (out, err) = (&self.stdout, &self.stderr);
        assert_eq!(self.code, Some(code), "\nstdout:\n{out}\nstderr:\n{err}");
        self
    }

    /// Whether each text is in what was printed.
    #[track_caller]
    fn says(self, texts: &[&str]) -> Run {
        for text in texts {
            let found = self.stdout.contains(text) || self.stderr.contains(text);
            assert!(found, "no `{text}` in\n{}\n{}", self.stdout, self.stderr);
        }
        self
    }

    /// `crate/function: outcome` for every function in a JSON report, sorted.
    #[track_caller]
    fn outcomes(&self) -> Vec<String> {
        let report = json::Json::read(self.stdout.trim());
        let report = report.unwrap_or_else(|e| panic!("{e}\n{}\n{}", self.stdout, self.stderr));
        let mut out = Vec::new();
        for c in report.get("crates").list() {
            for o in c.get("outcomes").list() {
                let (name, outcome) = (o.get("name").text(), o.get("outcome").text());
                out.push(format!("{}/{name}: {outcome}", c.get("crate").text()));
            }
        }
        out.sort();
        out
    }
}

fn manifest(name: &str, more: &str) -> String {
    format!("[package]\nname = \"{name}\"\nversion = \"0.0.0\"\nedition = \"2024\"\n{more}")
}

const HOLDS: &str =
    "/// requires: x < 9\n/// ensures: ret == x + 1\npub fn inc(x: u8) -> u8 { x + 1 }\n";
const FAILS: &str = "/// ensures: ret == 7\npub fn seven(x: u8) -> u8 { x }\n";

/// The root of this repository.
fn repository() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}
