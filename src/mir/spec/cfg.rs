//! Which items a `#[cfg]` leaves in the build.

use crate::mir::spec::token::{Kind, Tokens, string_value};
use std::collections::BTreeSet;

/// Whether an item is in the build.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Presence {
    Yes,
    No,
    /// The condition asks something the options given do not answer.
    Unknown,
}

impl Presence {
    pub(crate) fn and(self, other: Presence) -> Presence {
        match (self, other) {
            (Presence::No, _) | (_, Presence::No) => Presence::No,
            (Presence::Yes, Presence::Yes) => Presence::Yes,
            _ => Presence::Unknown,
        }
    }

    fn not(self) -> Presence {
        match self {
            Presence::Yes => Presence::No,
            Presence::No => Presence::Yes,
            Presence::Unknown => Presence::Unknown,
        }
    }
}

/// The configuration a crate is built with.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CfgSet {
    /// `name` or `name="value"`, as `rustc --print cfg` writes them.
    set: BTreeSet<String>,
    /// True when `set` is all of it, so an option not in it is off.
    complete: bool,
}

/// Options only a nightly compiler knows, which a stable one does not list.
const UNSTABLE: [&str; 9] = [
    "contract_checks",
    "fmt_debug",
    "overflow_checks",
    "relocation_model",
    "sanitize",
    "sanitizer_cfi_generalize_pointers",
    "sanitizer_cfi_normalize_integers",
    "target_thread_local",
    "ub_checks",
];

impl CfgSet {
    /// The options a compiler's own arguments name. What only the compiler knows, such
    /// as the target, stays open.
    pub fn from_args(args: &[String]) -> CfgSet {
        let mut set = BTreeSet::new();
        let mut args = args.iter();
        while let Some(a) = args.next() {
            if a == "--test" {
                set.insert("test".to_string());
            }
            let value = match a.strip_prefix("--cfg") {
                Some("") => args.next().map(String::as_str),
                Some(v) => v.strip_prefix('='),
                None => None,
            };
            if let Some(v) = value {
                set.insert(normal(v));
            }
        }
        CfgSet { set, complete: false }
    }

    /// The whole configuration, asked of the compiler that builds the crate.
    pub fn of_compiler(rustc: &str, args: &[String]) -> Result<CfgSet, String> {
        let out = std::process::Command::new(rustc)
            .args(["--print", "cfg"])
            .args(args)
            .output()
            .map_err(|e| format!("could not run `{rustc} --print cfg`: {e}"))?;
        if !out.status.success() {
            let why = String::from_utf8_lossy(&out.stderr);
            return Err(format!("`{rustc} --print cfg` failed: {}", why.trim()));
        }
        let mut set = CfgSet::from_args(args).set;
        set.extend(String::from_utf8_lossy(&out.stdout).lines().map(normal));
        Ok(CfgSet { set, complete: true })
    }

    /// All of a build's options, as [`CfgSet::describe`] writes them.
    pub(crate) fn complete<'a>(options: impl Iterator<Item = &'a str>) -> CfgSet {
        CfgSet { set: options.map(normal).collect(), complete: true }
    }

    /// The value of an option that has one.
    pub(crate) fn value(&self, name: &str) -> Option<&str> {
        self.set.iter().find_map(|o| o.strip_prefix(name)?.strip_prefix("=\"")?.strip_suffix('"'))
    }

    /// Every value of an option that can have several.
    pub(crate) fn values(&self, name: &str) -> Vec<String> {
        let of = |o: &String| {
            let value = o.strip_prefix(name)?.strip_prefix("=\"")?.strip_suffix('"')?;
            Some(value.to_string())
        };
        self.set.iter().filter_map(of).collect()
    }

    /// The configuration, one option a line, for a key that must change with it.
    pub(crate) fn describe(&self) -> String {
        self.set.iter().map(|s| format!("{s}\n")).collect()
    }

    fn holds(&self, name: &str, value: Option<&str>) -> Presence {
        let key = match value {
            Some(v) => format!("{name}=\"{v}\""),
            None => name.to_string(),
        };
        if self.set.contains(&key) {
            return Presence::Yes;
        }
        // `--cfg` names every feature there is, and `--test` is an argument too.
        if self.complete || matches!(name, "feature" | "test") {
            return match UNSTABLE.contains(&name) {
                true => Presence::Unknown,
                false => Presence::No,
            };
        }
        Presence::Unknown
    }

    /// Read the predicate in a range of tokens.
    pub(super) fn eval(&self, t: &Tokens<'_>, from: usize, to: usize) -> Presence {
        let list = |open: usize| -> Vec<Presence> {
            let inner = t.split(open + 1, t.close(open), ",", false);
            inner.iter().map(|&(a, b)| self.eval(t, a, b)).collect()
        };
        let Some(name) = t.ident(from) else { return Presence::Unknown };
        let shape = (to - from, t.text(from + 1));
        match (name, shape) {
            ("true", (1, _)) => Presence::Yes,
            ("false", (1, _)) => Presence::No,
            (_, (1, _)) => self.holds(name, None),
            (_, (3, "=")) => match string_value(t.text(from + 2)) {
                Some(v) => self.holds(name, Some(&v)),
                None => Presence::Unknown,
            },
            ("all", (_, "(")) => list(from + 1).into_iter().fold(Presence::Yes, Presence::and),
            ("any", (_, "(")) => {
                list(from + 1).into_iter().fold(Presence::Yes, |a, p| a.and(p.not())).not()
            }
            ("not", (_, "(")) => match list(from + 1).as_slice() {
                [p] => p.not(),
                _ => Presence::Unknown,
            },
            _ => Presence::Unknown,
        }
    }

    /// [`Self::eval`] on text of its own.
    #[cfg(test)]
    pub(super) fn eval_text(&self, text: &str) -> Presence {
        let t = Tokens::read(text).unwrap();
        self.eval(&t, 0, t.list.len())
    }
}

/// One attribute of an item.
#[derive(Clone, Copy, Debug)]
pub(super) struct Attr {
    /// The tokens between its brackets.
    pub(super) from: usize,
    pub(super) to: usize,
    /// Whether a `cfg_attr` leaves it in place.
    pub(super) present: Presence,
}

/// Take the attribute between two brackets, looking inside a `cfg_attr`.
pub(super) fn expand(cfg: &CfgSet, t: &Tokens<'_>, a: Attr, out: &mut Vec<Attr>) {
    if t.ident(a.from) != Some("cfg_attr") || t.text(a.from + 1) != "(" {
        // `#[unsafe(no_mangle)]` is `no_mangle`.
        let wrapped = t.ident(a.from) == Some("unsafe") && t.text(a.from + 1) == "(";
        out.push(match wrapped {
            true => Attr { from: a.from + 2, to: t.close(a.from + 1), ..a },
            false => a,
        });
        return;
    }
    let open = a.from + 1;
    let parts = t.split(open + 1, t.close(open), ",", false);
    let Some((&(from, to), rest)) = parts.split_first() else { return };
    let present = a.present.and(cfg.eval(t, from, to));
    if present != Presence::No {
        for &(from, to) in rest {
            expand(cfg, t, Attr { from, to, present }, out);
        }
    }
}

/// The value in `name = "value"`.
pub(super) fn attr_value(t: &Tokens<'_>, a: &Attr) -> Option<String> {
    let literal = a.from + 2;
    let whole = t.text(a.from + 1) == "=" && literal + 1 == a.to;
    (whole && t.kind(literal) == Some(Kind::Literal)).then(|| string_value(t.text(literal)))?
}

/// `feature = "x"` and `feature="x"` are one option.
fn normal(option: &str) -> String {
    match option.split_once('=') {
        Some((k, v)) => format!("{}={}", k.trim(), v.trim()),
        None => option.trim().to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Presence::{No, Unknown, Yes};

    #[test]
    fn a_predicate_has_three_answers() {
        let args: Vec<String> = ["--cfg", "feature=\"on\"", "--cfg=mine", "--cfg", "k = \"v\""]
            .map(String::from)
            .into();
        let c = CfgSet::from_args(&args);
        for (text, want) in [
            ("feature = \"on\"", Yes),
            ("feature = \"off\"", No),
            ("mine", Yes),
            ("k = \"v\"", Yes),
            ("test", No),
            ("unix", Unknown),
            ("not(unix)", Unknown),
            ("all(unix, feature = \"off\")", No),
            ("any(unix, mine)", Yes),
            ("any(unix, test)", Unknown),
            ("all()", Yes),
            ("any()", No),
            ("not(any(test, feature = \"off\"))", Yes),
            ("true", Yes),
            ("version(\"1.80\")", Unknown),
            ("not(mine, test)", Unknown),
        ] {
            assert_eq!(c.eval_text(text), want, "{text}");
        }
    }

    #[test]
    fn a_complete_configuration_answers_everything_stable() {
        let set = ["unix", "target_os=\"linux\""].map(String::from).into();
        let c = CfgSet { set, complete: true };
        assert_eq!(c.eval_text("windows"), No);
        assert_eq!(c.eval_text("target_os = \"linux\""), Yes);
        assert_eq!(c.eval_text("overflow_checks"), Unknown);
    }
}
