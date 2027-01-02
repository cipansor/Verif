//! Verdicts from earlier runs.
//!
//! A verdict is a function of the dump, the source, the build they are of and the engine.
//! A [`Store`] is named by a hash of all of it, so nothing that could change a verdict
//! leaves the name as it was. The engine is part of it through `VERIF_ENGINE_HASH`, which
//! `build.rs` makes of the crate's sources.
//!
//! Only `Verified` and `Failed` are kept. What was not decided might be next time, with more
//! time for it.

use crate::mir::verify::{Bound, FnOutcome, Found, Site};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::path::{Path, PathBuf};

/// A decided outcome.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Cached {
    Verified {
        obligations: usize,
        panics_ruled_out: usize,
        as_long_as: Vec<String>,
        one_step_each: Vec<String>,
        given: Vec<String>,
        processor: Vec<String>,
        may_not_end: Vec<Site>,
    },
    Failed {
        kind: String,
        detail: String,
        clause: Option<String>,
        at: Vec<Site>,
    },
}

impl Cached {
    pub(crate) fn to_outcome(&self) -> FnOutcome {
        match self.clone() {
            Cached::Verified {
                obligations,
                panics_ruled_out,
                as_long_as,
                one_step_each,
                given,
                processor,
                may_not_end,
            } => FnOutcome::Verified {
                obligations,
                panics_ruled_out,
                as_long_as,
                one_step_each,
                given,
                processor,
                may_not_end,
            },
            Cached::Failed { kind, detail, clause, at } => {
                FnOutcome::Failed { kind, detail, clause, at }
            }
        }
    }

    /// `None` for an outcome that is not kept.
    pub(crate) fn of(outcome: &FnOutcome) -> Option<Cached> {
        match outcome.clone() {
            FnOutcome::Verified {
                obligations,
                panics_ruled_out,
                as_long_as,
                one_step_each,
                given,
                processor,
                may_not_end,
            } => Some(Cached::Verified {
                obligations,
                panics_ruled_out,
                as_long_as,
                one_step_each,
                given,
                processor,
                may_not_end,
            }),
            FnOutcome::Failed { kind, detail, clause, at } => {
                Some(Cached::Failed { kind, detail, clause, at })
            }
            FnOutcome::Incomplete { .. } | FnOutcome::Skipped { .. } => None,
        }
    }
}

/// What is known of a function from an earlier run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Known {
    Outcome(Cached),
    /// The bound on its steps that was found, or `None` where its contract says one.
    Bound(Option<Bound>),
    /// What was found to be true of a struct. It says nothing where that is nothing.
    Found(Found),
}

/// What is known of one crate, by the name the dump gives each function, or by what is known
/// and that name.
pub(crate) type Entries = BTreeMap<String, Known>;

/// The file the verdicts of one build of one crate are in.
pub(crate) struct Store {
    file: PathBuf,
}

impl Store {
    /// The store for these inputs. Each is hashed with its length, so that two lists of
    /// them are told apart wherever one ends and the next begins.
    pub(crate) fn new(dir: &Path, inputs: &[&str]) -> Store {
        let mut all = Vec::new();
        for part in inputs.iter().chain([&env!("VERIF_ENGINE_HASH")]) {
            all.extend((part.len() as u64).to_be_bytes());
            all.extend(part.as_bytes());
        }
        let name = sha256(&all).iter().fold(String::new(), |mut s, b| {
            let _ = write!(s, "{b:02x}");
            s
        });
        Store { file: dir.join(name) }
    }

    /// The verdicts in the store. One that cannot be read has none.
    pub(crate) fn load(&self) -> Entries {
        let text = std::fs::read_to_string(&self.file).unwrap_or_default();
        text.lines().filter_map(entry).collect()
    }

    pub(crate) fn save(&self, entries: &Entries) -> std::io::Result<()> {
        let mut text = String::new();
        for (name, c) in entries {
            let mut fields = vec![name.clone()];
            match c {
                Known::Outcome(Cached::Verified {
                    obligations,
                    panics_ruled_out,
                    as_long_as,
                    one_step_each,
                    given,
                    processor,
                    may_not_end,
                }) => {
                    fields.insert(0, "V".into());
                    fields.extend([obligations.to_string(), panics_ruled_out.to_string()]);
                    let loops = may_not_end.iter().map(written).collect();
                    fields.extend(lists([as_long_as, one_step_each, given, processor, &loops]));
                }
                Known::Found(Found { of, says, as_long_as, but_for }) => {
                    fields.insert(0, "S".into());
                    fields.push(of.clone());
                    fields.extend(lists([says, as_long_as, but_for]));
                }
                Known::Bound(bound) => {
                    fields.insert(0, "B".into());
                    let all = |b: &Bound| [vec![b.most.clone()], b.one_step_each.clone()].concat();
                    fields.extend(bound.as_ref().map(all).unwrap_or_default());
                }
                Known::Outcome(Cached::Failed { kind, detail, clause, at }) => {
                    fields.insert(0, "F".into());
                    let clause = clause.as_ref().map_or(String::new(), |c| format!("`{c}"));
                    fields.extend([kind.clone(), detail.clone(), clause]);
                    fields.extend(at.iter().map(written));
                }
            };
            let fields: Vec<String> = fields.iter().map(|f| escape(f)).collect();
            text.push_str(&fields.join("\t"));
            text.push('\n');
        }
        let dir = self.file.parent().unwrap_or(Path::new("."));
        std::fs::create_dir_all(dir)?;
        // Written whole or not at all: another run may be reading it.
        let part = self.file.with_extension(std::process::id().to_string());
        std::fs::write(&part, text)?;
        std::fs::rename(&part, &self.file)
    }
}

/// A place in a line of the store.
fn written(at: &Site) -> String {
    let file = at.file.as_deref().map_or("".into(), Path::to_string_lossy);
    format!("{}:{}:{file}", at.line, at.col)
}

/// Some lists in one, with how long each is in front. A line that ends too early must not be a
/// proof of more.
fn lists<const N: usize>(all: [&Vec<String>; N]) -> Vec<String> {
    let sizes = all.iter().map(|l| l.len().to_string());
    sizes.chain(all.iter().flat_map(|l| l.iter().cloned())).collect()
}

fn listed<const N: usize>(fields: &[String]) -> Option<[Vec<String>; N]> {
    let (sizes, mut rest) = fields.split_at_checked(N)?;
    let mut out = [const { Vec::new() }; N];
    for (list, size) in out.iter_mut().zip(sizes) {
        let (these, others) = rest.split_at_checked(size.parse().ok()?)?;
        (*list, rest) = (these.to_vec(), others);
    }
    rest.is_empty().then_some(out)
}

fn entry(line: &str) -> Option<(String, Known)> {
    let fields: Vec<String> = line.split('\t').map(unescape).collect();
    let site = |text: &String| {
        let (line, rest) = text.split_once(':')?;
        let (col, file) = rest.split_once(':')?;
        let file = (!file.is_empty()).then(|| PathBuf::from(file));
        Some(Site { file, line: line.parse().ok()?, col: col.parse().ok()? })
    };
    let (name, c) = match fields.as_slice() {
        [tag, name, a, b, names @ ..] if tag == "V" => {
            let (obligations, panics_ruled_out) = (a.parse().ok()?, b.parse().ok()?);
            let [as_long_as, one_step_each, given, processor, loops] = listed(names)?;
            let may_not_end = loops.iter().map(site).collect::<Option<Vec<Site>>>()?;
            (
                name,
                Known::Outcome(Cached::Verified {
                    obligations,
                    panics_ruled_out,
                    as_long_as,
                    one_step_each,
                    given,
                    processor,
                    may_not_end,
                }),
            )
        }
        [tag, name, of, names @ ..] if tag == "S" => {
            let [says, as_long_as, but_for] = listed(names)?;
            (name, Known::Found(Found { of: of.clone(), says, as_long_as, but_for }))
        }
        [tag, name] if tag == "B" => (name, Known::Bound(None)),
        [tag, name, most, one_step_each @ ..] if tag == "B" => {
            let (most, one_step_each) = (most.clone(), one_step_each.to_vec());
            (name, Known::Bound(Some(Bound { most, one_step_each })))
        }
        [tag, name, kind, detail, clause, at @ ..] if tag == "F" => {
            let clause = clause.strip_prefix('`').map(str::to_string);
            let at = at.iter().map(site).collect::<Option<_>>()?;
            let (kind, detail) = (kind.clone(), detail.clone());
            (name, Known::Outcome(Cached::Failed { kind, detail, clause, at }))
        }
        _ => return None,
    };
    Some((name.clone(), c))
}

fn escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('\t', "\\t").replace('\n', "\\n").replace('\r', "\\r")
}

fn unescape(s: &str) -> String {
    let mut out = String::new();
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        out.push(match (c, c == '\\') {
            (_, true) => match chars.next() {
                Some('t') => '\t',
                Some('n') => '\n',
                Some('r') => '\r',
                other => other.unwrap_or('\\'),
            },
            (c, false) => c,
        });
    }
    out
}

/// SHA-256. A weaker hash would do against accidents, and not against a source written to
/// have the name of another one.
fn sha256(data: &[u8]) -> [u8; 32] {
    // The first 32 bits of the fractional parts of the cube roots of the first 64 primes,
    // and of the square roots of the first 8.
    let primes: Vec<u128> = (2..312).filter(|n| (2..*n).all(|d| n % d != 0)).collect();
    let root = |n: u128, power: u32| {
        // The largest `r` with `r^power <= n * 2^(32 * power)`.
        let limit = n << (32 * power);
        let r = (0..36).rev().fold(0u128, |r, bit| {
            let more = r | 1 << bit;
            if more.pow(power) <= limit { more } else { r }
        });
        r as u32
    };
    let k: Vec<u32> = primes.iter().map(|&p| root(p, 3)).collect();
    let mut h: Vec<u32> = primes[..8].iter().map(|&p| root(p, 2)).collect();

    let mut text = data.to_vec();
    text.push(0x80);
    text.resize(text.len().next_multiple_of(64), 0);
    if text.len() - data.len() < 9 {
        text.resize(text.len() + 64, 0);
    }
    let end = text.len() - 8;
    text[end..].copy_from_slice(&(data.len() as u64 * 8).to_be_bytes());

    for block in text.chunks_exact(64) {
        let mut w: Vec<u32> =
            block.chunks_exact(4).map(|b| u32::from_be_bytes([b[0], b[1], b[2], b[3]])).collect();
        for i in 16..64 {
            let (a, b) = (w[i - 15], w[i - 2]);
            let s0 = a.rotate_right(7) ^ a.rotate_right(18) ^ (a >> 3);
            let s1 = b.rotate_right(17) ^ b.rotate_right(19) ^ (b >> 10);
            w.push(w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1));
        }
        let mut v = h.clone();
        for i in 0..64 {
            let (a, e) = (v[0], v[4]);
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let choice = (e & v[5]) ^ (!e & v[6]);
            let t1 =
                v[7].wrapping_add(s1).wrapping_add(choice).wrapping_add(k[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let most = (a & v[1]) ^ (a & v[2]) ^ (v[1] & v[2]);
            v.rotate_right(1);
            v[4] = v[4].wrapping_add(t1);
            v[0] = t1.wrapping_add(s0).wrapping_add(most);
        }
        h.iter_mut().zip(&v).for_each(|(h, v)| *h = h.wrapping_add(*v));
    }
    let mut out = [0; 32];
    out.chunks_exact_mut(4).zip(&h).for_each(|(o, h)| o.copy_from_slice(&h.to_be_bytes()));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The examples of FIPS 180-2, and the lengths around the end of a block.
    #[test]
    fn the_hash_is_sha_256() {
        let hex = |s: &[u8]| sha256(s).iter().map(|b| format!("{b:02x}")).collect::<String>();
        let two = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
        for (text, want) in [
            (&b""[..], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
            (b"abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
            (two, "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
            (&[b'a'; 55], "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"),
            (&[b'a'; 64], "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"),
        ] {
            assert_eq!(hex(text), want, "of {} bytes", text.len());
        }
    }

    #[test]
    fn the_name_changes_with_every_input_and_with_where_one_ends() {
        let name = |inputs: &[&str]| Store::new(Path::new("d"), inputs).file;
        let all = [name(&["ab", "c"]), name(&["a", "bc"]), name(&["ab", "d"]), name(&["abc"])];
        for (i, a) in all.iter().enumerate() {
            assert!(all[..i].iter().all(|b| a != b));
        }
        assert_eq!(all[0], name(&["ab", "c"]));
    }

    #[test]
    fn what_is_saved_is_loaded() {
        let dir = std::env::temp_dir().join(format!("verif-store-{}", std::process::id()));
        let store = Store::new(&dir, &["x"]);
        assert!(store.load().is_empty());
        let failed = |detail: &str, clause: Option<&str>| {
            let file = Some(PathBuf::from("a:b\t.rs"));
            let at = vec![Site { file, line: 3, col: 4 }, Site { file: None, line: 1, col: 2 }];
            let clause = clause.map(str::to_string);
            let (kind, detail) = ("k\tk".into(), detail.into());
            Known::Outcome(Cached::Failed { kind, detail, clause, at })
        };
        let proved = |obligations, names: &[&str]| {
            let as_long_as: Vec<String> = names.iter().map(|n| n.to_string()).collect();
            let processor = as_long_as.iter().take(1).cloned().collect();
            Known::Outcome(Cached::Verified {
                obligations,
                panics_ruled_out: 1,
                given: as_long_as.iter().skip(1).cloned().collect(),
                one_step_each: as_long_as.iter().rev().cloned().collect(),
                as_long_as,
                processor,
                may_not_end: names.iter().map(|_| Site { file: None, line: 7, col: 5 }).collect(),
            })
        };
        let bound = |most: &str, names: &[&str]| {
            let one_step_each = names.iter().map(|n| n.to_string()).collect();
            Known::Bound(Some(Bound { most: most.into(), one_step_each }))
        };
        let entries: Entries = [
            ("a", proved(3, &[])),
            ("d", proved(0, &["`f`", "the drop of `T`"])),
            ("steps of a", bound("2 * s.len() + 16", &[])),
            ("steps of c", bound("16", &["`f`", "`clone` of `T`"])),
            ("steps of b", Known::Bound(None)),
            ("what is true of S", Known::Found(Found::default())),
            (
                "what is true of m::S",
                Known::Found(Found {
                    of: "m::S".into(),
                    says: vec!["self.a <= self.b".into(), "self.a != 0".into()],
                    as_long_as: Vec::new(),
                    but_for: vec!["m::S::set".into()],
                }),
            ),
            ("b\n", failed("line\nline\r\\t\\", Some(""))),
            ("c", failed("", None)),
        ]
        .map(|(n, c)| (n.to_string(), c))
        .into();
        store.save(&entries).unwrap();
        assert_eq!(store.load(), entries);
        std::fs::write(&store.file, "V\ta\tx\t1\t0\t0\t0\nV\ta\t2\t1\nV\ta\t2\t1\t2\t0\t0\t`f`\nS\ta\tS\t1\t0\t0\nF\tshort\nF\ta\tk\td\t\t1:x:f\nnothing\n")
            .unwrap();
        assert!(store.load().is_empty(), "a line that is not whole is no verdict");
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
