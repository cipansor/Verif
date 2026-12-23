//! What is printed.

use crate::json::{Json, object};
use crate::project::Unit;
use std::path::Path;
use verif::mir::verify::{FileReport, FnOutcome, Unchecked};

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub enum Format {
    #[default]
    Human,
    Json,
    Sarif,
}

impl Format {
    pub fn parse(name: &str) -> Option<Format> {
        match name {
            "human" => Some(Format::Human),
            "json" => Some(Format::Json),
            "sarif" => Some(Format::Sarif),
            _ => None,
        }
    }

    /// Print the reports of some crates.
    pub fn print(self, results: &[(Unit, FileReport)]) {
        match self {
            Format::Human => human(results),
            Format::Json => println!("{}", json(results)),
            Format::Sarif => println!("{}", sarif(results)),
        }
    }
}

type Count = fn(&FileReport) -> usize;
const COUNTS: [(&str, Count); 5] = [
    ("verified", FileReport::verified),
    ("failed", FileReport::failed),
    ("incomplete", FileReport::incomplete),
    ("skipped", FileReport::skipped),
    ("not_checked", |r| r.missing.len()),
];

fn total(results: &[(Unit, FileReport)], count: fn(&FileReport) -> usize) -> usize {
    results.iter().map(|(_, r)| count(r)).sum()
}

fn human(results: &[(Unit, FileReport)]) {
    for (unit, report) in results {
        println!("{}, {}\n{report}", unit.label, unit.dump.edition);
    }
    let counts =
        COUNTS.map(|(name, count)| format!("{} {}", total(results, count), name.replace('_', " ")));
    println!("{}", counts.join(", "));
    let clean = results.iter().all(|(_, r)| r.is_clean());
    let checked = results.iter().any(|(_, r)| !r.outcomes.is_empty());
    println!(
        "{}",
        match (clean, checked) {
            (false, _) => "verification did not pass",
            (true, true) => "all contracts held",
            // Nothing wrong was found because nothing was looked at.
            (true, false) =>
                "no contracts found: nothing was verified (write `/// requires: …` and \
                 `/// ensures: …`, or a `spec! { … }` block, above a function)",
        }
    );
}

fn json(results: &[(Unit, FileReport)]) -> Json {
    let summary = {
        let counts = COUNTS.map(|(name, count)| (name.to_string(), total(results, count).into()));
        let clean = results.iter().all(|(_, r)| r.is_clean());
        let clean = ("clean".to_string(), clean.into());
        Json::Object(counts.into_iter().chain([clean]).collect())
    };
    let one = |result: &(Unit, FileReport)| {
        let (unit, report) = result;
        let outcomes = report.outcomes.iter().map(|(name, outcome)| {
            let (file, line) = place(report, name);
            let (label, mut detail) = match outcome {
                FnOutcome::Verified { obligations, panics_ruled_out } => (
                    "verified",
                    vec![
                        ("obligations", Json::from(*obligations)),
                        ("panics_ruled_out", (*panics_ruled_out).into()),
                    ],
                ),
                FnOutcome::Failed { kind, detail } => (
                    "failed",
                    vec![("obligation", kind.as_str().into()), ("detail", detail.as_str().into())],
                ),
                FnOutcome::Incomplete { reasons, .. } => {
                    let reasons: Vec<Json> = reasons.iter().map(|r| r.as_str().into()).collect();
                    ("incomplete", vec![("reasons", reasons.into())])
                }
                FnOutcome::Skipped { reason } => {
                    ("skipped", vec![("reasons", vec![reason.as_str().into()].into())])
                }
            };
            let mut fields = vec![
                ("name", name.as_str().into()),
                ("outcome", label.into()),
                ("file", file.into()),
                ("line", line.into()),
            ];
            fields.append(&mut detail);
            Json::Object(fields.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
        });
        let unchecked = |all: &[Unchecked]| -> Json {
            let one = |m: &Unchecked| {
                object([
                    ("name", m.name.as_str().into()),
                    ("why", m.why.as_str().into()),
                    ("file", shown(m.file.as_deref().unwrap_or(&report.source)).into()),
                    ("line", m.line.into()),
                ])
            };
            all.iter().map(one).collect::<Vec<_>>().into()
        };
        object([
            ("crate", unit.label.as_str().into()),
            ("file", shown(&report.source).into()),
            ("edition", unit.dump.edition.as_str().into()),
            ("outcomes", outcomes.collect::<Vec<_>>().into()),
            ("not_checked", unchecked(&report.missing)),
            ("not_in_this_build", unchecked(&report.left_out)),
        ])
    };
    object([("crates", results.iter().map(one).collect::<Vec<_>>().into()), ("summary", summary)])
}

/// SARIF 2.1.0, which code scanning puts on the lines of a pull request: a result for each
/// function that is not verified. Only a counterexample is an error.
fn sarif(results: &[(Unit, FileReport)]) -> Json {
    let mut found = Vec::new();
    let mut add = |rule: &str, level: &str, text: String, file: String, line: usize| {
        let mut place = vec![(
            "artifactLocation".to_string(),
            object([("uri", uri(&file).into()), ("uriBaseId", "%SRCROOT%".into())]),
        )];
        if line > 0 {
            place.push(("region".into(), object([("startLine", line.into())])));
        }
        found.push(object([
            ("ruleId", rule.into()),
            ("level", level.into()),
            ("message", object([("text", text.into())])),
            ("locations", vec![object([("physicalLocation", Json::Object(place))])].into()),
        ]));
    };
    for (_, report) in results {
        for (name, outcome) in &report.outcomes {
            let (rule, level, why) = match outcome {
                FnOutcome::Verified { .. } => continue,
                FnOutcome::Failed { kind, detail } => {
                    ("verif.failed", "error", format!("{kind} — {detail}"))
                }
                FnOutcome::Incomplete { reasons, .. } => {
                    ("verif.incomplete", "warning", reasons.join("; "))
                }
                FnOutcome::Skipped { reason } => ("verif.skipped", "warning", reason.clone()),
            };
            let (file, line) = place(report, name);
            add(rule, level, format!("{name}: {why}"), file, line);
        }
        for m in &report.missing {
            let file = shown(m.file.as_deref().unwrap_or(&report.source));
            add("verif.not_checked", "warning", format!("not checked: {m}"), file, m.line);
        }
    }
    let rules = [
        ("verif.failed", "A contract does not hold, or a panic can be reached"),
        ("verif.incomplete", "A contract could not be decided"),
        ("verif.skipped", "A contract could not be read"),
        ("verif.not_checked", "A contract was checked on nothing"),
    ];
    let rules = rules.map(|(id, text)| {
        object([("id", id.into()), ("shortDescription", object([("text", text.into())]))])
    });
    let driver = object([
        ("name", "verif".into()),
        ("version", env!("CARGO_PKG_VERSION").into()),
        ("informationUri", env!("CARGO_PKG_REPOSITORY").into()),
        ("rules", rules.to_vec().into()),
    ]);
    let run = object([("tool", object([("driver", driver)])), ("results", found.into())]);
    object([
        ("$schema", "https://json.schemastore.org/sarif-2.1.0.json".into()),
        ("version", "2.1.0".into()),
        ("runs", vec![run].into()),
    ])
}

/// Where a function of a report is. The line is 0 when that is not known.
fn place(report: &FileReport, name: &str) -> (String, usize) {
    let known = report.lines.get(name);
    let file = known.and_then(|(f, _)| f.as_deref()).unwrap_or(&report.source);
    (shown(file), known.map_or(0, |(_, line)| *line))
}

/// A path, from the current directory when it is below it.
fn shown(path: &Path) -> String {
    let here = std::env::current_dir().ok();
    let below = here.as_deref().and_then(|d| path.strip_prefix(d).ok());
    below.unwrap_or(path).display().to_string().replace('\\', "/")
}

/// A path as the part of a URI it can be.
fn uri(path: &str) -> String {
    let plain = |b: u8| b.is_ascii_alphanumeric() || b"/-._~".contains(&b);
    path.bytes()
        .map(|b| if plain(b) { char::from(b).to_string() } else { format!("%{b:02X}") })
        .collect()
}
