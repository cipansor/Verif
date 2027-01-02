//! What is printed.

use crate::json::{Json, object};
use crate::project::Unit;
use verif::mir::verify::{FileReport, FnOutcome, Found, Reason, Site, Unchecked};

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
            let (label, mut detail) = match outcome {
                FnOutcome::Verified {
                    obligations,
                    panics_ruled_out,
                    as_long_as,
                    one_step_each,
                    given,
                    processor,
                    may_not_end,
                } => {
                    let fields = vec![
                        ("obligations", Json::from(*obligations)),
                        ("panics_ruled_out", (*panics_ruled_out).into()),
                        ("as_long_as", list(as_long_as)),
                        ("one_step_each", list(one_step_each)),
                        ("given", list(given)),
                        ("processor", list(processor)),
                        ("may_not_end", sites(report, may_not_end)),
                    ];
                    ("verified", fields)
                }
                FnOutcome::Failed { kind, detail, clause, at } => {
                    let mut fields = vec![
                        ("obligation", kind.as_str().into()),
                        ("detail", detail.as_str().into()),
                        ("at", sites(report, at)),
                    ];
                    if let Some(clause) = clause {
                        fields.push(("clause", clause.as_str().into()));
                    }
                    ("failed", fields)
                }
                FnOutcome::Incomplete { reasons } => ("incomplete", {
                    let one = |r: &Reason| {
                        object([("why", r.why.as_str().into()), ("at", sites(report, &r.at))])
                    };
                    vec![("reasons", reasons.iter().map(one).collect::<Vec<_>>().into())]
                }),
                FnOutcome::Skipped { reason } => ("skipped", {
                    let none = Vec::<Json>::new().into();
                    let reason = object([("why", reason.as_str().into()), ("at", none)]);
                    vec![("reasons", vec![reason].into())]
                }),
            };
            let mut fields = vec![("name", name.as_str().into()), ("outcome", label.into())];
            fields.extend(place(report, report.places.get(name)));
            fields.append(&mut detail);
            if let Some(bound) = report.bounds.get(name) {
                fields.retain(|(name, _)| *name != "one_step_each");
                fields.push(("steps", bound.most.as_str().into()));
                fields.push(("one_step_each", list(&bound.one_step_each)));
            }
            Json::Object(fields.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
        });
        let unchecked = |all: &[Unchecked]| -> Json {
            let one = |m: &Unchecked| {
                let mut fields =
                    vec![("name", m.name.as_str().into()), ("why", m.why.as_str().into())];
                fields.extend(place(report, Some(&m.at)));
                Json::Object(fields.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
            };
            all.iter().map(one).collect::<Vec<_>>().into()
        };
        object([
            ("crate", unit.label.as_str().into()),
            ("file", shown(report, None).into()),
            ("edition", unit.dump.edition.as_str().into()),
            ("outcomes", outcomes.collect::<Vec<_>>().into()),
            ("not_checked", unchecked(&report.missing)),
            ("not_in_this_build", unchecked(&report.left_out)),
            ("not_run", list(&report.not_run)),
            ("relies_on", list(&report.relies_on)),
            ("apart", list(&report.apart)),
            ("found", report.found.iter().map(found).collect::<Vec<_>>().into()),
        ])
    };
    object([("crates", results.iter().map(one).collect::<Vec<_>>().into()), ("summary", summary)])
}

fn list(all: &[String]) -> Json {
    all.iter().map(|n| n.as_str().into()).collect::<Vec<Json>>().into()
}

fn found(it: &Found) -> Json {
    let (says, as_long_as) = (list(&it.says), list(&it.as_long_as));
    object([("struct", it.of.as_str().into()), ("says", says), ("as_long_as", as_long_as)])
}

/// The file, line and column of a place, or of a report's root file without them.
fn place(report: &FileReport, at: Option<&Site>) -> Vec<(&'static str, Json)> {
    let mut fields = vec![("file", shown(report, at).into())];
    if let Some(at) = at.filter(|at| at.line > 0) {
        fields.extend([("line", at.line.into()), ("column", at.col.into())]);
    }
    fields
}

/// Some places, innermost first.
fn sites(report: &FileReport, at: &[Site]) -> Json {
    let one = |at: &Site| {
        let fields = place(report, Some(at)).into_iter();
        Json::Object(fields.map(|(k, v)| (k.to_string(), v)).collect())
    };
    at.iter().map(one).collect::<Vec<_>>().into()
}

/// SARIF 2.1.0, which code scanning puts on the lines of a pull request: a result for each
/// function that is not verified. Only a counterexample is an error.
fn sarif(results: &[(Unit, FileReport)]) -> Json {
    let mut found = Vec::new();
    for (_, report) in results {
        let location = |at: Option<&Site>, text: Option<&str>| {
            let file = object([
                ("uri", uri(&shown(report, at)).into()),
                ("uriBaseId", "%SRCROOT%".into()),
            ]);
            let mut place = vec![("artifactLocation".to_string(), file)];
            if let Some(at) = at.filter(|at| at.line > 0) {
                let region = [("startLine", at.line.into()), ("startColumn", at.col.into())];
                place.push(("region".into(), object(region)));
            }
            let mut fields = vec![("physicalLocation".to_string(), Json::Object(place))];
            if let Some(text) = text {
                fields.push(("message".into(), object([("text", text.into())])));
            }
            Json::Object(fields)
        };
        // At the innermost place, with the calls that led there beside it.
        let mut add = |rule: &str, level: &str, text: String, at: &[&Site]| {
            let calls = at.iter().skip(1).map(|at| location(Some(at), Some("called from here")));
            let calls: Vec<Json> = calls.collect();
            let mut fields = vec![
                ("ruleId".to_string(), rule.into()),
                ("level".to_string(), level.into()),
                ("message".to_string(), object([("text", text.into())])),
                ("locations".to_string(), vec![location(at.first().copied(), None)].into()),
            ];
            if !calls.is_empty() {
                fields.push(("relatedLocations".to_string(), calls.into()));
            }
            found.push(Json::Object(fields));
        };
        for (name, outcome) in &report.outcomes {
            let nowhere: &[Site] = &[];
            let (rule, level, why, at) = match outcome {
                FnOutcome::Verified { .. } => continue,
                FnOutcome::Failed { kind, detail, clause, at } => {
                    let clause = clause.as_ref().map_or(String::new(), |c| format!(" `{c}`"));
                    ("verif.failed", "error", format!("{kind}{clause} — {detail}"), &at[..])
                }
                FnOutcome::Incomplete { reasons } => {
                    let why: Vec<&str> = reasons.iter().map(|r| r.why.as_str()).collect();
                    let at = reasons.first().map_or(nowhere, |r| &r.at);
                    ("verif.incomplete", "warning", why.join("; "), at)
                }
                FnOutcome::Skipped { reason } => {
                    ("verif.skipped", "warning", reason.clone(), nowhere)
                }
            };
            let own = report.places.get(name).filter(|_| at.is_empty());
            let at: Vec<&Site> = at.iter().chain(own).collect();
            add(rule, level, format!("{name}: {why}"), &at);
        }
        for m in &report.missing {
            add("verif.not_checked", "warning", format!("not checked: {m}"), &[&m.at]);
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

/// The file of a place, from the current directory when it is below it.
fn shown(report: &FileReport, at: Option<&Site>) -> String {
    let path = at.and_then(|at| at.file.as_deref()).unwrap_or(&report.source);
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
