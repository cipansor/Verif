//! What the documents say about the code and its tests, checked against both.
//!
//! `SOUNDNESS.md` has every wrong answer that was found, each with the test that fails
//! without its fix. That is worth something only while the tests are there and run.

use std::collections::BTreeMap;
use std::path::Path;

/// How many rows the ledger has. A row is added together with this, and none is taken away.
const ROWS: usize = 178;

fn document(name: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(name);
    std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{name}: {e}"))
}

/// The text of every Rust file below some directories, by its path from the root.
fn sources(dirs: &[&str]) -> BTreeMap<String, String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut dirs: Vec<_> = dirs.iter().map(|d| root.join(d)).collect();
    let mut out = BTreeMap::new();
    while let Some(dir) = dirs.pop() {
        for e in std::fs::read_dir(dir).unwrap() {
            let path = e.unwrap().path();
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|e| e == "rs") {
                let name = path.strip_prefix(root).unwrap().display().to_string();
                out.insert(name, std::fs::read_to_string(&path).unwrap());
            }
        }
    }
    out
}

/// The tests in a file: functions with `#[test]` above them, and nothing but attributes
/// in between. A helper that is called alike is none.
fn tests_in(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut is_test = false;
    for line in text.lines().map(str::trim) {
        if line.starts_with("#[") {
            is_test |= line == "#[test]";
            continue;
        }
        if let (true, Some(f)) = (is_test, line.strip_prefix("fn ")) {
            out.push(f.split('(').next().unwrap());
        }
        is_test = false;
    }
    out
}

/// The path of the file each test is in.
fn all_tests(sources: &BTreeMap<String, String>) -> Vec<(&str, &str)> {
    sources
        .iter()
        .flat_map(|(f, t)| tests_in(t).into_iter().map(move |n| (n, f.as_str())))
        .collect()
}

/// What is between backticks.
fn code(text: &str) -> impl Iterator<Item = &str> {
    text.split('`').skip(1).step_by(2)
}

/// Whether a name can only be that of a test: the names of tests are sentences.
fn is_sentence(name: &str) -> bool {
    let word = |c: char| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_';
    name.chars().all(word) && !name.starts_with('_') && name.matches('_').count() >= 4
}

/// The days from 1970-01-01 until a date such as `2026-12-23`.
fn day(date: &str) -> i64 {
    let mut parts = date.split('-').map(|p| p.parse::<i64>().unwrap());
    let [y, m, d] = std::array::from_fn(|_| parts.next().unwrap());
    // A year that starts in March has its leap day at the end.
    let (y, m) = if m > 2 { (y, m - 3) } else { (y - 1, m + 9) };
    365 * y + y / 4 - y / 100 + y / 400 + (153 * m + 2) / 5 + d - 719_469
}

const DIRS: [&str; 3] = ["src", "tests", "verif-arithmetic"];

#[test]
fn every_row_of_the_ledger_has_a_test_that_runs() {
    let ledger = document("SOUNDNESS.md");
    let sources = sources(&DIRS);
    let tests = all_tests(&sources);
    let classes: Vec<&str> = ledger
        .lines()
        .filter_map(|l| l.strip_prefix("| **")?.split_once("** |").map(|(class, _)| class))
        .collect();
    assert_eq!(classes.len(), 5, "{classes:?}");

    let since = std::time::UNIX_EPOCH.elapsed().unwrap().as_secs();
    let today = i64::try_from(since / 86_400).unwrap();
    let mut rows = 0;
    let mut newest = "";
    for line in ledger.lines() {
        let cells: Vec<&str> = line.split(" | ").map(|c| c.trim_matches(['|', ' '])).collect();
        let Ok(number) = cells[0].parse::<usize>() else { continue };
        rows += 1;
        assert_eq!(number, rows, "the rows are counted");
        // A `|` in the first text is more cells, so the others are counted from the end.
        let [.., class, test, commit, date] = &cells[..] else { panic!("{line}") };
        assert!(classes.contains(class), "row {number}: `{class}` is not a class");
        let (files, names): (Vec<&str>, Vec<&str>) = code(test).partition(|c| c.ends_with(".rs"));
        assert!(!names.is_empty() && files.len() == 1, "row {number}: {test}");
        for name in names {
            assert!(tests.contains(&(name, files[0])), "row {number}: no test `{name}` there");
        }
        let hash = commit.trim_matches('`');
        assert!(hash.len() >= 7 && hash.chars().all(|c| c.is_ascii_hexdigit()), "row {number}");
        let digits = date.bytes().filter(u8::is_ascii_digit).count();
        assert!(date.len() == 10 && digits == 8, "row {number}: {date}");
        assert!(day(date) <= today, "row {number}: {date} is still to come");
        newest = newest.max(date);
    }
    assert_eq!(rows, ROWS);
    assert!(ledger.contains(&format!("The last row is of {newest}")), "{newest}");
}

/// The other documents name tests too, for what they claim.
#[test]
fn a_test_that_a_document_names_is_there() {
    let sources = sources(&DIRS);
    let tests = all_tests(&sources);
    let mut named = 0;
    let documents = ["README", "CONTRIBUTING", "docs/build-time", "docs/internals", "docs/mir"];
    let more = ["docs/qualification", "docs/tcb", "docs/testing"];
    for name in documents.iter().chain(&more) {
        for test in code(&document(&format!("{name}.md"))).filter(|c| is_sentence(c)) {
            named += 1;
            assert!(tests.iter().any(|(t, _)| *t == test), "{name}.md names `{test}`");
        }
    }
    assert!(named >= 8, "{named}");
}

#[test]
fn a_date_is_a_day() {
    let days = ["1970-01-01", "1970-03-01", "2000-02-29", "2024-12-31", "2026-12-23"];
    assert_eq!(days.map(day), [0, 59, 11_016, 20_088, 20_810]);
}

#[test]
fn a_helper_is_not_a_test() {
    let text = "#[test]\nfn one() {}\nfn two() {}\n#[test]\n#[should_panic]\nfn three() {}\n";
    assert_eq!(tests_in(text), ["one", "three"]);
}

/// `unsafe` is where the compiler stops checking, so the security policy lists all of it,
/// and each has its reason above it.
#[test]
fn the_unsafe_code_is_what_the_security_policy_lists() {
    let mut found = Vec::new();
    for (name, text) in sources(&["src", "verif-arithmetic/src"]) {
        let mut reason = false;
        for line in text.lines() {
            let line = line.trim();
            // The word in a comment or a text is about it and is none.
            let code = line.split("//").next().unwrap().split('"').next().unwrap();
            let words = code.split(|c: char| !c.is_alphanumeric() && c != '_');
            if words.filter(|w| *w == "unsafe").count() > 0 {
                assert!(reason, "{name}: no `// SAFETY:` above `{line}`");
                let code = code.trim().trim_end_matches(['{', '}', ';']).trim();
                found.push(format!("`{name}`: `{code}`"));
            }
            let between = line.starts_with("// ") || line.starts_with("#[");
            reason = between && (reason || line.starts_with("// SAFETY:"));
        }
    }
    let policy = document("SECURITY.md");
    let listed: Vec<&str> =
        policy.lines().filter_map(|l| l.trim().strip_prefix("- unsafe in ")).collect();
    assert_eq!(found, listed);
}
