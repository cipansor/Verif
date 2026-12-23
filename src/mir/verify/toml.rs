//! The one thing read from a `Cargo.toml`: a value in a table.

/// The value of a scalar key in a table, with its quotes off.
///
/// An inherited one, `edition.workspace = true` or `edition = { workspace = true }`, is
/// `workspace`. This is a reader for the spellings of an edition, not a TOML parser.
pub(super) fn manifest_value(text: &str, table: &str, key: &str) -> Option<String> {
    let mut current = String::new();
    for line in text.lines().map(|l| without_comment(l).trim()) {
        if let Some(header) = line.strip_prefix('[').and_then(|l| l.strip_suffix(']')) {
            current = header.split('.').map(|s| unquoted(s.trim())).collect::<Vec<_>>().join(".");
            continue;
        }
        let Some((k, v)) = line.split_once('=').filter(|_| current == table) else { continue };
        let (k, v) = (unquoted(k.trim()), v.trim());
        let inherited = |v: &str| v.replace(' ', "").contains("workspace=true");
        if k.strip_prefix(key).is_some_and(|k| k.trim() == ".workspace") && v == "true" {
            return Some("workspace".into());
        }
        if k == key {
            return Some(if inherited(v) { "workspace".into() } else { unquoted(v).to_string() });
        }
    }
    None
}

/// Whether a manifest has a table of this name, or one below it.
pub(super) fn has_table(text: &str, table: &str) -> bool {
    text.lines().any(|line| {
        let header = without_comment(line).trim().strip_prefix('[');
        let rest = header.and_then(|h| h.trim_start().strip_prefix(table));
        rest.is_some_and(|r| r.trim_start().starts_with([']', '.']))
    })
}

fn unquoted(s: &str) -> &str {
    ['"', '\''].iter().find_map(|&q| s.strip_prefix(q)?.strip_suffix(q)).unwrap_or(s)
}

/// Drop a trailing comment. A `#` in quotes does not start one.
fn without_comment(line: &str) -> &str {
    let mut quote = None;
    for (i, c) in line.char_indices() {
        match (quote, c) {
            (None, '#') => return &line[..i],
            (None, '"' | '\'') => quote = Some(c),
            (Some(q), c) if q == c => quote = None,
            _ => {}
        }
    }
    line
}
