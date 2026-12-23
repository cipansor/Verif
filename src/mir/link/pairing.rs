//! Which item of the source each name of the dump is.

use crate::mir::parse::path::{is_path_suffix, tail};
use crate::mir::spec::Specs;
use std::collections::BTreeMap;
use std::path::Path;

/// The same pairing asked the other way round.
pub(super) fn invert(pairs: &[Option<usize>], len: usize) -> Vec<Option<usize>> {
    let mut out = vec![None; len];
    for (i, p) in pairs.iter().enumerate() {
        if let Some(p) = p {
            out[*p] = Some(i);
        }
    }
    out
}

/// A name of the dump, with the place of each `impl` in it replaced by its number.
pub(super) struct Printed {
    /// `None` for what is no item of the source: a closure, a macro's `impl`.
    pub(super) path: Option<String>,
    /// The innermost `impl`.
    pub(super) block: Option<usize>,
}

/// Finds an `impl` by where the dump says it is.
pub(super) struct Places<'a> {
    specs: &'a Specs,
    at: BTreeMap<(usize, usize, usize), Vec<usize>>,
    /// The number of each file name met so far.
    files: BTreeMap<String, Vec<usize>>,
}

impl<'a> Places<'a> {
    pub(super) fn new(specs: &'a Specs) -> Self {
        let mut at: BTreeMap<_, Vec<usize>> = BTreeMap::new();
        for (i, b) in specs.krate.impls.iter().enumerate() {
            at.entry((b.at.file, b.at.pos.line, b.at.pos.col)).or_default().push(i);
        }
        Places { specs, at, files: BTreeMap::new() }
    }

    /// The files a name in the dump can be. A crate read from text alone is one file, and
    /// one file can be two modules.
    pub(super) fn files(&mut self, name: &str) -> Vec<usize> {
        if let Some(known) = self.files.get(name) {
            return known.clone();
        }
        let all = &self.specs.krate.files;
        let same = |p: &Path| p == Path::new(name);
        let find = |ok: &dyn Fn(&Path) -> bool| -> Vec<usize> {
            let hits = all.iter().enumerate().filter(|(_, p)| p.as_deref().is_none_or(ok));
            hits.map(|(i, _)| i).collect()
        };
        let mut found = find(&same);
        if found.is_empty() {
            // The compiler was given the path in other words.
            if let Ok(real) = Path::new(name).canonicalize() {
                found = find(&|p| p.canonicalize().is_ok_and(|p| p == real));
            }
        }
        self.files.insert(name.to_string(), found.clone());
        found
    }

    pub(super) fn read(&mut self, name: &str) -> Printed {
        let mut path = String::new();
        let mut block = None;
        let mut rest = name;
        while let Some(i) = rest.find("<impl at ") {
            path.push_str(&rest[..i]);
            let Some(end) = rest[i..].find('>') else { return Printed { path: None, block: None } };
            let Some(id) = self.block(&rest[i + 9..i + end], &path) else {
                return Printed { path: None, block: None };
            };
            path.push_str(&format!("<impl#{id}>"));
            block = Some(id);
            rest = &rest[i + end + 1..];
        }
        path.push_str(rest);
        // An item inside a closure is printed under it. The source reader sees no closures.
        let mut parts: Vec<&str> = path.split("::").collect();
        if parts.last().is_some_and(|p| p.contains('{') || p.contains('[')) {
            return Printed { path: None, block: None };
        }
        parts.retain(|p| !p.starts_with("{closure"));
        Printed { path: Some(parts.join("::").replace("r#", "")), block }
    }

    /// The `impl` at `FILE:LINE:COL: LINE:COL`, whose name continues `before`.
    fn block(&mut self, at: &str, before: &str) -> Option<usize> {
        let (start, _) = at.rsplit_once(": ")?;
        let mut parts = start.rsplitn(3, ':');
        let col = parts.next()?.parse().ok()?;
        let line = parts.next()?.parse().ok()?;
        let files = self.files(parts.next()?);
        let hits = files.iter().filter_map(|f| self.at.get(&(*f, line, col))).flatten();
        let within = before.trim_end_matches("::");
        let mut hits = hits.copied().filter(|&i| {
            let have = &self.specs.krate.impls[i].within;
            within.is_empty() || have == within || is_path_suffix(have, within)
        });
        let first = hits.next()?;
        hits.next().is_none().then_some(first)
    }
}

/// Pair each printed name with the one path it can be the end of.
///
/// rustc prints the shortest end of a path that no other item shares, so a name that is a
/// whole path is that item, and otherwise the item is the only one left that ends so.
pub(super) fn pair(
    names: &[Printed],
    paths: &[&str],
    usable: &dyn Fn(usize) -> bool,
) -> Vec<Option<usize>> {
    let mut by_tail: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, p) in paths.iter().enumerate() {
        by_tail.entry(tail(p)).or_default().push(i);
    }
    let mut count: BTreeMap<&str, usize> = BTreeMap::new();
    for p in names.iter().filter_map(|n| n.path.as_deref()) {
        *count.entry(p).or_default() += 1;
    }
    let find = |name: &str, ok: &dyn Fn(usize) -> bool| -> Option<usize> {
        let alike = by_tail.get(tail(name))?;
        let mut hits = alike.iter().copied().filter(|&i| ok(i));
        let first = hits.next()?;
        hits.next().is_none().then_some(first)
    };
    let mut taken = vec![false; paths.len()];
    let mut out: Vec<Option<usize>> = names
        .iter()
        .map(|n| {
            let name = n.path.as_deref()?;
            let hit = find(name, &|i| paths[i] == name)?;
            taken[hit] = true;
            (count[name] == 1 && usable(hit)).then_some(hit)
        })
        .collect();
    let mut wanted: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (i, n) in names.iter().enumerate() {
        let Some(name) = n.path.as_deref().filter(|p| out[i].is_none() && count[p] == 1) else {
            continue;
        };
        // A name that is some item's whole path is not another's end.
        if by_tail.get(tail(name)).is_some_and(|v| v.iter().any(|&i| paths[i] == name)) {
            continue;
        }
        if let Some(hit) = find(name, &|i| !taken[i] && is_path_suffix(paths[i], name)) {
            wanted.entry(hit).or_default().push(i);
        }
    }
    for (hit, by) in wanted {
        if let ([i], true) = (by.as_slice(), usable(hit)) {
            out[*i] = Some(hit);
        }
    }
    out
}
