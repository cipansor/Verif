//! Which item of the source each name of the dump is.

use crate::mir::link::nested::IMPL;
use crate::mir::parse::path::{is_path_suffix, tail};
use crate::mir::spec::Specs;
use crate::mir::spec::krate::Owner;
use std::collections::BTreeMap;
use std::path::Path;

/// The place of the last `impl` in a name, and what the name goes on with.
fn last_block(name: &str) -> Option<(&str, &str)> {
    let from = name.rfind("<impl at ")? + 9;
    let end = from + name[from..].find('>')?;
    Some((&name[from..end], &name[end + 1..]))
}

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
    /// `None` for what is no item of the source: a closure, a promoted constant.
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

    /// The names of the functions of a dump, or of its constants, in the order it has them.
    ///
    /// The `impl`s that a macro makes are all where the macro has the word `impl`, and
    /// what is in them is printed under one name. The dump goes through the crate as the
    /// source reader does, so where both have as many items of a name in the `impl`s at a
    /// place, the first is the first.
    pub(super) fn read_all(&mut self, names: &[&str]) -> Vec<Printed> {
        let mut alike: BTreeMap<(&str, &str), Vec<usize>> = BTreeMap::new();
        for (n, name) in names.iter().enumerate() {
            if let Some((at, item)) = last_block(name) {
                alike.entry((at, item)).or_default().push(n);
            }
        }
        let mut out: Vec<Printed> = names.iter().map(|name| self.read(name)).collect();
        for ((at, item), named) in alike {
            let hits = self.at(at);
            if hits.len() < 2 {
                continue;
            }
            let with: Vec<usize> = hits.into_iter().filter(|&i| self.has(i, item)).collect();
            let agree = with.len() == named.len()
                && with.iter().zip(&named).all(|(&i, &n)| {
                    let before = names[n].find("<impl at ").map_or("", |at| &names[n][..at]);
                    let outer = self.specs.krate.impls[i].within.split(IMPL).next();
                    let (before, outer) =
                        (before.trim_end_matches("::"), outer.unwrap_or("").trim_end_matches("::"));
                    !before.is_empty() && self.specs.krate.prints(outer, before) || before == outer
                });
            for (&n, &i) in named.iter().zip(&with).filter(|_| agree) {
                let within = &self.specs.krate.impls[i].within;
                let own = format!("{IMPL}{i}{item}");
                let path = if within.is_empty() { own } else { format!("{within}::{own}") };
                let path = (!path.contains(['{', '['])).then_some(path);
                out[n] = Printed { path, block: Some(i) };
            }
        }
        out
    }

    /// Whether an `impl` has the item that a name goes on with, as far as the source says it.
    fn has(&self, block: usize, item: &str) -> bool {
        let krate = &self.specs.krate;
        let owner = Owner::Impl(block);
        let name = item.trim_start_matches("::").split("::").next().unwrap_or("");
        let name = name.strip_prefix("r#").unwrap_or(name);
        krate.impls[block].derived
            || krate
                .fns_in(owner)
                .iter()
                .map(|&i| &krate.fns[i])
                .any(|f| f.has_body && f.name == name)
            || krate.const_in(owner, name).is_some()
    }

    fn read(&mut self, name: &str) -> Printed {
        let mut path = String::new();
        let mut block = None;
        let mut rest = name;
        while let Some(i) = rest.find("<impl at ") {
            path.push_str(&rest[..i]);
            let Some(end) = rest[i..].find('>') else { return Printed { path: None, block: None } };
            let Some(id) = self.block(&rest[i + 9..i + end], &path) else {
                return Printed { path: None, block: None };
            };
            path.push_str(&format!("{IMPL}{id}"));
            block = Some(id);
            rest = &rest[i + end + 1..];
        }
        path.push_str(rest);
        // An item inside a closure is printed under it. The source reader sees no closures.
        let mut parts: Vec<&str> = path.split("::").collect();
        if parts.last().is_some_and(|p| p.contains('{') || p.contains('[')) {
            return Printed { path: None, block };
        }
        parts.retain(|p| !p.starts_with("{closure"));
        Printed { path: Some(parts.join("::").replace("r#", "")), block }
    }

    /// The `impl`s at `FILE:LINE:COL: LINE:COL`, in the order of the source.
    fn at(&mut self, at: &str) -> Vec<usize> {
        let place = |at: &str| -> Option<(usize, usize, String)> {
            let (start, _) = at.rsplit_once(": ")?;
            let mut parts = start.rsplitn(3, ':');
            let col = parts.next()?.parse().ok()?;
            let line = parts.next()?.parse().ok()?;
            Some((line, col, parts.next()?.to_string()))
        };
        let Some((line, col, file)) = place(at) else { return Vec::new() };
        let files = self.files(&file);
        let hits = files.iter().filter_map(|f| self.at.get(&(*f, line, col))).flatten();
        hits.copied().collect()
    }

    /// The one of them whose name continues `before`.
    fn block(&mut self, at: &str, before: &str) -> Option<usize> {
        let within = before.trim_end_matches("::");
        let mut hits = self.at(at).into_iter().filter(|&i| {
            let have = &self.specs.krate.impls[i].within;
            within.is_empty() && !self.specs.krate.whole || self.specs.krate.prints(have, within)
        });
        let first = hits.next()?;
        hits.next().is_none().then_some(first)
    }
}

/// Pair each printed name with the one path it can be the end of.
///
/// rustc prints the shortest end of a path that no other item shares, so a name that is a
/// whole path is that item, and otherwise the item is the only one left that ends so. What is
/// `inside` of an `impl` or a trait is always printed with that in front.
pub(super) fn pair(
    names: &[Printed],
    paths: &[&str],
    whole: bool,
    inside: &dyn Fn(usize) -> bool,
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
        let may = |i: usize| !whole && !taken[i] && (name.contains("::") || !inside(i));
        if let Some(hit) = find(name, &|i| may(i) && is_path_suffix(paths[i], name)) {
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
