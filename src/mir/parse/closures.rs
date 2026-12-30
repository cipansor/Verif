//! Closures that print alike.
//!
//! rustc names the type of a closure by where it is written. A macro that is used twice writes
//! two of them at one place: `{closure@src/lib.rs:7:9: 7:12}` is the type of both, and then it
//! is not said which body belongs to which. The order of the dump says that: a function comes
//! before what is in it, and that before the next function.

use crate::mir::parse::program::{COPY, arguments_from, const_word, parse_const_header};
use std::borrow::Cow;
use std::collections::BTreeMap;

const TYPE: &str = "{closure@";

/// An item of a dump: the lines from one that starts in the first column to the next.
struct Item<'t> {
    name: &'t str,
    /// The type that it takes first, if that is a closure's.
    of: Option<&'t str>,
    from: usize,
    to: usize,
}

/// Put a number into the type of each closure that shares it with another, in the closure and
/// in the function that makes it: `{closure@src/lib.rs:7:9: 7:12 #1}`.
///
/// Where the order leaves any doubt, all those at that place are left as they are, and nobody
/// finds the body of one.
pub(super) fn tell_apart(dump: &str) -> Cow<'_, str> {
    let lines: Vec<&str> = dump.split_inclusive('\n').collect();
    let items = items(&lines);
    let mut alike: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, item) in items.iter().enumerate() {
        if let Some(of) = item.of {
            alike.entry(of).or_default().push(i);
        }
    }
    alike.retain(|_, all| all.len() > 1);
    if alike.is_empty() {
        return Cow::Borrowed(dump);
    }
    let mut lines: Vec<Cow<'_, str>> = lines.into_iter().map(Cow::Borrowed).collect();
    for (ty, bodies) in alike {
        let Some(within) = owners(&items, ty, &bodies, &lines) else { continue };
        for (n, parts) in within.into_iter().enumerate() {
            let own = format!("{} #{n}}}", ty.trim_end_matches('}'));
            for line in parts.into_iter().flat_map(|i| items[i].from..items[i].to) {
                if lines[line].contains(ty) {
                    lines[line] = Cow::Owned(lines[line].replace(ty, &own));
                }
            }
        }
    }
    Cow::Owned(lines.concat())
}

/// The items of a dump that are read, which the second one of a function is not that rustc
/// also runs at compile time.
fn items<'t>(lines: &[&'t str]) -> Vec<Item<'t>> {
    let mut out: Vec<Item<'t>> = Vec::new();
    let mut copy = false;
    for (n, line) in lines.iter().enumerate() {
        let line = line.trim_end();
        if line == COPY {
            copy = true;
        }
        if line.starts_with([' ', '}', '/']) || !line.contains('{') {
            continue;
        }
        if let Some(before) = out.last_mut().filter(|i| i.to > n) {
            before.to = n;
        }
        let (name, of) = match line.strip_prefix("fn ") {
            Some(rest) => {
                let Some(open) = arguments_from(rest) else { continue };
                let first = rest[open + 1..].split_once(": ").map_or("", |(_, ty)| ty);
                let first = first.trim_start_matches('&').trim_start_matches("mut ");
                let of = first.starts_with(TYPE).then(|| first.find('}').map(|i| &first[..=i]));
                (rest[..open].trim(), of.flatten())
            }
            None => {
                let word = if line.starts_with("static ") { "static " } else { const_word(line) };
                (parse_const_header(line, word).map_or("", |(name, ..)| name), None)
            }
        };
        if !std::mem::take(&mut copy) {
            out.push(Item { name, of, from: n, to: lines.len() });
        }
    }
    out
}

/// For each of these bodies of closures, the function that it is in and all else that is.
/// `None` unless that is certain of every one.
fn owners(
    items: &[Item<'_>],
    ty: &str,
    bodies: &[usize],
    lines: &[Cow<'_, str>],
) -> Option<Vec<Vec<usize>>> {
    let mut out: Vec<Vec<usize>> = Vec::new();
    for &body in bodies {
        let (owner, _) = items[body].name.rsplit_once("::{closure#")?;
        let first = (0..body).rev().find(|&i| items[i].name == owner)?;
        let inside = |i: &usize| {
            let rest = items[*i].name.strip_prefix(owner);
            rest.is_some_and(|rest| rest.is_empty() || rest.starts_with("::"))
        };
        let end = (body..items.len()).find(|&i| items[i].name == owner).unwrap_or(items.len());
        let own: Vec<usize> = (first..end).filter(inside).collect();
        // It makes this closure, and no other body is of one that it makes here.
        let made = (items[first].from..items[first].to).any(|l| lines[l].contains(ty));
        let of_it = bodies.iter().filter(|b| own.contains(b)).count();
        if !made || of_it != 1 {
            return None;
        }
        out.push(own);
    }
    Some(out)
}
