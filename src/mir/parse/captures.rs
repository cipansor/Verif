//! What a closure takes with it that the dump leaves out.
//!
//! A closure can take two parts of one variable, `s.a` and `s.b`, each on its own. Before 1.100
//! rustc prints what it is made of by the names of the variables, one for each, and so all that
//! is left of the two is `{closure@f.rs:1:2: 1:5} { s: move _6 }`. The body says how many there
//! are, and of what types.
//!
//! What is taken by reference is put into a variable first, right before the closure is made and
//! in the order of its fields. One that nothing else reads is what is missing. Where that leaves
//! any doubt, the closure is made of something that nobody can read, and is not known.

use std::borrow::Cow;
use std::collections::BTreeMap;

const TYPE: &str = "{closure@";

/// What stands for a field of which it is not known what is put there.
pub(crate) const LEFT_OUT: &str = "_: move ?";

/// The function that a line is in, by its first and last line.
type Body = std::ops::Range<usize>;

/// Put what is missing behind what is printed.
pub(super) fn complete(dump: &str) -> Cow<'_, str> {
    if !dump.contains(TYPE) {
        return Cow::Borrowed(dump);
    }
    let lines: Vec<&str> = dump.split_inclusive('\n').collect();
    let bodies = bodies(&lines);
    // The types of what each takes with it. `None` for one whose bodies do not agree.
    let mut taken: BTreeMap<&str, Option<Vec<&str>>> = BTreeMap::new();
    for body in &bodies {
        if let Some(ty) = closure_of(lines[body.start]) {
            let tys = fields(&lines[body.clone()]);
            let known = taken.entry(ty).or_insert_with(|| tys.clone());
            if *known != tys {
                *known = None;
            }
        }
    }
    let mut changed: BTreeMap<usize, String> = BTreeMap::new();
    for body in &bodies {
        let within = &lines[body.clone()];
        for (i, line) in within.iter().enumerate() {
            let line =
                made(line).and_then(|(ty, there)| completed(within, i, there, taken.get(ty)));
            changed.extend(line.map(|line| (body.start + i, line)));
        }
    }
    if changed.is_empty() {
        return Cow::Borrowed(dump);
    }
    let line = |(n, line)| changed.get(&n).map_or(line, String::as_str);
    Cow::Owned(lines.into_iter().enumerate().map(line).collect())
}

fn bodies(lines: &[&str]) -> Vec<Body> {
    let mut out: Vec<Body> = Vec::new();
    for (n, line) in lines.iter().enumerate() {
        if line.starts_with([' ', '\n', '\r', '/']) {
            continue;
        }
        if let (true, Some(last)) = (line.starts_with('}'), out.last_mut()) {
            last.end = last.end.min(n + 1);
        } else if line.trim_end().ends_with('{') || line.contains(" { // ") {
            out.push(n..lines.len());
        }
    }
    out
}

/// The closure whose body begins on this line.
fn closure_of(line: &str) -> Option<&str> {
    let (_, first) = line.strip_prefix("fn ")?.split_once("(_1: ")?;
    let first = first.trim_start_matches('&').trim_start_matches("mut ");
    first.starts_with(TYPE).then(|| first.find('}').map(|i| &first[..=i]))?
}

/// The types of the fields of a closure, by the names that they have in its body. There is a
/// line for each: `debug s__a => (*((*_1).0: &mut u8));`.
fn fields<'t>(body: &[&'t str]) -> Option<Vec<&'t str>> {
    let mut out: BTreeMap<usize, &str> = BTreeMap::new();
    for line in body.iter().filter_map(|l| l.trim_start().strip_prefix("debug ")) {
        let Some((_, place)) = line.split_once(" => ") else { continue };
        for of in ["(_1.", "((*_1)."] {
            let Some((_, rest)) = place.split_once(of) else { continue };
            let (n, rest) = rest.split_once(": ")?;
            out.insert(n.parse().ok()?, &rest[..closing(rest)?]);
        }
    }
    let all = out.keys().copied().eq(0..out.len());
    all.then(|| out.into_values().collect())
}

/// Where the bracket ends that a text is in.
fn closing(s: &str) -> Option<usize> {
    let mut depth = 0;
    let mut before = ' ';
    for (i, c) in s.char_indices() {
        match c {
            '(' | '[' | '{' | '<' => depth += 1,
            ')' | ']' | '}' if depth == 0 => return Some(i),
            ')' | ']' | '}' => depth -= 1,
            '>' if before != '-' => depth -= 1,
            _ => {}
        }
        before = c;
    }
    None
}

/// The closure that a line makes, and what it is made of there: `_5 = {closure@…} { a: move _4 };`
/// or `_5 = {closure@…};`.
fn made(line: &str) -> Option<(&str, &str)> {
    let (to, of) = line.trim_start().split_once(" = ")?;
    let rest = of.strip_prefix(TYPE).filter(|_| to.starts_with(['_', '(']))?;
    let end = TYPE.len() + rest.find('}')? + 1;
    let there = of[end..].strip_prefix(" { ").and_then(|r| Some(&r[..closing(r)?]));
    Some((&of[..end], there.unwrap_or("").trim()))
}

/// The line that makes a closure with all that it takes, where that is not what is printed.
fn completed(
    body: &[&str],
    at: usize,
    there: &str,
    tys: Option<&Option<Vec<&str>>>,
) -> Option<String> {
    let line = body[at];
    let printed = parts(there);
    if let Some(Some(tys)) = tys {
        if tys.len() == printed.len() {
            return None;
        }
        let found = tys.get(printed.len()..).and_then(|rest| missing(body, at, &printed, rest));
        if let Some(found) = found {
            let more: String = found.iter().map(|local| format!(", _: move {local}")).collect();
            return Some(line.replacen(there, &format!("{there}{more}"), 1));
        }
    }
    let semicolon = line.rfind(';').unwrap_or(line.len());
    let (before, after) = line.split_at(semicolon);
    let before = before.strip_suffix(" }").map_or(format!("{before} {{ "), |b| format!("{b}, "));
    Some(format!("{before}{LEFT_OUT} }}{after}"))
}

/// The parts of a list, whatever is in brackets there.
fn parts(list: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let (mut depth, mut from, mut before) = (0, 0, ' ');
    for (i, c) in list.char_indices() {
        match c {
            '(' | '[' | '{' | '<' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '>' if before != '-' => depth -= 1,
            ',' if depth == 0 => {
                out.push(list[from..i].trim());
                from = i + 1;
            }
            _ => {}
        }
        before = c;
    }
    out.push(list[from..].trim());
    out.retain(|p| !p.is_empty());
    out
}

/// The variables that hold what a closure takes behind what is printed, which these are the
/// types of.
fn missing<'t>(
    body: &[&'t str],
    at: usize,
    printed: &[&str],
    tys: &[&str],
) -> Option<Vec<&'t str>> {
    // Whatever is put into a variable between the last that is printed and the closure is part
    // of what it takes, or of what that is worked out from.
    let (_, last) = printed.last()?.rsplit_once(": move ")?;
    let assigned = |line: &&'t str| {
        let (to, _) = line.trim_start().split_once(" = ")?;
        to.strip_prefix('_')?.bytes().all(|b| b.is_ascii_digit()).then_some(to)
    };
    let before = &body[..at];
    let from = before.iter().rposition(|l| assigned(l) == Some(last))?;
    let same_block = |l: &&str| !l.trim_end().ends_with([']', '{', '}']) && !l.contains(" -> ");
    if !before[from..].iter().all(same_block) {
        return None;
    }
    let left = before[from + 1..].iter().filter_map(assigned);
    let left: Vec<&str> = left.filter(|local| is_unread(body, local)).collect();
    let fits = |(local, ty): (&&str, &&str)| declared(body, local) == Some(ty);
    (left.len() == tys.len() && left.iter().zip(tys).all(fits)).then_some(left)
}

/// The type that a variable is declared with.
fn declared<'t>(body: &[&'t str], local: &str) -> Option<&'t str> {
    body.iter().find_map(|line| {
        let line = line.trim_start().strip_prefix("let ")?;
        let line = line.strip_prefix("mut ").unwrap_or(line);
        let ty = line.strip_prefix(local)?.strip_prefix(": ")?;
        Some(&ty[..ty.find(';')?])
    })
}

/// Whether nothing is done with a variable but to give it a value, once.
fn is_unread(body: &[&str], local: &str) -> bool {
    let mut written = 0;
    body.iter().all(|line| {
        let line = line.trim_start();
        let ends = |rest: &str| !rest.starts_with(|c: char| c.is_ascii_digit());
        let times = line.match_indices(local).filter(|(i, _)| ends(&line[i + local.len()..]));
        let first = line.strip_prefix(local);
        let is_written = first.is_some_and(|rest| rest.starts_with(" = "));
        written += usize::from(is_written);
        let is_let = line.starts_with("let ");
        let is_storage = line.starts_with("StorageLive(") || line.starts_with("StorageDead(");
        times.count() <= usize::from(is_written || is_let || is_storage)
    }) && written == 1
}
