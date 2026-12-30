//! Items that are declared in a method, under the paths that they have in the source.
//!
//! What a function has in its body has nothing to do with what the type of the function has: the
//! `K` of `V::<T>::f::K` is no constant of `V`. rustc prints all that is in front of such an item
//! as it is around the function, with its arguments and its trait, and that says little of the item
//! and is easily taken for something else. So here is, once and before anything reads the dump, the
//! path of the declaration put in its place: `impl#3::f::K`, in the fourth `impl` of the crate.
//!
//! One that is not found, or could be one of two, gets a path that is nobody's.

use crate::mir::link::pairing::Places;
use crate::mir::parse::Ty;
use crate::mir::parse::literal_end;
use crate::mir::parse::path::{is_path_suffix, readable, split_as, tail, type_args, type_head};
use crate::mir::spec::Specs;
use crate::mir::spec::krate::{Crate, ImplDef, TraitId};
use std::borrow::Cow;
use std::collections::BTreeMap;

/// What a name of the source has in it that no name of Rust has: the number of an `impl`.
pub(crate) const IMPL: &str = "impl#";

/// What a path begins with whose item was not found.
const NOBODY: &str = "nobody#";

/// Whether a path of the source leads through a method of an `impl`, or to one.
pub(crate) fn is_in_an_impl(path: &str) -> bool {
    path.contains(IMPL)
}

/// A text of a report with such paths as one would say them: `V::f::K`.
pub(crate) fn shown(text: &str, krate: &Crate) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find(IMPL) {
        out.push_str(&rest[..i]);
        let number = &rest[i + IMPL.len()..];
        let len = number.find(|c: char| !c.is_ascii_digit()).unwrap_or(number.len());
        match number[..len].parse().ok().and_then(|n: usize| krate.impls.get(n)) {
            Some(ImplDef { label, of: Some(of), .. }) => {
                out.push_str(&format!("<{label} as {}>", tail(&of.path)));
            }
            Some(block) => out.push_str(&block.label),
            None => out.push_str(&rest[i..i + IMPL.len() + len]),
        }
        rest = &number[len..];
    }
    out.push_str(rest);
    readable(&out).replace(&format!("{NOBODY}::"), "")
}

/// A dump with each path to an item in a method as the source has it.
pub(crate) fn by_declaration<'t>(dump: &'t str, specs: &Specs) -> Cow<'t, str> {
    let nested = Nested::of(&specs.krate);
    let mut places = Places::new(specs);
    let (mut out, mut done) = (String::new(), 0);
    let mut from = 0;
    for line in dump.split_inclusive('\n') {
        if line.contains("::") && !is_of_bytes(line) {
            let of_a_static = nested.of_a_static(line, &mut places);
            if let Some(new) = nested.line(of_a_static.as_deref().unwrap_or(line)).or(of_a_static) {
                out.push_str(&dump[done..from]);
                out.push_str(&new);
                done = from + line.len();
            }
        }
        from += line.len();
    }
    if done == 0 {
        return Cow::Borrowed(dump);
    }
    out.push_str(&dump[done..]);
    Cow::Owned(out)
}

/// Whether a line shows what is in some memory, `0x10 │ 61 3a 3a 62 │ a::b`, which is no code.
fn is_of_bytes(line: &str) -> bool {
    line.split_once('│').is_some_and(|(before, _)| !before.contains(['"', '\'']))
}

/// An item that is declared in a method.
struct Item<'k> {
    /// The path from the function on: `["f", "K"]`.
    names: Vec<&'k str>,
    /// The `impl` that the function is in.
    block: usize,
    /// The whole path.
    path: &'k str,
}

struct Nested<'k> {
    krate: &'k Crate,
    /// By their last names.
    items: BTreeMap<&'k str, Vec<Item<'k>>>,
}

/// A part of a path.
#[derive(Clone, Debug)]
struct Segment {
    /// `V`, `{closure#0}`, `promoted[1]`, or `<V<T> as Tr>` with its brackets.
    name: String,
    /// `<T>` or `::<T>`, or nothing.
    args: String,
}

impl Segment {
    fn is_qualified(&self) -> bool {
        self.name.starts_with('<')
    }

    /// Whether this is something that the compiler made, which has a name of another kind.
    fn is_made(&self) -> bool {
        self.name.starts_with('{') || self.name.ends_with(']')
    }
}

impl<'k> Nested<'k> {
    fn of(krate: &'k Crate) -> Self {
        let types = krate.structs.iter().map(|d| &d.path);
        let types = types.chain(krate.enums.iter().map(|d| &d.path)).chain(&krate.unions);
        let values = krate.fns.iter().map(|f| &f.path).chain(krate.consts.iter().map(|c| &c.path));
        let mut items: BTreeMap<&str, Vec<Item<'_>>> = BTreeMap::new();
        let others = krate.statics.iter().chain(krate.traits.iter().map(|t| &t.path));
        for path in types.chain(values).chain(others) {
            let Some((_, last)) = path.rsplit_once(IMPL) else { continue };
            let mut names = last.split("::");
            let block = names.next().and_then(|n| n.parse().ok());
            let (Some(block), names) = (block, names.collect::<Vec<_>>()) else { continue };
            // One alone is of the `impl` itself.
            if let [_, .., last] = names[..] {
                items.entry(last).or_default().push(Item { names, block, path });
            }
        }
        // A `cfg` can leave out all but one of them.
        for alike in items.values_mut() {
            alike.dedup_by(|a, b| a.path == b.path);
        }
        Nested { krate, items }
    }

    /// The line over a `static` in a method, with its path, or over a constant that was lifted
    /// out of one. What uses it says no more than that.
    fn of_a_static(&self, line: &str, places: &mut Places<'_>) -> Option<String> {
        let word = ["static mut ", "static ", "const "].iter().find(|w| line.starts_with(**w))?;
        let name = &line[word.len()..];
        let at = name.find("<impl at ")?;
        let end = name[at..].find(">::").map(|i| at + i + 3)?;
        let name = &name[..end + name[end..].find(": ")?];
        let (of, made) = match name.find("::promoted[") {
            Some(i) => (&name[..i], &name[i..]),
            None => (name, ""),
        };
        let path = places.read_all(&[of]).pop()?.path?;
        let known = path.contains(IMPL) && self.krate.statics.contains(&path);
        known.then(|| format!("{word}{path}{made}{}", &line[word.len() + name.len()..]))
    }

    /// A line of the dump, or `None` when nothing in it is another.
    fn line(&self, line: &str) -> Option<String> {
        let mut out = String::with_capacity(line.len());
        self.text(line, &mut out);
        (out != line).then_some(out)
    }

    /// Copy a text and rewrite the paths in it.
    fn text(&self, text: &str, out: &mut String) {
        let mut at = 0;
        while let Some(c) = text[at..].chars().next() {
            if let Some(end) = literal_end(text, at) {
                out.push_str(&text[at..end]);
                at = end;
            } else if text[at..].starts_with("//") {
                out.push_str(&text[at..]);
                return;
            } else if c == '{' && closure_end(&text[at..]).is_some() {
                let end = at + closure_end(&text[at..]).unwrap_or(1);
                out.push_str(&text[at..end]);
                at = end;
            } else if is_word(c) || c == '<' {
                at += self.path(&text[at..], out);
            } else {
                // The name of a lifetime is not the start of a path.
                let word = if c == '\'' { word_len(&text[at + 1..]) } else { 0 };
                let end = at + c.len_utf8() + word;
                out.push_str(&text[at..end]);
                at = end;
            }
        }
    }

    /// Copy the path that a text begins with, as the source has it, and say how long it was.
    fn path(&self, text: &str, out: &mut String) -> usize {
        let mut segments: Vec<Segment> = Vec::new();
        let mut at = 0;
        loop {
            let rest = &text[at..];
            let len = match rest.chars().next() {
                Some('<') => closing(rest),
                Some('{') => closure_end(rest),
                Some(c) if is_word(c) => Some(word_len(rest)),
                _ => None,
            };
            let Some(len) = len else { break };
            let len = match rest[len..].starts_with('[') && &rest[..len] == "promoted" {
                true => rest.find(']').map_or(len, |end| end + 1),
                false => len,
            };
            let name = match rest.starts_with('<') && !rest.starts_with("<impl at ") {
                true => self.inside(&rest[..len]),
                false => rest[..len].to_string(),
            };
            at += len;
            let rest = &text[at..];
            let turbofish = if rest.starts_with("::<") { 2 } else { 0 };
            // `m::<impl u8>::f` goes on with a segment of its own.
            let own = rest[turbofish..].starts_with("<impl ")
                && closing(&rest[turbofish..])
                    .is_some_and(|len| rest[turbofish + len..].starts_with("::"));
            let args = match rest[turbofish..].starts_with('<') && !own {
                true => closing(&rest[turbofish..]).map(|len| turbofish + len),
                false => None,
            };
            let new = args.map_or(String::new(), |len| {
                format!("{}{}", &rest[..turbofish], self.inside(&rest[turbofish..len]))
            });
            segments.push(Segment { name, args: new });
            at += args.unwrap_or(0);
            let goes_on = text[at..].strip_prefix("::").and_then(|rest| rest.chars().next());
            if !goes_on.is_some_and(|c| is_word(c) || c == '<' || c == '{') {
                break;
            }
            at += 2;
        }
        if segments.is_empty() {
            // A `<` that is an operator, or the start of something that is not known.
            out.push('<');
            return 1;
        }
        self.write(segments, out);
        at
    }

    /// `<…>` with the paths in it rewritten.
    fn inside(&self, brackets: &str) -> String {
        let mut out = String::from("<");
        self.text(&brackets[1..brackets.len() - 1], &mut out);
        out.push('>');
        out
    }

    /// Write a path, with what is in front of an item in a method as the source has it.
    fn write(&self, mut segments: Vec<Segment>, out: &mut String) {
        // The dump says where the `impl` is that a body is of, and is read where it is linked.
        let is_of_a_body = segments.iter().any(|s| s.name.starts_with("<impl at "));
        let mut last = 2;
        while last < segments.len() && !is_of_a_body {
            let Some(path) = self.declared(&segments[..=last]) else {
                last += 1;
                continue;
            };
            let names = path.split("::").map(|n| Segment { name: n.into(), args: String::new() });
            let args = std::mem::take(&mut segments[last].args);
            let mut all: Vec<Segment> = names.collect();
            all.last_mut().into_iter().for_each(|s| s.args.clone_from(&args));
            // What is in there can have methods with items as well.
            let next = all.len() + 1;
            all.extend(segments.drain(last + 1..));
            (segments, last) = (all, next);
        }
        let around = |i: usize| segments[i].is_qualified() || !segments[i].args.is_empty();
        // What the compiler made in a function is looked up by the function.
        let made = segments.iter().rev().take_while(|s| s.is_made()).count();
        let last_around = (0..(segments.len() - made).saturating_sub(2)).rev().find(|&i| around(i));
        if let Some(i) = last_around.filter(|_| !is_of_a_body) {
            let nobody = Segment { name: NOBODY.into(), args: String::new() };
            segments.splice(..=i, [nobody]);
        }
        for (i, s) in segments.iter().enumerate() {
            out.push_str(if i == 0 { "" } else { "::" });
            out.push_str(&s.name);
            out.push_str(&s.args);
        }
    }

    /// The path of the declaration that is printed as this, if it is in a method.
    fn declared(&self, printed: &[Segment]) -> Option<&'k str> {
        let named: Vec<&Segment> = printed.iter().filter(|s| !s.is_made()).collect();
        let mut hits: Vec<(&Item<'k>, &[&Segment])> = Vec::new();
        for item in self.items.get(printed.last()?.name.trim_start_matches("r#"))? {
            let Some(from) = named.len().checked_sub(item.names.len()).filter(|n| *n > 0) else {
                continue;
            };
            let (around, names) = named.split_at(from);
            let plain = |name: &str| name.strip_prefix("r#").unwrap_or(name).to_string();
            let same = names.iter().zip(&item.names).all(|(s, name)| plain(&s.name) == **name);
            if same && self.is_block(item.block, around) {
                hits.push((item, around));
            }
        }
        if hits.len() > 1 {
            hits.retain(|(item, around)| self.is_exactly(item.block, around));
        }
        match hits[..] {
            [(item, _)] => Some(item.path),
            _ => None,
        }
    }

    /// Whether what is around a method can be this `impl`.
    fn is_block(&self, block: usize, around: &[&Segment]) -> bool {
        let of = &self.krate.impls[block].of;
        let same = |ty: &Ty| self.krate.is_one_kind(ty, &self.krate.impls[block].ty);
        let is_trait = |printed: &str| match of.as_ref().map(|of| &of.id) {
            Some(TraitId::Local(t)) => {
                let path = &self.krate.traits[*t].path;
                path == printed || is_path_suffix(path, printed)
            }
            Some(TraitId::External(path)) => tail(path) == tail(printed),
            Some(TraitId::Unknown) | None => false,
        };
        match (around, of) {
            ([only], Some(_)) if only.is_qualified() && !only.name.starts_with("<impl ") => {
                let (ty, printed) = split_as(&only.name[1..only.name.len() - 1]);
                let Some(printed) = printed.map(type_head) else { return false };
                is_trait(printed) && same(&Ty::parse(ty))
            }
            // One that is not where its type is: `m::<impl Tr for n::S>`.
            ([within @ .., last], _) if last.name.starts_with("<impl ") => {
                let block = &self.krate.impls[block];
                let within = joined(within);
                let inner = &last.name["<impl ".len()..last.name.len() - 1];
                let (printed, ty) = split_for(inner);
                (block.within == within || is_path_suffix(&block.within, &within))
                    && of.is_some() == printed.is_some()
                    && printed.is_none_or(|printed| is_trait(type_head(printed)))
                    && same(&Ty::parse(ty))
            }
            ([.., last], None) if !last.is_qualified() => same(&Ty::parse(&joined(around))),
            _ => false,
        }
    }

    /// Whether it is this one of two that are for one type with other arguments.
    fn is_exactly(&self, block: usize, around: &[&Segment]) -> bool {
        let block = &self.krate.impls[block];
        let (printed, ty) = match around {
            [.., last] if last.name.starts_with("<impl ") => {
                let (printed, ty) = split_for(&last.name["<impl ".len()..last.name.len() - 1]);
                (printed, ty.to_string())
            }
            [only] if only.is_qualified() => {
                let (ty, printed) = split_as(&only.name[1..only.name.len() - 1]);
                (printed, ty.to_string())
            }
            _ => (None, joined(around)),
        };
        let same_args = match (printed.map(type_args), &block.of) {
            (Some(printed), Some(of)) => self.are_alike(&printed, &of.args),
            (None, None) => true,
            _ => false,
        };
        same_args && self.is_alike(&Ty::parse(&ty), &block.ty)
    }

    /// Whether two types are the same, though one may be written with more of its path.
    fn is_alike(&self, a: &Ty, b: &Ty) -> bool {
        match (a, b) {
            (Ty::Other(x), Ty::Other(y)) => {
                self.krate.is_one_kind(a, b) && self.are_alike(&type_args(x), &type_args(y))
            }
            (Ty::Tuple(x), Ty::Tuple(y)) => self.are_alike(x, y),
            (Ty::Array(x, n), Ty::Array(y, m)) => n == m && self.is_alike(x, y),
            (Ty::Slice(x), Ty::Slice(y)) => self.is_alike(x, y),
            (Ty::Ref { to: x, mutable: m }, Ty::Ref { to: y, mutable: n })
            | (Ty::Ptr { to: x, mutable: m }, Ty::Ptr { to: y, mutable: n }) => {
                m == n && self.is_alike(x, y)
            }
            _ => a == b,
        }
    }

    fn are_alike(&self, a: &[Ty], b: &[Ty]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(a, b)| self.is_alike(a, b))
    }
}

/// Split `Tr for S` into the trait and the type. An `impl` of no trait has only the type.
fn split_for(inner: &str) -> (Option<&str>, &str) {
    let mut depth = 0;
    for (i, c) in inner.char_indices() {
        match c {
            '<' | '(' | '[' | '{' => depth += 1,
            '>' if inner[..i].ends_with('-') => {}
            '>' | ')' | ']' | '}' => depth -= 1,
            ' ' if depth == 0 && inner[i..].starts_with(" for ") => {
                return (Some(&inner[..i]), &inner[i + 5..]);
            }
            _ => {}
        }
    }
    (None, inner)
}

/// The type that some parts of a path name.
fn joined(segments: &[&Segment]) -> String {
    let parts = segments.iter().map(|s| format!("{}{}", s.name, s.args.trim_start_matches("::")));
    parts.collect::<Vec<_>>().join("::")
}

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// How long the name is that a text begins with. `r#fn` is one, and so is `impl#3`.
fn word_len(text: &str) -> usize {
    text.find(|c| !is_word(c) && c != '#').unwrap_or(text.len())
}

/// Where the `<` that a text begins with is closed: behind its `>`.
fn closing(text: &str) -> Option<usize> {
    let (mut depth, mut at) = (0usize, 0);
    while let Some(c) = text[at..].chars().next() {
        if let Some(end) = literal_end(text, at) {
            at = end;
            continue;
        }
        match c {
            '<' | '(' | '[' | '{' => depth += 1,
            '>' if text[..at].ends_with(['-', '=']) => {}
            '>' | ')' | ']' | '}' => depth -= 1,
            _ => {}
        }
        at += c.len_utf8();
        if depth == 0 {
            return Some(at);
        }
    }
    None
}

/// Where `{closure#0}` or `{closure@a.rs:1:2: 3:4}` ends, and whatever else is a name in braces.
fn closure_end(text: &str) -> Option<usize> {
    let end = text.find('}')?;
    let name = text[1..end].find(|c: char| !is_word(c) && c != ' ')?;
    text[1 + name..].starts_with(['#', '@']).then_some(end + 1)
}
