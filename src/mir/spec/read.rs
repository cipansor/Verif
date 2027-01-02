//! From files to items.
//!
//! The reader knows Rust's items and nothing of its expressions: a body is searched for
//! the items declared in it and otherwise passed over. What it does not know it says: a
//! contract over something that is not a function, or inside a macro that is not expanded,
//! ends up in [`Crate::strays`] rather than nowhere.

use crate::mir::parse::path::type_args;
use crate::mir::parse::{Int, Ty};
use crate::mir::spec::Build;
use crate::mir::spec::cfg::{Attr, CfgSet, Chosen, Presence, attr_value, expand};
use crate::mir::spec::clause::{looks_like_block, read_block, read_docs};
use crate::mir::spec::contract::FnContract;
use crate::mir::spec::fragment::item_end;
use crate::mir::spec::krate::*;
use crate::mir::spec::macros::Macro;
use crate::mir::spec::specs::DERIVED;
use crate::mir::spec::token::{Kind, Pos, Token, Tokens, plain, string_value};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::rc::Rc;

/// Read a crate from its root file, following `mod name;`.
///
/// Without a path there is no directory to look for other files in, and each such
/// module is a stray.
pub(crate) fn read_crate(path: Option<&Path>, text: &str, build: &Build) -> Crate {
    // What a name stands for is known when all of the crate is read.
    read(path, text, build, true)
        .or_else(|| read(path, text, build, false))
        .expect("nothing was taken for what it need not be")
}

/// The same. `None` when a macro was taken for `cfg_if!` that can be another one, which it is not
/// unless it `knows_arms`.
fn read(path: Option<&Path>, text: &str, build: &Build, knows_arms: bool) -> Option<Crate> {
    let krate = Crate {
        edition_2015: build.edition_2015,
        features: build.cfg.values("target_feature"),
        ..Crate::default()
    };
    let mut r = Reader {
        krate,
        cfg: &build.cfg,
        open: Vec::new(),
        loops: Vec::new(),
        macros: Vec::new(),
        in_scope: Vec::new(),
        expanded: BTreeSet::new(),
        depth: 0,
        bodies: 0,
        parts: 0,
        knows_arms,
        by_arms: BTreeSet::new(),
        macro_uses: Vec::new(),
        over: Vec::new(),
    };
    r.krate.scopes.push(Scope::default());
    let dir = path.map(|p| p.parent().unwrap_or(Path::new("")).to_path_buf());
    let file = Source { file: 0, dir: dir.clone(), children: dir };
    r.file(path.map(Path::to_path_buf), text, file, 0);
    for l in std::mem::take(&mut r.loops) {
        r.stray(l.at.file, l.at.pos, "a contract over a loop that is in no function");
    }
    if !r.by_arms.iter().all(|(name, module, by_path)| r.is_known(name, *module, *by_path)) {
        return None;
    }
    r.what_is_not_seen();
    r.krate.minds_features = r.krate.text.contains("target_feature");
    Some(r.krate)
}

struct Reader<'c> {
    krate: Crate,
    cfg: &'c CfgSet,
    /// The files being read, outermost first, so that one that includes itself ends.
    open: Vec<PathBuf>,
    /// The loops with a contract in the function being read.
    loops: Vec<LoopDef>,
    /// Every macro of the crate met so far, each with the line of a contract in it.
    macros: Vec<(Rc<Macro>, Option<Place>)>,
    /// Those that are in scope here, by their numbers.
    in_scope: Vec<usize>,
    /// Those that were expanded somewhere.
    expanded: BTreeSet<usize>,
    /// How many expansions this is inside of, and how many bodies.
    depth: usize,
    bodies: usize,
    /// How many parts of macro inputs were numbered.
    parts: usize,
    /// Whether a macro called `cfg_if` is taken for the one that has that name.
    knows_arms: bool,
    /// Those of the kind that were read, the module they are in, and whether by a path.
    by_arms: BTreeSet<(String, ScopeId, bool)>,
    /// The crates that all macros are taken from.
    macro_uses: Vec<String>,
    /// The attributes over the item being read and those it is in, that can be macros.
    over: Vec<Over>,
}

/// How deep macros may expand to one another. It is the limit of `rustc`.
const MAX_EXPANSIONS: usize = 128;

/// The file an item is in, and where the modules it declares are.
#[derive(Clone, Debug)]
struct Source {
    file: usize,
    /// The file's own directory, where a `#[path]` starts.
    dir: Option<PathBuf>,
    /// The directory of the current module's own modules.
    children: Option<PathBuf>,
}

/// The items of one file being read.
struct Items<'r, 'c, 's> {
    r: &'r mut Reader<'c>,
    t: &'s Tokens<'s>,
    src: Source,
    /// True inside a `mod name { … }`, where a `#[path]` starts elsewhere.
    inline: bool,
    /// Whether all that is read here is in the build.
    presence: Presence,
}

/// What stands before an item: its documentation, contract and attributes.
#[derive(Default)]
struct Front {
    contract: FnContract,
    docs: Vec<(usize, String)>,
    attrs: Vec<Attr>,
}

impl Front {
    fn presence(&self, cfg: &CfgSet, t: &Tokens<'_>) -> Presence {
        let mut p = Presence::Yes;
        for a in self.attrs.iter().filter(|a| t.ident(a.from) == Some("cfg")) {
            let open = a.from + 1;
            let here = match t.text(open) == "(" && t.close(open) + 1 == a.to {
                true => cfg.eval(t, open + 1, t.close(open)),
                false => Presence::Unknown,
            };
            p = p.and(match (a.present, here) {
                // The attribute may not be there at all.
                (Presence::Unknown, _) => Presence::Unknown,
                (_, p) => p,
            });
        }
        p
    }
}

impl Reader<'_> {
    fn stray(&mut self, file: usize, pos: Pos, what: impl Into<String>) {
        self.krate.strays.push(Stray { at: Place { file, pos }, what: what.into() });
    }

    /// Read a file's items into a scope.
    fn file(&mut self, path: Option<PathBuf>, text: &str, src: Source, scope: ScopeId) {
        self.krate.files.push(path);
        self.krate.text.push_str(text);
        match Tokens::of_file(text, src.file) {
            Ok(t) => {
                let end = t.list.len();
                let presence = Presence::Yes;
                Items { r: self, t: &t, src, inline: false, presence }.items(
                    scope,
                    0,
                    end,
                    Owner::Free,
                );
            }
            Err(e) => {
                self.krate.not_seen.files = true;
                self.stray(src.file, Pos::default(), format!("the file cannot be read: {e}"));
            }
        }
    }

    /// Whether `cfg_if` or `cfg_select` is the macro that everybody knows by the name in a module
    /// that calls it, by its path or not: nothing that is read here or can be brought in from
    /// elsewhere has the name too.
    fn is_known(&self, name: &str, module: ScopeId, by_path: bool) -> bool {
        let scopes = &self.krate.scopes;
        let is_it = |u: &Use| {
            let path: Vec<&str> =
                u.path.iter().map(String::as_str).filter(|p| !p.is_empty()).collect();
            match name {
                "cfg_if" => matches!(path[..], ["cfg_if"] | ["cfg_if", "cfg_if"]),
                _ => matches!(path[..], ["core" | "std", "cfg_select"]),
            }
        };
        let has = |s: &Scope, n: &str| s.names.contains_key(n);
        let named = |u: &Use| u.name.as_deref() == Some(name);
        let mut uses = scopes.iter().flat_map(|s| &s.uses);
        if self.macros.iter().any(|(m, _)| m.name == name)
            || scopes.iter().any(|s| has(s, name))
            || uses.clone().any(|u| named(u) && !is_it(u))
        {
            return false;
        }
        // What a module names itself goes before all that a glob brings.
        let mut own = scopes.iter().filter(|s| s.module == module).flat_map(|s| &s.uses);
        if own.any(|u| named(u) && u.presence == Presence::Yes) {
            return true;
        }
        let ours = |first: &str| {
            matches!(first, "crate" | "self" | "super" | "std" | "core" | "alloc")
                || scopes.iter().any(|s| has(s, first))
        };
        let foreign = |u: &Use| {
            let first = u.path.iter().find(|p| !p.is_empty());
            u.name.is_none() && !first.is_some_and(|f| ours(f))
        };
        let brings =
            |krate: &String| !matches!(krate.as_str(), "cfg_if" | "std" | "core" | "alloc");
        !uses.clone().any(foreign)
            && !self.macro_uses.iter().any(brings)
            && (by_path
                || name != "cfg_if"
                || uses.any(|u| named(u) && u.presence == Presence::Yes))
    }

    /// Go from the macro calls that were not expanded to what the macros that they name could
    /// make, and report the contracts among that.
    fn what_is_not_seen(&mut self) {
        self.krate.macros = self.macros.iter().map(|(m, _)| m.name.clone()).collect();
        let is_std = |krate: &String| matches!(krate.as_str(), "std" | "core" | "alloc");
        self.krate.uses_macros_of_another = !self.macro_uses.iter().all(is_std);
        let not_seen = &mut self.krate.not_seen;
        // `$m!(…)` calls whichever macro it is given the name of.
        let by_name = self.macros.iter().any(|(m, _)| m.calls_what_it_is_given);
        let names = &self.krate.macros;
        if by_name {
            let named = not_seen.words.iter().filter(|w| names.contains(*w)).cloned();
            not_seen.calls.extend(named.collect::<Vec<_>>());
        }
        // Any word can be the name of a macro that is called with the rest.
        let mut left: Vec<String> = not_seen.of_items.iter().cloned().collect();
        while let Some(name) = left.pop() {
            for (m, _) in self.macros.iter().filter(|(m, _)| m.name == name) {
                let new = m.words.iter().filter(|w| not_seen.of_items.insert((*w).clone()));
                left.extend(new.cloned());
            }
        }
        let mut left: Vec<String> = not_seen.calls.iter().cloned().collect();
        while let Some(name) = left.pop() {
            for (m, _) in self.macros.iter().filter(|(m, _)| m.name == name) {
                for word in &m.words {
                    let call = m.calls.contains(word) || by_name && names.contains(word);
                    if call && not_seen.calls.insert(word.clone()) {
                        left.push(word.clone());
                    }
                    not_seen.words.insert(word.clone());
                }
            }
        }
        not_seen.others = not_seen
            .calls
            .iter()
            .find(|c| !names.contains(*c) && !OF_EXPRESSIONS.contains(&c.as_str()))
            .cloned();
        if not_seen.others.is_some() {
            not_seen.given.extend(not_seen.words.iter().cloned());
        }
        for (n, (m, contract)) in self.macros.iter().enumerate() {
            let Some(at) = contract else { continue };
            if !self.expanded.contains(&n) || self.krate.not_seen.calls.contains(&m.name) {
                let what = format!(
                    "a contract inside the macro `{}!`, whose functions this reader does not see",
                    m.name
                );
                self.krate.strays.push(Stray { at: *at, what });
            }
        }
    }

    fn scope(
        &mut self,
        parent: ScopeId,
        path: String,
        params: Vec<Generic>,
        owner: Owner,
    ) -> ScopeId {
        let module = self.krate.scopes[parent].module;
        let scope =
            Scope { parent: Some(parent), module, path, params, owner, ..Default::default() };
        self.krate.scopes.push(scope);
        self.krate.scopes.len() - 1
    }
}

/// Whether the word at `i` is the name of a macro that is called there. There is a `!` in
/// `a != b` and in `if !a` too.
pub(super) fn is_a_call(t: &Tokens<'_>, i: usize) -> bool {
    let named = t.ident(i).is_some_and(|n| !NOT_MACROS.contains(&n));
    named && t.text(i + 1) == "!" && t.text(i + 2) != "="
}

/// The names of some parameters.
pub(super) fn names(params: &[Generic]) -> Vec<&str> {
    params.iter().map(|p| p.name.as_str()).collect()
}

pub(super) fn join(path: &str, name: &str) -> String {
    match path {
        "" => name.to_string(),
        path => format!("{path}::{name}"),
    }
}

/// The macros of the standard library, which make no item that a trait is implemented by.
const OF_EXPRESSIONS: [&str; 34] = [
    "assert",
    "assert_eq",
    "assert_ne",
    "cfg",
    "column",
    "compile_error",
    "concat",
    "dbg",
    "debug_assert",
    "debug_assert_eq",
    "debug_assert_ne",
    "env",
    "eprint",
    "eprintln",
    "file",
    "format",
    "format_args",
    "include_bytes",
    "include_str",
    "line",
    "matches",
    "module_path",
    "option_env",
    "panic",
    "print",
    "println",
    "stringify",
    "thread_local",
    "todo",
    "unimplemented",
    "unreachable",
    "vec",
    "write",
    "writeln",
];

/// The attributes that the language gives a meaning to. Any other one is a macro of another
/// crate, or a word for one.
const ATTRIBUTES: [&str; 51] = [
    "allow",
    "automatically_derived",
    "bench",
    "cfg",
    "cfg_attr",
    "clippy",
    "cold",
    "collapse_debuginfo",
    "coverage",
    "crate_name",
    "crate_type",
    "debugger_visualizer",
    "deny",
    "deprecated",
    "derive",
    "diagnostic",
    "doc",
    "expect",
    "export_name",
    "feature",
    "forbid",
    "global_allocator",
    "ignore",
    "inline",
    "instruction_set",
    "link",
    "link_name",
    "link_ordinal",
    "link_section",
    "macro_export",
    "macro_use",
    "must_use",
    "naked",
    "no_link",
    "no_mangle",
    "no_std",
    "non_exhaustive",
    "panic_handler",
    "path",
    "proc_macro",
    "proc_macro_attribute",
    "proc_macro_derive",
    "repr",
    "rustfmt",
    "should_panic",
    "target_feature",
    "test",
    "track_caller",
    "unsafe",
    "used",
    "warn",
];

/// What `#[target_feature(enable = "avx2,bmi1")]` says that the processor has.
fn needed(t: &Tokens<'_>, a: &Attr) -> Vec<Needed> {
    if a.present == Presence::No || t.ident(a.from) != Some("target_feature") {
        return Vec::new();
    }
    let sure = a.present == Presence::Yes;
    let read = (a.from..a.to).filter(|&i| t.kind(i) == Some(Kind::Literal));
    let read = read.filter_map(|i| string_value(t.text(i)));
    let one = |all: String| -> Vec<Needed> {
        all.split(',').map(|name| Needed { name: name.trim().to_string(), sure }).collect()
    };
    read.flat_map(one).collect()
}

/// The path of an attribute, without what it is given.
fn attribute_path(t: &Tokens<'_>, a: &Attr) -> String {
    let mut to = a.from + 1;
    while to < a.to && (t.text(to) == "::" || t.text(to - 1) == "::") {
        to += 1;
    }
    t.source(a.from, to).replace(' ', "")
}

/// Whether what an attribute makes of an item is known.
fn is_builtin(t: &Tokens<'_>, a: &Attr) -> bool {
    if a.present == Presence::No {
        return true;
    }
    if t.ident(a.from) != Some("derive") || t.kind(a.from + 1) != Some(Kind::Open) {
        return t.ident(a.from).is_some_and(|w| ATTRIBUTES.contains(&w));
    }
    let known = |(from, to): (usize, usize)| {
        from >= to || t.ident(to - 1).is_some_and(|w| DERIVED.iter().any(|(n, _)| *n == w))
    };
    t.split(a.from + 2, t.close(a.from + 1), ",", false).into_iter().all(known)
}

const NOT_MACROS: [&str; 8] = ["if", "while", "match", "return", "in", "else", "break", "yield"];

impl<'s> Items<'_, '_, 's> {
    /// Read every item in a range of tokens that holds nothing else.
    fn items(&mut self, scope: ScopeId, from: usize, end: usize, owner: Owner) {
        let mut i = from;
        let mut front = Front::default();
        while i < end {
            i = match self.front(&mut front, i, end) {
                next if next != i => next,
                _ => self.item(scope, i, end, owner, std::mem::take(&mut front)),
            };
        }
        self.abandon(front, "at the end of its block, with no function after it", end);
    }

    /// Read the items in a body, and forget the macros defined there.
    fn within_body(&mut self, scope: ScopeId, from: usize, end: usize) {
        let known = self.r.in_scope.len();
        self.r.bodies += 1;
        self.body(scope, from, end);
        self.r.bodies -= 1;
        self.r.in_scope.truncate(known);
    }

    /// Read the items declared among the statements of a body.
    fn body(&mut self, scope: ScopeId, from: usize, end: usize) {
        let mut i = from;
        let mut front = Front::default();
        let mut statement = true;
        while i < end {
            if statement {
                let next = self.front(&mut front, i, end);
                if next != i {
                    i = next;
                    continue;
                }
                if self.starts_item(i, end) {
                    i = self.item(scope, i, end, Owner::Free, std::mem::take(&mut front));
                    continue;
                }
                match self.loop_end(i, end) {
                    Some(close) => self.loop_contract(scope, i, close, std::mem::take(&mut front)),
                    None => {
                        let front = std::mem::take(&mut front);
                        self.abandon(front, "over a statement, not a function or a loop", i);
                    }
                }
            }
            (i, statement) = match self.t.text(i) {
                "{" | "}" | ";" => (i + 1, true),
                "!" if self.macro_at(i) => {
                    match self.chosen(scope, i) {
                        Some(Chosen { taken, others }) => {
                            if let Some((from, to)) = taken {
                                self.body(scope, from, to);
                            }
                            let was = std::mem::replace(&mut self.presence, Presence::No);
                            others.into_iter().for_each(|(from, to)| self.body(scope, from, to));
                            self.presence = was;
                        }
                        None if self.expands(scope, i) => {}
                        None => self.not_expanded(i - 1, i + 1),
                    }
                    (self.t.after(i + 1), self.t.text(i + 1) == "{")
                }
                _ => (i + 1, false),
            };
        }
        self.abandon(front, "at the end of its block, with no function after it", end);
    }

    /// Read the items among the statements that the crate's own macro makes which the call to the
    /// `!` at `bang` names, if it is certain which one that is and what it makes.
    fn expands(&mut self, scope: ScopeId, bang: usize) -> bool {
        let t = self.t;
        let by_path = bang > 1 && t.text(bang - 2) == "::";
        let of = self.macro_named(bang - 1, bang).filter(|_| !by_path);
        let Some(n) = of.filter(|_| self.r.depth < MAX_EXPANSIONS) else { return false };
        let m = Rc::clone(&self.r.macros[n].0);
        let Ok(made) = m.expand(t, bang + 1, &mut self.r.parts) else { return false };
        self.r.expanded.insert(n);
        self.r.depth += 1;
        let (end, src) = (made.list.len(), self.src.clone());
        let (inline, presence) = (self.inline, self.presence);
        Items { r: self.r, t: &made, src, inline, presence }.within_body(scope, 0, end);
        self.r.depth -= 1;
        true
    }

    /// The brace that closes the loop at `i`, when there is one.
    fn loop_end(&self, i: usize, end: usize) -> Option<usize> {
        let t = self.t;
        let labelled = t.kind(i) == Some(Kind::Lifetime) && t.text(i + 1) == ":";
        let word = if labelled { i + 2 } else { i };
        // `for<'a> Fn(&'a u8)` is a type.
        if !matches!(t.text(word), "while" | "for" | "loop") || t.text(word + 1) == "<" {
            return None;
        }
        let mut open = word + 1;
        while open < end && t.text(open) != "{" {
            open = t.after(open);
        }
        (open < end).then(|| t.close(open))
    }

    /// Keep the contract over the loop from `i` to `close`.
    fn loop_contract(&mut self, scope: ScopeId, i: usize, close: usize, mut front: Front) {
        if self.presence_of(&front) == Presence::No {
            return;
        }
        let Some(mut contract) = self.contract(&mut front) else { return };
        for (clauses, keyword) in [
            (contract.requires.len(), "requires"),
            (contract.ensures.len(), "ensures"),
            (contract.decreases.len(), "decreases"),
            (contract.breaks.len(), "breaks"),
            (contract.panics_if.len(), "panics_if"),
        ] {
            if clauses > 0 {
                let mut why = format!("`{keyword}:` is about a function, and this is over a loop");
                if keyword == "ensures" && contract.ensures[0].starts_with("steps()") {
                    why = "a number of steps is about a function, and this is over a loop: \
                           say it there, or say `invariant: steps() <= …` here"
                        .into();
                }
                contract.refuse(contract.line, why);
            }
        }
        let at = self.place(i);
        // Past the loop's own label and first word.
        let mut inside = i + 1;
        while !matches!(self.t.text(inside - 1), "while" | "for" | "loop") {
            inside += 1;
        }
        let span = |j: usize| Some((self.t.at(j), self.t.at(self.loop_end(j, close)?)));
        let inner = (inside..close).filter_map(span).collect();
        // `for i in …`, `for (i, x) in …`
        let first = inside + usize::from(self.t.text(inside) == "(");
        let is_for = self.t.text(inside - 1) == "for";
        let counter = self.t.ident(first).filter(|_| {
            is_for && self.t.text(first + 1) == if first > inside { "," } else { "in" }
        });
        let counter = counter.map(str::to_string);
        self.r.loops.push(LoopDef { at, end: self.t.at(close), counter, inner, scope, contract });
    }

    /// Whether the `!` at `i` calls a macro on the group after it.
    fn macro_at(&self, i: usize) -> bool {
        self.t.kind(i + 1) == Some(Kind::Open)
            && i > 0
            && self.t.ident(i - 1).is_some_and(|n| !NOT_MACROS.contains(&n))
    }

    /// Note the macro call whose path starts at `from` and whose input is in the brackets at
    /// `open`, and report a contract in that: nothing here expands it.
    fn not_expanded(&mut self, from: usize, open: usize) {
        let t = self.t;
        if self.presence == Presence::No {
            return;
        }
        for i in from..t.close(open) {
            let Some(word) = t.ident(i) else { continue };
            self.r.krate.not_seen.words.insert(word.to_string());
            if self.r.bodies == 0 {
                self.r.krate.not_seen.of_items.insert(word.to_string());
            }
            if is_a_call(t, i) {
                self.r.krate.not_seen.calls.insert(word.to_string());
            }
        }
        if let Some(line) = self.contract_in(open, t.close(open)) {
            let what = "a contract inside a macro, whose functions this reader does not see";
            self.r.stray(t.file(open), Pos { line, col: 1 }, what);
        }
    }

    /// Take in the definition of the macro called `name` whose rules are in the brackets at
    /// `open`.
    fn define(&mut self, name: &str, open: usize, presence: Presence, attrs: &[Attr]) {
        let t = self.t;
        // One in a body is in scope in its block, and which block this is nobody keeps.
        let sure = presence == Presence::Yes && self.r.bodies == 0;
        let exported = attrs.iter().any(|a| t.ident(a.from) == Some("macro_export"));
        let m = Macro::read(name, t, open, sure, exported);
        let contract = self.contract_in(open, t.close(open));
        let at = contract.map(|line| Place { file: t.file(open), pos: Pos { line, col: 1 } });
        self.r.in_scope.push(self.r.macros.len());
        self.r.macros.push((Rc::new(m), at));
    }

    /// Whether something is in the build, by its attributes and by where it is.
    fn presence_of(&self, front: &Front) -> Presence {
        front.presence(self.r.cfg, self.t).and(self.presence)
    }

    /// The arms of the `cfg_if!` or `cfg_select!` that a call to the `!` at `bang` names. They have
    /// the same meaning in every crate, and one of them has all that is in the build.
    fn chosen(&mut self, scope: ScopeId, bang: usize) -> Option<Chosen> {
        let t = self.t;
        let name = t.ident(bang - 1)?;
        let before = |n: usize| bang.checked_sub(n).map_or("", |i| t.text(i));
        let by_path = before(2) == "::";
        let of_the_crate =
            (by_path && before(4) == "::" && t.ident(bang.checked_sub(5)?).is_some())
                || self.r.macros.iter().any(|(m, _)| m.name == name);
        let is = match (name, by_path) {
            ("cfg_if", true) => before(3) == "cfg_if",
            ("cfg_select", true) => matches!(before(3), "core" | "std"),
            ("cfg_if" | "cfg_select", false) => true,
            _ => false,
        };
        if !is || of_the_crate || !self.r.knows_arms {
            return None;
        }
        let chosen = Chosen::of(self.r.cfg, t, bang + 1, name)?;
        let module = self.r.krate.scopes[scope].module;
        self.r.by_arms.insert((name.to_string(), module, by_path));
        Some(chosen)
    }

    /// The crate's macro that a call from `from` to the `!` at `bang` names, if it is certain.
    fn macro_named(&self, from: usize, bang: usize) -> Option<usize> {
        let t = self.t;
        let name = t.ident(bang - 1)?;
        let is = |n: &usize| self.r.macros[*n].0.name == name;
        if from + 1 == bang {
            return self.r.in_scope.iter().copied().rfind(is);
        }
        // By its path only one that is exported is certain, which is at the crate's root.
        let root = matches!(t.text(from), "crate" | "$crate") && from + 3 == bang;
        let mut all = (0..self.r.macros.len()).filter(|n| is(n) && self.r.macros[*n].0.exported);
        let first = all.next().filter(|_| root)?;
        all.next().is_none().then_some(first)
    }

    /// Read the items that the macro call from `from` to the `!` at `bang` makes.
    fn call(&mut self, scope: ScopeId, from: usize, bang: usize, owner: Owner, sure: bool) {
        let t = self.t;
        let open = bang + 1;
        let found = self.macro_named(from, bang).filter(|_| sure && self.r.depth < MAX_EXPANSIONS);
        if let Some(n) = found {
            let m = Rc::clone(&self.r.macros[n].0);
            if let Ok(made) = m.expand(t, open, &mut self.r.parts) {
                self.r.expanded.insert(n);
                self.r.depth += 1;
                let (end, src) = (made.list.len(), self.src.clone());
                let (inline, presence) = (self.inline, self.presence);
                Items { r: self.r, t: &made, src, inline, presence }.items(scope, 0, end, owner);
                self.r.depth -= 1;
                return;
            }
        }
        if let Some(Chosen { taken, others }) = sure.then(|| self.chosen(scope, bang)).flatten() {
            if let Some((from, to)) = taken {
                self.items(scope, from, to, owner);
            }
            let was = std::mem::replace(&mut self.presence, Presence::No);
            others.into_iter().for_each(|(from, to)| self.items(scope, from, to, owner));
            self.presence = was;
            return;
        }
        self.not_expanded(from, open);
    }

    fn place(&self, i: usize) -> Place {
        Place { file: self.t.file(i), pos: self.t.at(i) }
    }

    /// The line of the first contract among some tokens, in either spelling.
    fn contract_in(&self, from: usize, to: usize) -> Option<usize> {
        let t = self.t;
        let mut docs = Vec::new();
        for i in from..to {
            if t.kind(i) == Some(Kind::Doc) {
                docs.extend(doc_lines(&t.list[i]));
            }
            // What a macro was given has its documentation as attributes.
            if t.ident(i) == Some("doc") && t.text(i + 1) == "=" {
                let text = string_value(t.text(i + 2)).unwrap_or_default();
                docs.extend(text.lines().map(|l| (t.at(i).line, l.to_string())));
            }
            if is_spec(t, i) || (t.text(i) == "!" && looks_like_block(t, i + 1)) {
                return Some(t.at(i).line);
            }
        }
        let mut c = FnContract::default();
        read_docs(&mut c, &docs);
        (!c.is_empty()).then_some(c.line)
    }

    /// Take in the documentation, attribute or `spec!` block at `i`, and return the
    /// index after it. `i` itself when there is none.
    fn front(&mut self, front: &mut Front, i: usize, end: usize) -> usize {
        let t = self.t;
        if t.kind(i) == Some(Kind::Doc) {
            front.docs.extend(doc_lines(&t.list[i]));
            return i + 1;
        }
        if t.text(i) == "#" {
            let open = if t.text(i + 1) == "!" { i + 2 } else { i + 1 };
            if t.text(open) == "[" {
                let whole = Attr { from: open + 1, to: t.close(open), present: Presence::Yes };
                // `#![…]` is about what it stands in, not what follows.
                if open == i + 2 {
                    let mut inner = Vec::new();
                    expand(self.r.cfg, t, whole, &mut inner);
                    let no_std = |a: &Attr| matches!(t.ident(a.from), Some("no_std" | "no_core"));
                    self.r.krate.library.no_std |=
                        inner.iter().any(|a| no_std(a) && a.present != Presence::No);
                } else {
                    let first = front.attrs.len();
                    expand(self.r.cfg, t, whole, &mut front.attrs);
                    for a in &front.attrs[first..] {
                        if !is_builtin(t, a) {
                            self.r.krate.not_seen.attributes = Some(t.source(a.from, a.to));
                        }
                        if t.ident(a.from) == Some("doc") {
                            let line = t.at(a.from).line;
                            let text = attr_value(t, a).unwrap_or_default();
                            front.docs.extend(text.lines().map(|l| (line, l.to_string())));
                        }
                    }
                }
                return t.after(open);
            }
        }
        // A block that holds a contract, by whatever name it is called.
        let Some(bang) = macro_bang(t, i, end) else { return i };
        let open = bang + 1;
        let name = t.source(i, bang);
        let known =
            matches!(name.as_str(), "spec" | "verif::spec" | "::verif::spec" | "crate::spec");
        let named = known || t.ident(bang - 1) == Some("spec");
        if t.kind(open) != Some(Kind::Open) || !(named || looks_like_block(t, open)) {
            return i;
        }
        let line = t.at(i).line;
        // The attributes so far are the block's, not the function's.
        let own = Front { attrs: std::mem::take(&mut front.attrs), ..Default::default() };
        match (own.presence(self.r.cfg, t), known) {
            (Presence::No, _) => {}
            (Presence::Yes, true) => {
                front.contract.note(line);
                read_block(&mut front.contract, t, open);
            }
            (Presence::Yes, false) => {
                let why =
                    format!("`{name}!` is not this crate's `spec!`, so what it says is not read");
                front.contract.refuse(line, why);
            }
            (Presence::Unknown, _) => {
                let why =
                    "whether this contract is in the build depends on a `cfg` nothing here decides";
                front.contract.refuse(line, why);
            }
        }
        let next = t.after(open);
        if t.text(next) == ";" { next + 1 } else { next }
    }

    /// Finish a contract: its blocks and its documentation are one.
    fn contract(&mut self, front: &mut Front) -> Option<FnContract> {
        let mut c = std::mem::take(&mut front.contract);
        read_docs(&mut c, &std::mem::take(&mut front.docs));
        (!c.is_empty()).then_some(c)
    }

    /// What is true of every value of the struct at `k`, by the contract over it. Whatever else
    /// a contract can say is about a function.
    fn invariant(
        &mut self,
        front: &mut Front,
        name: &str,
        k: usize,
    ) -> Option<(FnContract, Place)> {
        let contract = self.contract(front)?;
        let line = if contract.line == 0 { self.t.at(k).line } else { contract.line };
        let file = self.t.file(k);
        let place = Place { file, pos: Pos { line, col: 1 } };
        let own = FnContract {
            invariants: contract.invariants.clone(),
            line: contract.line,
            ..FnContract::default()
        };
        if let Some((line, text)) = contract.unknown.first() {
            let what = format!("a contract over `struct {name}`: {text}");
            self.r.stray(file, Pos { line: *line, col: 1 }, what);
        } else if contract != own {
            let what = format!(
                "a contract over `struct {name}`, of which only an `invariant:` can be said"
            );
            self.r.stray(file, place.pos, what);
        } else {
            return Some((own, place));
        }
        None
    }

    fn abandon(&mut self, mut front: Front, whose: &str, i: usize) {
        if self.presence_of(&front) == Presence::No {
            return;
        }
        if let Some(c) = self.contract(&mut front) {
            let line = if c.line == 0 { self.t.at(i).line } else { c.line };
            self.r.stray(self.t.file(i), Pos { line, col: 1 }, format!("a contract {whose}"));
        }
    }

    /// Whether an item starts at `i`, where a statement could.
    fn starts_item(&self, i: usize, end: usize) -> bool {
        let t = self.t;
        let i = self.visibility(i).1;
        let word = |j: usize| t.ident(j).is_some_and(|n| !n.is_empty());
        if i >= end {
            return false;
        }
        match t.text(i) {
            "struct" | "enum" | "trait" | "mod" | "use" | "type" | "impl" => true,
            "fn" => word(i + 1),
            "const" => {
                matches!(t.text(i + 1), "fn" | "unsafe" | "async" | "extern")
                    || (word(i + 1) && t.text(i + 2) == ":")
            }
            "static" => word(i + 1) && t.text(i + 1) != "move",
            "unsafe" | "async" | "safe" | "default" => {
                matches!(t.text(i + 1), "fn" | "impl" | "trait" | "extern" | "mod" | "unsafe")
            }
            "extern" => true,
            "union" => word(i + 1) && matches!(t.text(i + 2), "{" | "<" | "where"),
            "macro_rules" => t.text(i + 1) == "!",
            _ => false,
        }
    }

    /// Who can name something at `i`, and the index after a `pub(…)`.
    fn visibility(&self, i: usize) -> (Sight, usize) {
        let t = self.t;
        if t.text(i) != "pub" {
            return (Sight::Module, i);
        }
        let limited = t.text(i + 1) == "("
            && matches!(t.text(i + 2), "crate" | "self" | "super" | "in")
            && (t.text(i + 2) == "in" || t.close(i + 1) == i + 3);
        match limited {
            true => (Sight::Crate, t.after(i + 1)),
            false => (Sight::Everyone, i + 1),
        }
    }

    fn declare(
        &mut self,
        scope: ScopeId,
        name: &str,
        item: Item,
        presence: Presence,
        sight: Sight,
    ) {
        let named = Named { item, presence, sight };
        self.r.krate.scopes[scope].names.entry(plain(name).to_string()).or_default().push(named);
    }

    /// Read the item at `i` and return the index after it.
    fn item(&mut self, scope: ScopeId, i: usize, end: usize, owner: Owner, front: Front) -> usize {
        let t = self.t;
        let before = self.r.over.len();
        let others =
            front.attrs.iter().filter(|a| t.ident(a.from) != Some("derive") && !is_builtin(t, a));
        let others = others.map(|a| Over { scope, path: attribute_path(t, a) });
        self.r.over.extend(others);
        // What is in the item is given to the macro as well.
        if before == 0 && !self.r.over.is_empty() {
            let after = item_end(t, i, end);
            let all = front.attrs.iter().flat_map(|a| a.from..a.to).chain(i..after);
            let given = all.filter_map(|i| t.ident(i)).map(str::to_string);
            self.r.krate.not_seen.given.extend(given);
        }
        let after = self.item_under(scope, i, end, owner, front);
        self.r.over.truncate(before);
        after
    }

    fn item_under(
        &mut self,
        scope: ScopeId,
        i: usize,
        end: usize,
        owner: Owner,
        mut front: Front,
    ) -> usize {
        let t = self.t;
        let presence = self.presence_of(&front);
        let (sight, start) = self.visibility(i);
        // `unsafe`, `const`, `extern "C"` and the like come before the word that says
        // what the item is.
        let mut k = start;
        while k < end {
            let next = t.text(k + 1);
            let skip = match t.text(k) {
                "unsafe" | "async" | "safe" | "default" | "auto" | "gen" => true,
                "const" => matches!(next, "fn" | "unsafe" | "async" | "extern" | "impl" | "trait"),
                "extern" if t.kind(k + 1) == Some(Kind::Literal) && t.text(k + 2) != "{" => {
                    k += 1;
                    true
                }
                "extern" => next == "fn",
                _ => false,
            };
            if !skip {
                break;
            }
            k += 1;
        }
        let word = t.text(k);
        let name = t.ident(k + 1).unwrap_or("");
        let after = item_end(t, k, end);
        self.r.krate.lets_keep |= self.lets_keep(word, k, after);
        if word == "fn" {
            let contract = self.contract(&mut front);
            if presence == Presence::No {
                if let Some(c) = contract {
                    self.left_out(scope, name, k, c.line);
                }
                return after;
            }
            let linked = |a: &Attr| {
                let text = t.source(a.from, a.to);
                text.contains("no_mangle") || text.contains("export_name")
            };
            let exported = sight == Sight::Everyone
                || (start..k).any(|j| t.text(j) == "extern")
                || front.attrs.iter().any(linked);
            let needs = front.attrs.iter().flat_map(|a| needed(t, a)).collect();
            let id = self.r.krate.fns.len();
            let after = self.function(scope, start, k, end, owner, presence, contract);
            self.r.krate.fns[id].exported = exported;
            self.r.krate.fns[id].sight = sight;
            self.r.krate.fns[id].is_unsafe = (start..k).any(|j| t.text(j) == "unsafe");
            self.r.krate.fns[id].needs = needs;
            return after;
        }
        if presence == Presence::No {
            if self.contract_in(k, after).is_some() {
                self.left_out(scope, name, k, t.at(k).line);
            }
            return after;
        }
        // A macro over one can make it lead elsewhere.
        let leads = match word {
            "type" | "use" if !self.r.over.is_empty() => presence.and(Presence::Unknown),
            _ => presence,
        };
        let attrs = std::mem::take(&mut front.attrs);
        let invariant = (word == "struct").then(|| self.invariant(&mut front, name, k)).flatten();
        let what = match word {
            "macro_rules" | "macro" => "a macro's definition".to_string(),
            _ if macro_bang(t, k, end).is_some() => format!("`{}!`", t.source(k, k + 1)),
            _ => format!("`{word} {name}`"),
        };
        self.abandon(front, &format!("over {what}, which is not a function"), k);
        let (body, brace) = (after.saturating_sub(1), "{");
        match word {
            "mod" => self.module(scope, k, name, presence, sight, &attrs),
            "struct" => {
                let id = self.r.krate.structs.len();
                self.structure(scope, k, after, name, presence, sight, &attrs);
                self.r.krate.structs[id].invariant = invariant;
            }
            "union" => {
                let path = join(&self.r.krate.scopes[scope].path, plain(name));
                let id = self.r.krate.unions.len();
                self.declare(scope, name, Item::Union(id), presence, sight);
                self.r.krate.unions.push(path);
                let (params, _) = self.generics(k + 2, body);
                self.derives(scope, name, &params, &attrs);
            }
            "enum" => self.enumeration(scope, k, body, name, presence, sight, &attrs),
            "trait" if t.text(body) == "}" => {
                let id = self.r.krate.traits.len();
                let path = join(&self.r.krate.scopes[scope].path, plain(name));
                let open = self.open_of(body);
                let (mut params, next) = self.generics(k + 2, open);
                let own = t.find(next, open, "where").unwrap_or(open);
                let mut supers = match t.text(next) {
                    ":" => self.bounds(next + 1, own),
                    _ => Vec::new(),
                };
                let (of_self, wheres) = self.conditions(own + 1, open, &mut params);
                supers.extend(of_self);
                self.declare(scope, name, Item::Trait(id), presence, sight);
                let inner = self.r.scope(scope, path.clone(), params.clone(), Owner::Trait(id));
                let def =
                    TraitDef { path, params, scope: inner, supers, wheres, types: Vec::new() };
                self.r.krate.traits.push(def);
                self.items(inner, open + 1, body, Owner::Trait(id));
            }
            "impl" => self.implementation(scope, start, k, body, presence),
            "type" => self.alias(scope, k, after, owner, name, leads, sight),
            "const" | "static" => self.constant(scope, k, after, owner, presence, sight),
            "use" => {
                let mut path = Vec::new();
                if t.text(k + 1) == "::" {
                    path.push(String::new());
                }
                self.imports(scope, k + 1, body, path, leads, sight);
            }
            "extern" if t.text(k + 1) == "crate" => {
                let krate = t.ident(k + 2).unwrap_or("").to_string();
                if attrs.iter().any(|a| t.ident(a.from) == Some("macro_use")) {
                    self.r.macro_uses.push(krate.clone());
                }
                let library = &mut self.r.krate.library;
                library.has_std |= krate == "std" && presence == Presence::Yes;
                library.has_alloc |= krate == "alloc" && presence == Presence::Yes;
                let alias = if t.text(k + 3) == "as" { t.text(k + 4) } else { &krate };
                let path = vec![String::new(), krate.clone()];
                self.import(scope, path, Some(plain(alias).to_string()), presence, sight);
                let own = &mut self.r.krate.scopes[scope].uses;
                own.iter_mut().last().into_iter().for_each(|u| u.is_crate = true);
            }
            "extern" if t.text(body) == "}" && t.text(self.open_of(body)) == brace => {
                self.items(scope, self.open_of(body) + 1, body, owner);
            }
            _ => {
                if word == "macro_rules" && t.kind(k + 3) == Some(Kind::Open) {
                    let name = t.ident(k + 2).unwrap_or("");
                    self.define(name, k + 3, presence, &attrs);
                } else if let Some(bang) = macro_bang(t, k, end) {
                    if t.kind(bang + 1) == Some(Kind::Open) {
                        self.call(scope, k, bang, owner, presence == Presence::Yes);
                    }
                } else if let Some(open) = (k..after).find(|&i| t.text(i) == "{") {
                    // `macro name { … }`, and whatever else there is.
                    self.not_expanded(k, open);
                }
            }
        }
        after
    }

    /// The bracket that the one at `close` closes.
    fn open_of(&self, close: usize) -> usize {
        (0..close).rev().find(|&i| self.t.close(i) == close).unwrap_or(close)
    }

    /// Note a function that is not in this build, when it has a contract.
    fn left_out(&mut self, scope: ScopeId, name: &str, k: usize, line: usize) {
        let path = join(&self.r.krate.scopes[scope].path, plain(name));
        let at = Place { file: self.t.file(k), pos: Pos { line, col: 1 } };
        self.r.krate.left_out.push(Stray { at, what: path });
    }

    /// The type and const parameters in the `<…>` at `i`, and the index after it.
    fn generics(&self, i: usize, end: usize) -> (Vec<Generic>, usize) {
        let t = self.t;
        if t.text(i) != "<" {
            return (Vec::new(), i);
        }
        let after = t.after_angles(i, end);
        let mut out = Vec::new();
        for (from, to) in t.split(i + 1, after - 1, ",", true) {
            let from = self.past_attributes(from);
            let constant = t.text(from) == "const";
            let name = if constant { from + 1 } else { from };
            if let Some(n) = t.ident(name).filter(|_| name < to) {
                let stop = t.find(name, to, "=").unwrap_or(to);
                let bounds = match t.text(name + 1) {
                    ":" if !constant => self.bounds(name + 2, stop),
                    _ => Vec::new(),
                };
                let default = (stop < to).then(|| match constant {
                    true => Ty::Other(t.source(stop + 1, to)),
                    false => self.ty(stop + 1, to),
                });
                let constant = constant.then(|| self.ty(name + 2, stop));
                out.push(Generic { name: n.to_string(), constant, bounds, default });
            }
        }
        (out, after)
    }

    /// The traits in `A + B<C> + 'a + ?Sized`. What else is asked of the type is
    /// [`TraitRef::OTHER`].
    fn bounds(&self, from: usize, to: usize) -> Vec<TraitRef> {
        let t = self.t;
        let mut out = Vec::new();
        for (mut from, to) in t.split(from, to, "+", true) {
            // `for<'a> Tr<'a>`
            if t.text(from) == "for" {
                from = t.after_angles(from + 1, to);
                out.push(TraitRef::named(TraitRef::OF_IT));
            }
            match t.text(from) {
                _ if t.kind(from) == Some(Kind::Lifetime) || from >= to => {}
                "?" if t.text(from + 1) == "Sized" => out.push(TraitRef::named(TraitRef::UNSIZED)),
                _ if t.ident(from).is_none_or(|w| matches!(w, "const" | "async")) => {
                    out.push(TraitRef::named(TraitRef::OTHER));
                }
                _ => {
                    let mut of = self.trait_ref(from, to);
                    let all = of.args.len();
                    // `Tr<A, Out = u8>`
                    of.args.retain(|a| !a.label().contains([':', '=']) || a.label().contains("::"));
                    if of.args.len() < all || (from..to).any(|i| t.text(i) == "(") {
                        out.push(TraitRef::named(TraitRef::OF_IT));
                    }
                    out.push(of);
                }
            }
        }
        out
    }

    fn trait_ref(&self, from: usize, to: usize) -> TraitRef {
        let text = type_text(self.t, from, to);
        let path = text.split(['<', '(']).next().unwrap_or("").to_string();
        TraitRef { path, args: type_args(&text), id: TraitId::Unknown }
    }

    /// Give parameters the bounds that the `where` before `from` has for them, and return
    /// those of `Self` and of whatever else there is.
    fn conditions(
        &self,
        from: usize,
        to: usize,
        params: &mut [Generic],
    ) -> (Vec<TraitRef>, Vec<Where>) {
        let t = self.t;
        let (mut own, mut others) = (Vec::new(), Vec::new());
        for (mut from, to) in t.split(from, to, ",", true) {
            if t.kind(from) == Some(Kind::Lifetime) || from >= to {
                continue;
            }
            // `for<'a> &'a T: Tr`
            let mut bounds = Vec::new();
            if t.text(from) == "for" {
                from = t.after_angles(from + 1, to);
                bounds.push(TraitRef::named(TraitRef::OF_IT));
            }
            let colon = t.find(from, to, ":").unwrap_or(to);
            match colon < to {
                true => bounds.extend(self.bounds(colon + 1, to)),
                false => bounds.push(TraitRef::named(TraitRef::OTHER)),
            }
            let name = t.ident(from).filter(|_| colon == from + 1);
            if name == Some("Self") {
                own.extend(bounds);
                continue;
            }
            if let Some(p) = params.iter_mut().find(|p| name == Some(&p.name)) {
                p.bounds.extend(bounds);
                continue;
            }
            // `[T; N]: Tr` is something of `T` too.
            let named = |name: &str| (from..to).any(|i| t.ident(i) == Some(name));
            let of_it = || TraitRef::named(TraitRef::OF_IT);
            own.extend(named("Self").then(of_it));
            for p in params.iter_mut().filter(|p| named(&p.name)) {
                p.bounds.push(of_it());
            }
            others.push(Where { ty: self.ty(from, colon), bounds });
        }
        (own, others)
    }

    fn past_attributes(&self, mut i: usize) -> usize {
        loop {
            match (self.t.kind(i), self.t.text(i)) {
                (Some(Kind::Doc), _) => i += 1,
                (_, "#") => i = self.t.after(i + 1),
                _ => return i,
            }
        }
    }

    /// The type in a range of tokens, by the names the source uses.
    fn ty(&self, from: usize, to: usize) -> Ty {
        Ty::parse(&type_text(self.t, from, to))
    }

    #[allow(clippy::too_many_arguments)]
    fn function(
        &mut self,
        scope: ScopeId,
        start: usize,
        k: usize,
        end: usize,
        owner: Owner,
        presence: Presence,
        contract: Option<FnContract>,
    ) -> usize {
        let t = self.t;
        let name = t.text(k + 1);
        let (mut generics, open) = self.generics(k + 2, end);
        let path = join(&self.r.krate.scopes[scope].path, plain(name));
        let (params, close) = match t.text(open) {
            "(" => (self.params(open), t.close(open)),
            _ => (None, open),
        };
        // The return type ends where the bounds or the body start.
        let mut stop = close + 1;
        let mut angles = 0usize;
        while stop < end {
            match t.text(stop) {
                "<" => angles += 1,
                ">" => angles = angles.saturating_sub(1),
                "where" | "{" | ";" if angles == 0 => break,
                _ => {}
            }
            stop = t.after(stop);
        }
        let ret = match t.text(close + 1) {
            "->" => self.ty(close + 2, stop),
            _ => Ty::Unit,
        };
        let bounds = stop + 1;
        while stop < end && !matches!(t.text(stop), "{" | ";") {
            stop = t.after(stop);
        }
        let (of_self, wheres) = self.conditions(bounds, stop, &mut generics);
        let has_body = t.text(stop) == "{";
        let id = self.r.krate.fns.len();
        self.declare(scope, name, Item::Fn(id), presence, Sight::Crate);
        self.r.krate.fns.push(SourceFn {
            name: plain(name).to_string(),
            path: path.clone(),
            owner,
            scope,
            at: self.place(start),
            presence,
            exported: false,
            sight: Sight::Module,
            is_unsafe: false,
            loosens: Vec::new(),
            says_unsafe: (start..t.close(stop)).any(|j| t.text(j) == "unsafe"),
            calls: self.macros_called(stop, t.close(stop)),
            contract,
            has_body,
            end: t.at(t.close(stop)),
            loops: Vec::new(),
            generics: generics.clone(),
            of_self,
            wheres,
            params,
            ret,
            needs: Vec::new(),
        });
        if has_body {
            let inner = self.r.scope(scope, path, generics, self.r.krate.scopes[scope].owner);
            let outer = std::mem::take(&mut self.r.loops);
            self.within_body(inner, stop + 1, t.close(stop));
            self.r.krate.fns[id].loops = std::mem::replace(&mut self.r.loops, outer);
        }
        (t.after(stop)).min(end)
    }

    /// Whether an item says of code that came with a type, or behind a `dyn`, that it is given a
    /// reference which lives for some time that has a name. It can keep that one, and has to do
    /// without one that may live for any time.
    fn lets_keep(&self, word: &str, k: usize, after: usize) -> bool {
        let t = self.t;
        let is_life = |i: usize| t.kind(i) == Some(Kind::Lifetime);
        // `&'a T`, `Tr<'a>` and not `T: 'a`
        let names = |from: usize, to: usize| {
            let is_named = |i: &usize| {
                is_life(*i) && t.text(*i) != "'_" && matches!(t.text(i - 1), "&" | "<" | ",")
            };
            let any = |i: usize| t.text(i) == "for" && t.text(i + 1) == "<";
            let of_any: Vec<&str> = (from..to)
                .filter(|i| any(*i))
                .flat_map(|i| i + 2..t.after_angles(i + 1, to))
                .map(|i| t.text(i))
                .collect();
            let named = (from..to).filter(is_named).map(|i| t.text(i));
            named.filter(|name| !of_any.contains(name)).collect::<Vec<_>>()
        };
        let has_code =
            |from: usize, to: usize| (from..to).any(|i| matches!(t.text(i), "dyn" | "impl" | "fn"));
        let parts = |from: usize, to: usize| t.split(from, to, ",", true).into_iter();
        match word {
            "fn" | "impl" => {
                let open = if word == "fn" { k + 2 } else { k + 1 };
                let mut stop = open;
                while stop < after && !matches!(t.text(stop), "{" | ";") {
                    stop = t.after(stop);
                }
                let close = if t.text(open) == "<" { t.after_angles(open, stop) } else { open };
                let asked = t.find(close, stop, "where").unwrap_or(stop);
                let bounds = parts(open + 1, close.saturating_sub(1)).chain(parts(asked + 1, stop));
                let params = match t.text(close) {
                    "(" if word == "fn" => parts(close + 1, t.close(close)).collect(),
                    _ => Vec::new(),
                };
                bounds.filter(|(from, _)| !is_life(*from)).any(|(a, b)| !names(a, b).is_empty())
                    || params.into_iter().any(|(a, b)| has_code(a, b) && !names(a, b).is_empty())
            }
            "trait" => names(k, after).contains(&"'static"),
            "struct" | "enum" | "union" | "type" => {
                let all = names(k, after);
                all.contains(&"'static") || has_code(k, after) && !all.is_empty()
            }
            _ => false,
        }
    }

    /// The macros that are called between two places.
    fn macros_called(&self, from: usize, to: usize) -> BTreeSet<String> {
        let t = self.t;
        let mut out = BTreeSet::new();
        for i in from..to {
            let is_call = t.text(i + 1) == "!" && t.kind(i + 2) == Some(Kind::Open);
            if let (true, Some(name)) = (is_call, t.ident(i)) {
                let mut path = name.to_string();
                let mut j = i;
                while j > from + 1 && t.text(j - 1) == "::" {
                    path = format!("{}::{path}", t.text(j - 2));
                    j -= 2;
                }
                out.insert(path);
            }
        }
        out
    }

    /// The parameters between the parentheses at `open`.
    fn params(&self, open: usize) -> Option<Vec<Param>> {
        let t = self.t;
        let mut out = Vec::new();
        for (from, to) in t.split(open + 1, t.close(open), ",", true) {
            let start = self.past_attributes(from);
            if (from..start).any(|i| matches!(t.ident(i), Some("cfg" | "cfg_attr"))) {
                return None;
            }
            // `self`, `&'a mut self`, `mut self`, `self: Box<Self>`
            let mut i = start;
            while t.kind(i) == Some(Kind::Lifetime) || matches!(t.text(i), "&" | "mut") {
                i += 1;
            }
            let colon = t.find(start, to, ":");
            if t.text(i) == "self" {
                let ty = match colon {
                    Some(c) => self.ty(c + 1, to),
                    None => match t.text(start) {
                        "&" => {
                            let mutable = t.text(i - 1) == "mut";
                            Ty::Ref { to: Box::new(Ty::Other("Self".into())), mutable }
                        }
                        _ => Ty::Other("Self".into()),
                    },
                };
                out.push(Param { name: Some("self".into()), ty });
                continue;
            }
            // `...` of a C function has no type.
            let colon = colon?;
            let first = if t.text(start) == "mut" { start + 1 } else { start };
            let plain_name = t.ident(first).filter(|n| first + 1 == colon && *n != "_");
            out.push(Param { name: plain_name.map(str::to_string), ty: self.ty(colon + 1, to) });
        }
        Some(out)
    }

    #[allow(clippy::too_many_arguments)]
    fn structure(
        &mut self,
        scope: ScopeId,
        k: usize,
        after: usize,
        name: &str,
        presence: Presence,
        sight: Sight,
        attrs: &[Attr],
    ) {
        let t = self.t;
        let (params, open) = self.generics(k + 2, after);
        // Past the bounds of a braced struct; a tuple struct has them after its fields.
        let open = match t.text(open) {
            "where" => (open..after).find(|&i| t.text(i) == "{").unwrap_or(after),
            _ => open,
        };
        let path = join(&self.r.krate.scopes[scope].path, plain(name));
        let fields = self.fields(open);
        self.declare(scope, name, Item::Struct(self.r.krate.structs.len()), presence, sight);
        let repr = self.repr(attrs);
        let public = self.public_fields(open);
        let invariant = None;
        let own = params.clone();
        let (open, by) = (public, By::Contract);
        let over = self.r.over.clone();
        let def = StructDef { path, scope, params: own, fields, open, repr, invariant, by, over };
        self.r.krate.structs.push(def);
        self.derives(scope, name, &params, attrs);
    }

    /// What the `#[repr(…)]`s among some attributes say.
    fn repr(&self, attrs: &[Attr]) -> Repr {
        let t = self.t;
        let mut repr = Repr::default();
        let mut sure = true;
        for a in attrs.iter().filter(|a| t.ident(a.from) == Some("repr")) {
            sure &= a.present == Presence::Yes;
            let open = a.from + 1;
            for (from, to) in t.split(open + 1, t.close(open), ",", false) {
                let n = (from + 1 < to).then(|| t.source(from + 2, t.close(from + 1)));
                let n = n.map_or(Some(1), |n| n.replace('_', "").parse::<u64>().ok());
                match t.ident(from) {
                    Some("C") if repr.rules == Rules::Rust => repr.rules = Rules::C,
                    Some("transparent") => repr.rules = Rules::Transparent,
                    // The one that asks for the least is what there may be.
                    Some("packed") => {
                        sure &= n.is_some();
                        let n = n.unwrap_or(1);
                        repr.packed = Some(repr.packed.map_or(n, |p| p.min(n)));
                    }
                    Some("align") => {
                        sure &= n.is_some();
                        repr.align = repr.align.max(n);
                    }
                    Some("Rust") => {}
                    Some(int) if repr.rules == Rules::Rust => match Int::of(&Ty::parse(int)) {
                        Some(int) => repr.rules = Rules::Tag(int),
                        None => sure = false,
                    },
                    _ => sure = false,
                }
            }
        }
        match (sure, repr.packed) {
            (true, _) => repr,
            // It may not be there, and then what is in it is where its type asks for.
            (false, packed) => Repr { packed: packed.map(|_| 1), ..Repr::default() },
        }
    }

    /// The fields in the brackets at `open`. `None` when a `cfg` nothing here decides
    /// makes it unknown which there are.
    fn fields(&self, open: usize) -> Option<Fields> {
        let t = self.t;
        let tuple = t.text(open) == "(";
        let mut out = Fields { tuple, list: Vec::new() };
        if !tuple && t.text(open) != "{" {
            return Some(Fields { tuple: true, ..out });
        }
        for (from, to) in t.split(open + 1, t.close(open), ",", true) {
            match self.member_presence(from) {
                Presence::Yes => {}
                Presence::No => continue,
                Presence::Unknown => return None,
            }
            let (_, i) = self.visibility(self.past_attributes(from));
            if i >= to {
                continue;
            }
            let (name, ty) = match tuple {
                true => (out.list.len().to_string(), i),
                false => (t.ident(i)?.to_string(), i + 2),
            };
            if !tuple && t.text(i + 1) != ":" {
                return None;
            }
            out.list.push((name, self.ty(ty, to)));
        }
        Some(out)
    }

    /// The names of the fields in the brackets at `open` that are `pub` for everybody.
    fn public_fields(&self, open: usize) -> Vec<String> {
        let t = self.t;
        let tuple = t.text(open) == "(";
        if !tuple && t.text(open) != "{" {
            return Vec::new();
        }
        let fields = t.split(open + 1, t.close(open), ",", true).into_iter();
        let there = fields.filter(|(from, _)| self.member_presence(*from) != Presence::No);
        let public = there.enumerate().filter_map(|(n, (from, _))| {
            let at = self.past_attributes(from);
            let name = self.visibility(at).1;
            let own = if tuple { Some(n.to_string()) } else { t.ident(name).map(str::to_string) };
            own.filter(|_| t.text(at) == "pub" && name == at + 1)
        });
        public.collect()
    }

    /// Whether a field or variant is in the build, from the attributes at its front.
    fn member_presence(&self, from: usize) -> Presence {
        let t = self.t;
        let mut front = Front::default();
        let mut i = from;
        while i < self.past_attributes(from) {
            if t.text(i) == "#" {
                let whole = Attr { from: i + 2, to: t.close(i + 1), present: Presence::Yes };
                expand(self.r.cfg, t, whole, &mut front.attrs);
                i += 1;
            }
            i = t.after(i);
        }
        front.presence(self.r.cfg, t)
    }

    #[allow(clippy::too_many_arguments)]
    fn enumeration(
        &mut self,
        scope: ScopeId,
        k: usize,
        close: usize,
        name: &str,
        presence: Presence,
        sight: Sight,
        attrs: &[Attr],
    ) {
        let (params, _) = self.generics(k + 2, close);
        let path = join(&self.r.krate.scopes[scope].path, plain(name));
        let variants = self.variants(self.open_of(close));
        self.declare(scope, name, Item::Enum(self.r.krate.enums.len()), presence, sight);
        let repr = self.repr(attrs);
        let (own, over) = (params.clone(), self.r.over.clone());
        let def = EnumDef { path: path.clone(), scope, params: own, variants, repr, over };
        self.r.krate.enums.push(def);
        self.derives(scope, name, &params, attrs);
    }

    fn variants(&self, open: usize) -> Option<Vec<VariantDef>> {
        let t = self.t;
        let mut out = Vec::new();
        for (from, to) in t.split(open + 1, t.close(open), ",", false) {
            match self.member_presence(from) {
                Presence::Yes => {}
                Presence::No => continue,
                Presence::Unknown => return None,
            }
            let (_, i) = self.visibility(self.past_attributes(from));
            if i >= to {
                continue;
            }
            let name = t.ident(i)?.to_string();
            let grouped = t.kind(i + 1) == Some(Kind::Open) && i + 1 < to;
            let fields = match grouped {
                true => self.fields(i + 1)?,
                false => Fields { tuple: true, list: Vec::new() },
            };
            let rest = if grouped { t.after(i + 1) } else { i + 1 };
            let explicit = match rest < to {
                true if t.text(rest) == "=" => Some(t.source(rest + 1, to)),
                true => return None,
                false => None,
            };
            out.push(VariantDef { name, fields, explicit, discriminant: None });
        }
        Some(out)
    }

    /// The `impl`s the traits in `#[derive(…)]` stand for. rustc says such an `impl` is
    /// where the trait is named.
    fn derives(&mut self, scope: ScopeId, name: &str, params: &[Generic], attrs: &[Attr]) {
        let t = self.t;
        let ty = match params {
            [] => name.to_string(),
            params => format!("{name}<{}>", names(params).join(", ")),
        };
        for a in attrs.iter().filter(|a| t.ident(a.from) == Some("derive")) {
            if t.text(a.from + 1) != "(" || a.present == Presence::No {
                continue;
            }
            for (from, to) in t.split(a.from + 2, t.close(a.from + 1), ",", false) {
                let of =
                    TraitRef { path: type_text(t, from, to), args: vec![], id: TraitId::Unknown };
                let within = self.r.krate.scopes[scope].path.clone();
                self.r.krate.impls.push(ImplDef {
                    at: self.place(from),
                    scope,
                    presence: Presence::Yes,
                    within,
                    params: params.to_vec(),
                    wheres: Vec::new(),
                    ty: Ty::parse(&ty),
                    label: plain(name).to_string(),
                    of: Some(of),
                    derived: true,
                    is_unsafe: false,
                    types: Default::default(),
                });
            }
        }
    }

    fn implementation(
        &mut self,
        scope: ScopeId,
        start: usize,
        k: usize,
        close: usize,
        presence: Presence,
    ) {
        let t = self.t;
        let open = self.open_of(close);
        let (mut params, mut i) = self.generics(k + 1, open);
        if t.text(i) == "const" {
            i += 1;
        }
        let negative = t.text(i) == "!";
        let stop = t.find(i, open, "where").unwrap_or(open);
        let divide = (i..stop).find(|&j| {
            t.text(j) == "for" && t.text(j + 1) != "<" && t.find(i, j + 1, "for") == Some(j)
        });
        let ty_at = divide.map_or(i, |d| d + 1);
        let of = divide.filter(|_| !negative).map(|d| self.trait_ref(i, d));
        let (of_self, mut wheres) = self.conditions(stop + 1, open, &mut params);
        let ty = type_text(t, ty_at, stop);
        if !of_self.is_empty() {
            wheres.push(Where { ty: Ty::parse(&ty), bounds: of_self });
        }
        let id = self.r.krate.impls.len();
        let within = self.r.krate.scopes[scope].path.clone();
        let inner = join(&within, &format!("impl#{id}"));
        let inner = self.r.scope(scope, inner, params.clone(), Owner::Impl(id));
        self.r.krate.impls.push(ImplDef {
            at: self.place(start),
            scope: inner,
            presence,
            within,
            params,
            wheres,
            ty: Ty::parse(&ty),
            label: ty
                .split('<')
                .next()
                .unwrap_or(&ty)
                .rsplit("::")
                .next()
                .unwrap_or("")
                .to_string(),
            of,
            derived: false,
            is_unsafe: (start..k).any(|i| t.text(i) == "unsafe"),
            types: Default::default(),
        });
        self.items(inner, open + 1, close, Owner::Impl(id));
    }

    #[allow(clippy::too_many_arguments)]
    fn alias(
        &mut self,
        scope: ScopeId,
        k: usize,
        after: usize,
        owner: Owner,
        name: &str,
        presence: Presence,
        sight: Sight,
    ) {
        let t = self.t;
        let (params, i) = self.generics(k + 2, after);
        match owner {
            Owner::Trait(id) if presence == Presence::Yes => {
                self.r.krate.traits[id].types.push(name.to_string());
            }
            _ => {}
        }
        let Some(eq) = t.find(i, after, "=") else { return };
        let ty = self.ty(eq + 1, t.find(eq, after, "where").unwrap_or(after - 1));
        match owner {
            Owner::Free => {
                self.declare(scope, name, Item::Alias(self.r.krate.aliases.len()), presence, sight);
                self.r.krate.aliases.push(AliasDef { scope, params, ty });
            }
            // One that depends on a `cfg` stays unknown.
            Owner::Impl(id) if presence == Presence::Yes => {
                self.r.krate.impls[id].types.insert(name.to_string(), TypeDef { params, ty });
            }
            _ => {}
        }
    }

    fn constant(
        &mut self,
        scope: ScopeId,
        k: usize,
        after: usize,
        owner: Owner,
        presence: Presence,
        sight: Sight,
    ) {
        let t = self.t;
        let at = if t.text(k + 1) == "mut" { k + 2 } else { k + 1 };
        let name = t.text(at);
        let path = join(&self.r.krate.scopes[scope].path, plain(name));
        let eq = t.find(at, after, "=");
        if t.text(k) == "static" {
            self.declare(scope, name, Item::Static, presence, sight);
            self.r.krate.statics.push(path.clone());
        } else {
            self.declare(scope, name, Item::Const(self.r.krate.consts.len()), presence, sight);
            let init = eq.map(|e| t.source(e + 1, after - 1));
            let ty = self.ty(at + 2, eq.unwrap_or(after - 1));
            self.r.krate.consts.push(ConstDef {
                path: path.clone(),
                owner,
                scope,
                ty,
                sight,
                init,
            });
        }
        if let Some(e) = eq {
            let inner = self.r.scope(scope, path, Vec::new(), self.r.krate.scopes[scope].owner);
            self.within_body(inner, e + 1, after - 1);
        }
    }

    fn import(
        &mut self,
        scope: ScopeId,
        path: Vec<String>,
        name: Option<String>,
        presence: Presence,
        sight: Sight,
    ) {
        let u = Use { path, name, presence, sight, glob: Glob::Pending, is_crate: false };
        self.r.krate.scopes[scope].uses.push(u);
    }

    /// Read what a `use` names: a path, a list or a glob.
    fn imports(
        &mut self,
        scope: ScopeId,
        from: usize,
        to: usize,
        mut path: Vec<String>,
        presence: Presence,
        sight: Sight,
    ) {
        let t = self.t;
        let mut i = from;
        while i < to {
            match t.text(i) {
                "::" => i += 1,
                "{" => {
                    for (a, b) in t.split(i + 1, t.close(i), ",", false) {
                        self.imports(scope, a, b, path.clone(), presence, sight);
                    }
                    return;
                }
                "*" => {
                    self.import(scope, path, None, presence, sight);
                    return;
                }
                "as" => break,
                // `a::{self}` is `a`.
                "self" if !path.is_empty() => i += 1,
                word => {
                    path.push(plain(word).to_string());
                    i += 1;
                }
            }
        }
        let name = match t.text(i) == "as" && i < to {
            true => t.text(i + 1).to_string(),
            false => path.last().cloned().unwrap_or_default(),
        };
        let name = Some(plain(&name).to_string());
        self.import(scope, path, name, presence, sight);
    }

    fn module(
        &mut self,
        scope: ScopeId,
        k: usize,
        name: &str,
        presence: Presence,
        sight: Sight,
        attrs: &[Attr],
    ) {
        let t = self.t;
        let path = join(&self.r.krate.scopes[scope].path, plain(name));
        let inner = self.r.scope(scope, path.clone(), Vec::new(), Owner::Free);
        self.r.krate.scopes[inner].module = inner;
        self.declare(scope, name, Item::Module(inner), presence, sight);
        let known = self.r.in_scope.len();
        self.module_items(inner, k, name, path, attrs);
        // The macros of a module are in scope after it only where it says so.
        if !attrs.iter().any(|a| t.ident(a.from) == Some("macro_use")) {
            self.r.in_scope.truncate(known);
        }
    }

    /// Read the items of the module at `k`, here or in a file of its own.
    fn module_items(&mut self, inner: ScopeId, k: usize, name: &str, path: String, attrs: &[Attr]) {
        let t = self.t;
        let given = attrs.iter().find(|a| t.ident(a.from) == Some("path"));
        let directory = plain(name);
        if t.text(k + 2) == "{" {
            let below = given.and_then(|a| attr_value(t, a)).unwrap_or(directory.to_string());
            let children = self.src.children.as_ref().map(|d| d.join(below));
            let src = Source { children, ..self.src.clone() };
            let (from, to) = (k + 3, t.close(k + 2));
            let presence = self.presence;
            Items { r: self.r, t, src, inline: true, presence }.items(inner, from, to, Owner::Free);
            return;
        }
        let at = t.at(k);
        let file = t.file(k);
        let unread = |r: &mut Reader<'_>, why: &str| {
            r.krate.not_seen.files = true;
            r.stray(file, at, format!("the module `{path}`, whose contracts were not read: {why}"));
        };
        let (Some(dir), Some(children)) = (&self.src.dir, &self.src.children) else {
            return unread(self.r, "it is in a file of its own");
        };
        let (file_path, children) = match given {
            Some(a) if a.present != Presence::Yes => {
                return unread(self.r, "its `path` depends on a `cfg` nothing here decides");
            }
            Some(a) => {
                let Some(p) = attr_value(t, a) else {
                    return unread(self.r, "its `path` is not a string");
                };
                // A module that names its file has its own modules beside that file.
                let p = if self.inline { children.join(p) } else { dir.join(p) };
                let beside = p.parent().map(Path::to_path_buf).unwrap_or_default();
                (p, beside)
            }
            None => {
                let below = children.join(directory);
                let own = children.join(format!("{directory}.rs"));
                match own.exists() {
                    true => (own, below),
                    false => (below.join("mod.rs"), below),
                }
            }
        };
        let text = match std::fs::read_to_string(&file_path) {
            Ok(text) => text,
            Err(e) => return unread(self.r, &format!("{}: {e}", file_path.display())),
        };
        let real = file_path.canonicalize().unwrap_or(file_path.clone());
        if self.r.open.contains(&real) {
            return unread(self.r, "its file includes itself");
        }
        let src = Source {
            file: self.r.krate.files.len(),
            dir: file_path.parent().map(Path::to_path_buf),
            children: Some(children),
        };
        self.r.open.push(real);
        self.r.file(Some(file_path), &text, src, inner);
        self.r.open.pop();
    }
}

/// The lines of a documentation comment, with their numbers.
fn doc_lines(t: &Token<'_>) -> Vec<(usize, String)> {
    if let Some(line) = t.text.strip_prefix("///") {
        return vec![(t.at.line, line.to_string())];
    }
    let inner = t.text.trim_start_matches("/**").trim_end_matches("*/");
    let lines = inner.lines().enumerate().map(|(i, l)| {
        let l = l.trim_start().strip_prefix('*').unwrap_or(l);
        (t.at.line + i, l.to_string())
    });
    lines.collect()
}

/// The `!` of the macro call that starts at `i`: `name!`, `a::name!`.
fn macro_bang(t: &Tokens<'_>, i: usize, end: usize) -> Option<usize> {
    let mut j = i;
    if t.text(j) == "::" {
        j += 1;
    }
    while j < end && t.ident(j).is_some() {
        match t.text(j + 1) {
            "::" => j += 2,
            "!" if t.text(j + 2) != "=" => return Some(j + 1),
            _ => return None,
        }
    }
    None
}

/// Whether a `spec!` block starts at `i`.
fn is_spec(t: &Tokens<'_>, i: usize) -> bool {
    t.text(i) == "spec" && t.text(i + 1) == "!" && t.kind(i + 2) == Some(Kind::Open)
}

/// A type as rustc prints it: no space but between two words and after a comma.
fn type_text(t: &Tokens<'_>, from: usize, to: usize) -> String {
    let mut out = String::new();
    let word = |i: usize| matches!(t.kind(i), Some(Kind::Ident | Kind::Lifetime | Kind::Literal));
    // `&'a [T]`, `&mut (A, B)`
    let keyword = |i: usize| {
        t.kind(i) == Some(Kind::Lifetime) || matches!(t.text(i), "mut" | "const" | "dyn" | "impl")
    };
    let mut last: Option<usize> = None;
    for i in from..to.min(t.list.len()) {
        if t.kind(i) == Some(Kind::Doc) {
            continue;
        }
        // `Vec::<u8>` in a type is `Vec<u8>`.
        if t.text(i) == "::" && t.text(i + 1) == "<" {
            continue;
        }
        let spaced = matches!(t.text(i), "+" | "=" | "->");
        let after = last.is_some_and(|l| {
            matches!(t.text(l), "," | ";" | ":" | "+" | "=" | "->")
                || (word(l) && word(i))
                || (word(i) && matches!(t.text(l), ")" | "]" | ">"))
                || (keyword(l) && !matches!(t.text(i), "," | ">" | ")" | "]" | ";"))
        });
        if last.is_some() && (spaced || after) {
            out.push(' ');
        }
        out.push_str(if t.kind(i) == Some(Kind::Ident) { plain(t.text(i)) } else { t.text(i) });
        last = Some(i);
    }
    out
}
