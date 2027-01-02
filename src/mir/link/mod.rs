//! Joining a dump to the source it was made from.
//!
//! A dump names each function by the end of its path that is unique in the crate, and a
//! method by the place of its `impl`. The source reader has every function of the crate
//! under its whole path, so the two meet here once, and everything after asks for a
//! function by its number.
//!
//! A pairing that is not certain is not made. A contract checked against another
//! function's body, or a call run into it, is a wrong verdict; a contract that found no
//! body is reported.

mod instances;
pub(crate) mod joined;
pub(crate) mod library;
pub(crate) mod nested;
mod pairing;
#[cfg(test)]
mod tests;

use crate::mir::exec::{Below, Facts};
use crate::mir::link::instances::{Instances, fill};
use crate::mir::link::pairing::{Places, invert, pair};
use crate::mir::parse::path::{split_as, split_last, tail, type_head, without_arguments};
use crate::mir::parse::{At, Callee, Const, ConstItem, MirFn, MirProgram, Operand, Term, Ty};
use crate::mir::spec::krate::{
    Generic, Item, LoopDef, Owner, Place, Pos, SourceFn, TraitId, TraitRef,
};
use crate::mir::spec::names::{Res, Space};
use crate::mir::spec::{FnContract, Specs};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Bound;
use std::sync::{Arc, Mutex, OnceLock};

/// Traits of the library that a dump names without a path. None has a method that says how long a
/// reference lives which it is given.
const OF_CORE: [&str; 65] = [
    "Add",
    "AddAssign",
    "AsMut",
    "AsRef",
    "BitAnd",
    "BitAndAssign",
    "BitOr",
    "BitOrAssign",
    "BitXor",
    "BitXorAssign",
    "Borrow",
    "BorrowMut",
    "BuildHasher",
    "Clone",
    "Debug",
    "Default",
    "Deref",
    "DerefMut",
    "Display",
    "Div",
    "DivAssign",
    "DoubleEndedIterator",
    "Drop",
    "Eq",
    "Error",
    "ExactSizeIterator",
    "Extend",
    "Fn",
    "FnMut",
    "FnOnce",
    "From",
    "FromIterator",
    "FromResidual",
    "FromStr",
    "Hash",
    "Hasher",
    "Index",
    "IndexMut",
    "Into",
    "IntoIterator",
    "Iterator",
    "Mul",
    "MulAssign",
    "Neg",
    "Not",
    "Ord",
    "PartialEq",
    "PartialOrd",
    "Product",
    "RangeBounds",
    "Rem",
    "RemAssign",
    "Shl",
    "ShlAssign",
    "Shr",
    "ShrAssign",
    "Sub",
    "SubAssign",
    "Sum",
    "ToOwned",
    "ToString",
    "Try",
    "TryFrom",
    "TryInto",
    "Write",
];

/// What each type and const parameter of a function stands for in one call.
pub(crate) type Bindings = BTreeMap<String, Ty>;

/// A function's contract, and the names its clauses give the parameters.
#[derive(Clone, Debug)]
pub(crate) struct Claim<'a> {
    pub(crate) contract: &'a FnContract,
    /// The function the contract is written on.
    pub(crate) source: &'a SourceFn,
    /// True when that is a trait's declaration of the method, and the body is an `impl`'s.
    pub(crate) inherited: bool,
}

/// A constant's definition, and what the parameters in it stand for.
#[derive(Clone, Debug)]
pub(crate) struct Definition<'a> {
    pub(crate) item: &'a ConstItem,
    pub(crate) bindings: Bindings,
    /// The const parameters it can mention.
    pub(crate) consts: Vec<(&'a str, &'a Ty)>,
}

/// Something that a `static` can have which only the crate writes to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Held {
    pub(crate) what: What,
    /// What the processor certainly has wherever this is there.
    pub(crate) has: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum What {
    /// A function by its name, and what a pointer to it is made as.
    Function(String, Ty),
    /// A number, or a `bool` as one.
    Number(u128),
}

/// A dump, the source behind it, and which item of one is which of the other.
#[derive(Debug)]
pub(crate) struct Linked<'a> {
    pub(crate) prog: &'a MirProgram,
    pub(crate) specs: &'a Specs,
    pairs: Arc<Pairs<'a>>,
    /// What was shown of the functions that call themselves.
    pub(crate) facts: Mutex<Facts>,
}

/// Which item of a dump is which of the source, and what else is said once for all of them.
/// Nothing here is about what is written of a struct.
#[derive(Debug)]
pub(crate) struct Pairs<'a> {
    /// For each function of the dump, the source function it is.
    source_of: Vec<Option<usize>>,
    /// For each function of the source, the dump's body of it.
    body_of: Vec<Option<usize>>,
    /// For each function of the dump, and then each constant and each static, the `impl` its
    /// name says it is in.
    impl_of: Vec<Option<usize>>,
    /// For each constant of the source, the dump's definition of it.
    const_of: Vec<Option<usize>>,
    /// The definitions no constant of the source was found for, by the name that is printed.
    loose_consts: BTreeMap<&'a str, Vec<usize>>,
    /// Functions of the dump by the name it prints.
    by_name: BTreeMap<&'a str, Vec<usize>>,
    /// The methods in each `impl` of the source.
    in_block: BTreeMap<usize, Vec<usize>>,
    /// Functions by the type of their first argument, where that has a name of its own.
    by_first: BTreeMap<&'a str, Vec<usize>>,
    /// The bodies of the constants and the statics, by where they are and by their names.
    fixed: BTreeMap<usize, usize>,
    fixed_named: BTreeMap<&'a str, Vec<usize>>,
    /// The names of the functions and the constants in an `impl` that the source was not read to
    /// have, with the bodies of the functions.
    unread: BTreeMap<&'a str, Vec<usize>>,
    /// Whether `{:1$}` panics for more than a `u16` has room for. See [`Linked::widths_are_u16`].
    widths_are_u16: OnceLock<bool>,
    /// The functions that are used as a value somewhere, by their last names.
    values: OnceLock<BTreeSet<String>>,
    /// For each file the dump names, the files of the source it can be.
    files: Vec<Vec<usize>>,
    /// How much there is to run in each function that was asked about, by the number of its body.
    pub(crate) below: Mutex<BTreeMap<usize, Below>>,
    /// Copies of generic bodies with their parameters filled in.
    instances: Instances,
    /// The same of those of the [library].
    of_library: Instances,
    /// Whether some function has a raw pointer or asks for a capacity. Where none does, it is
    /// of no matter to which buffer the elements of a `Vec` are in.
    pub(crate) minds_buffers: bool,
    /// Whether some function can say of a reference how long it lives, or make a copy of a value
    /// that the compiler does not know of.
    pub(crate) lets_loose: bool,
    /// Whether code that came from elsewhere may keep a reference. See [`Linked::lets_keep`].
    lets_keep: OnceLock<bool>,
    /// Whether some function says when it may panic.
    pub(crate) has_panics_if: bool,
    /// Whether some function makes a number of an address, or puts one in an atomic.
    pub(crate) gives_addresses: bool,
    /// The traits whose every `impl` is known.
    closed: OnceLock<BTreeSet<usize>>,
    /// The methods called `drop`, by the paths of the types that they are of.
    drops: OnceLock<BTreeMap<String, Vec<usize>>>,
    /// All that there can be in each `static` that only the crate writes to, by its name. The
    /// first is what it begins with.
    pub(crate) held: OnceLock<BTreeMap<String, Vec<Held>>>,
}

impl<'a> Pairs<'a> {
    fn new(prog: &'a MirProgram, specs: &Specs) -> Pairs<'a> {
        let krate = &specs.krate;
        let mut places = Places::new(specs);
        let names: Vec<&str> = prog.fns.iter().map(|f| f.name.as_str()).collect();
        let printed = places.read_all(&names);

        let paths: Vec<&str> = krate.fns.iter().map(|f| f.path.as_str()).collect();
        let usable = |i: usize| krate.fns[i].has_body && krate.fns[i].sure();
        let inside = |i: usize| krate.fns[i].owner != Owner::Free;
        let mut source_of = pair(&printed, &paths, krate.whole, &inside, &usable);
        for (i, s) in source_of.iter_mut().enumerate() {
            let f = &prog.fns[i];
            let args: Vec<&Ty> = f.arg_locals.iter().filter_map(|l| f.ty_of(*l)).collect();
            *s = s.filter(|s| krate.fns[*s].agrees(&args, &f.ret_ty));
        }
        let names: Vec<&str> = prog.consts.iter().map(|c| c.name.as_str()).collect();
        let consts = places.read_all(&names);
        let names: Vec<&str> = prog.statics.iter().map(|c| c.name.as_str()).collect();
        let statics = places.read_all(&names);
        let paths: Vec<&str> = krate.consts.iter().map(|c| c.path.as_str()).collect();
        let inside = |i: usize| krate.consts[i].owner != Owner::Free;
        let pairs = pair(&consts, &paths, krate.whole, &inside, &|_| true);

        let mut by_name: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        let mut by_first: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        let mut in_block: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        // What `#[derive(Tr)]` makes can be of any trait and for any type, unless it is one of the
        // library's.
        let is_of_library = |b: usize| {
            let of = krate.impls[b].of.as_ref();
            of.is_some_and(|of| matches!(&of.id, TraitId::External(p) if p.starts_with("std::")))
        };
        let was_read = |b: usize| !krate.impls[b].derived || is_of_library(b);
        for (i, f) in prog.fns.iter().enumerate() {
            by_name.entry(&f.name).or_default().push(i);
            let first = f.arg_locals.first().and_then(|l| f.ty_of(*l));
            if let Some(Ty::Other(name)) = first.map(Ty::referent) {
                by_first.entry(name).or_default().push(i);
            }
            if let Some(b) = printed[i].block {
                in_block.entry(b).or_default().push(i);
            }
        }
        let names = prog.fns.iter().map(|f| &f.name).zip(&printed).enumerate();
        let fns = names.map(|(i, (name, p))| (name, p, Some(i)));
        let names = prog.consts.iter().map(|c| &c.name).zip(&consts);
        let mut unread: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for (name, p, body) in fns.chain(names.map(|(name, p)| (name, p, None))) {
            let (of, name) = split_last(name);
            if of.ends_with('>') && !p.block.is_some_and(was_read) {
                unread.entry(name).or_default().extend(body);
            }
        }
        let mut loose_consts: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for i in (0..pairs.len()).filter(|i| pairs[*i].is_none()) {
            loose_consts.entry(&prog.consts[i].name).or_default().push(i);
        }
        let mut fixed = BTreeMap::new();
        let mut fixed_named: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for (n, c) in (prog.fns.len()..).zip(prog.consts.iter().chain(&prog.statics)) {
            if let ConstItem::Body(f) = &c.item {
                fixed.insert(address(f), n);
                fixed_named.entry(&f.name).or_default().push(n);
            }
        }
        Pairs {
            body_of: invert(&source_of, krate.fns.len()),
            source_of,
            impl_of: printed.iter().chain(&consts).chain(&statics).map(|p| p.block).collect(),
            const_of: invert(&pairs, krate.consts.len()),
            loose_consts,
            files: prog.files.iter().map(|f| places.files(f)).collect(),
            by_name,
            by_first,
            in_block,
            fixed,
            fixed_named,
            unread,
            widths_are_u16: OnceLock::new(),
            values: OnceLock::new(),
            instances: Instances::new(prog.fns.len()),
            below: Mutex::default(),
            of_library: Instances::new(library::bodies().len()),
            closed: OnceLock::new(),
            drops: OnceLock::new(),
            held: OnceLock::new(),
            // Nobody sees what an `unsafe` function without a body does.
            lets_loose: prog.fns.iter().any(MirFn::lets_loose)
                || krate.fns.iter().any(|f| f.is_unsafe && !f.has_body),
            lets_keep: OnceLock::new(),
            has_panics_if: krate
                .fns
                .iter()
                .any(|f| f.contract.as_ref().is_some_and(|c| !c.panics_if.is_empty())),
            gives_addresses: prog.fns.iter().any(MirFn::gives_addresses),
            minds_buffers: prog.fns.iter().any(|f| f.minds_buffers() || f.lets_loose())
                || krate.fns.iter().any(|f| {
                    let of_loops = f.loops.iter().map(|l| &l.contract);
                    let mut all = f.contract.iter().chain(of_loops).flat_map(|c| c.clauses());
                    all.any(|text| text.contains("capacity"))
                }),
        }
    }
}

impl<'a> std::ops::Deref for Linked<'a> {
    type Target = Pairs<'a>;

    fn deref(&self) -> &Pairs<'a> {
        &self.pairs
    }
}

/// Where a body is, by which it is known.
fn address(f: &MirFn) -> usize {
    std::ptr::from_ref(f).addr()
}

impl<'a> Linked<'a> {
    pub(crate) fn new(prog: &'a MirProgram, specs: &'a Specs) -> Linked<'a> {
        Linked { prog, specs, pairs: Arc::new(Pairs::new(prog, specs)), facts: Mutex::default() }
    }

    /// Why nothing can be said of this crate: something in it that a dump does not tell apart
    /// from what the language has.
    pub(crate) fn unreadable(&self) -> Option<String> {
        let number = || {
            let name = self.prog.like_a_number()?;
            Some(format!("the crate has a constant `{name}`, which prints like that number"))
        };
        self.specs.unreadable().or_else(number)
    }

    /// The same crate, of whose structs something else is said.
    pub(crate) fn with<'b>(&self, specs: &'b Specs) -> Linked<'b>
    where
        'a: 'b,
    {
        Linked { prog: self.prog, specs, pairs: Arc::clone(&self.pairs), facts: Mutex::default() }
    }

    /// Where a place that the dump gives is in the source, in the first file it can be in.
    pub(crate) fn place(&self, at: At) -> Option<Place> {
        let file = *self.files.get(at.file as usize)?.first()?;
        let pos = Pos { line: at.line as usize, col: at.col as usize };
        (at.line > 0).then_some(Place { file, pos })
    }

    /// Whether these places of a function's body are what is in one of its loops: none is
    /// outside it, and one is in no loop that it contains.
    ///
    /// What a macro expands to is where the macro is defined, and says nothing.
    pub(crate) fn make_up(
        &self,
        places: impl Iterator<Item = At>,
        f: &SourceFn,
        l: &LoopDef,
    ) -> bool {
        let mut own = false;
        for at in places {
            let known = self.files.get(at.file as usize).is_some_and(|fs| fs.contains(&f.at.file));
            let pos = Pos { line: at.line as usize, col: at.col as usize };
            if !known || !(f.at.pos..=f.end).contains(&pos) {
                continue;
            }
            if !(l.at.pos..=l.end).contains(&pos) {
                return false;
            }
            own |= !l.inner.iter().any(|(from, to)| (*from..=*to).contains(&pos));
        }
        own
    }

    /// Whether a loop of a function is written in a macro that is somewhere else.
    pub(crate) fn is_of_a_macro(f: &SourceFn, l: &LoopDef) -> bool {
        l.at.file != f.at.file || !(f.at.pos..=f.end).contains(&l.at.pos)
    }

    /// Whether a place of the dump is that of a loop itself, which is where it goes round again.
    pub(crate) fn is_at(&self, at: At, l: &LoopDef) -> bool {
        let known = self.files.get(at.file as usize).is_some_and(|fs| fs.contains(&l.at.file));
        known && (at.line as usize, at.col as usize) == (l.at.pos.line, l.at.pos.col)
    }

    /// Whether a place of the dump is in a loop of the source.
    pub(crate) fn within(&self, at: At, l: &LoopDef) -> bool {
        let known = self.files.get(at.file as usize).is_some_and(|fs| fs.contains(&l.at.file));
        let pos = Pos { line: at.line as usize, col: at.col as usize };
        known && (l.at.pos..=l.end).contains(&pos)
    }

    /// The function of the dump that a body is, or is a copy of with its parameters filled
    /// in.
    pub(crate) fn origin(&self, f: &MirFn) -> Option<usize> {
        let fixed = || self.fixed_named.get(f.name.as_str()).map_or(&[][..], Vec::as_slice);
        self.number(f).or_else(|| match (self.printed(&f.name), fixed()) {
            ([only], []) | ([], [only]) => Some(*only),
            _ => self.instances.body_of(f),
        })
    }

    /// The traits whose every `impl` is known, which `find` says once.
    pub(crate) fn closed_traits(&self, find: impl Fn() -> BTreeSet<usize>) -> &BTreeSet<usize> {
        self.closed.get_or_init(find)
    }

    /// The source of a function of the dump.
    pub(crate) fn source(&self, body: usize) -> Option<&'a SourceFn> {
        self.source_of.get(body)?.map(|s| &self.specs.krate.fns[s])
    }

    /// A body by its number. Behind the functions come those of the constants, and then those
    /// of the statics. A constant that `rustc` has worked out has none.
    pub(crate) fn at(&self, body: usize) -> &'a MirFn {
        match self.prog.fns.get(body) {
            Some(f) => f,
            None => self.fixed_at(body).expect("it is the number of a body"),
        }
    }

    fn fixed_at(&self, body: usize) -> Option<&'a MirFn> {
        let n = body.checked_sub(self.prog.fns.len())?;
        match &self.prog.consts.iter().chain(&self.prog.statics).nth(n)?.item {
            ConstItem::Body(f) => Some(f),
            ConstItem::Value(_) => None,
        }
    }

    /// The number that the body of a `static` has among all of them.
    pub(crate) fn number_of_static(&self, n: usize) -> usize {
        self.prog.fns.len() + self.prog.consts.len() + n
    }

    /// Whether a function that a pointer in a `static` leads to can be called as one of this
    /// type.
    pub(crate) fn is_held_as(&self, name: &str, ty: &Ty) -> bool {
        let safe = |ty: &Ty| ty.label().trim_start_matches("unsafe ").to_string();
        let mut all = self.held.get().into_iter().flat_map(BTreeMap::values).flatten();
        all.any(|h| matches!(&h.what, What::Function(f, t) if f == name && safe(t) == safe(ty)))
    }

    /// Whether a body is that of a constant or a static.
    pub(crate) fn is_fixed(&self, body: usize) -> bool {
        body >= self.prog.fns.len()
    }

    /// Every body there is, with its number.
    pub(crate) fn bodies(&self) -> impl Iterator<Item = (usize, &'a MirFn)> + '_ {
        self.prog.fns.iter().enumerate().chain(self.fixed())
    }

    /// Those of the constants and the statics.
    fn fixed(&self) -> impl Iterator<Item = (usize, &'a MirFn)> + '_ {
        let first = self.prog.fns.len();
        let fixed = self.prog.consts.iter().chain(&self.prog.statics).enumerate();
        fixed.filter_map(move |(n, c)| match &c.item {
            ConstItem::Body(f) => Some((first + n, &**f)),
            ConstItem::Value(_) => None,
        })
    }

    /// The dump's body of a function of the source.
    pub(crate) fn body(&self, source: usize) -> Option<usize> {
        self.body_of[source]
    }

    /// The `impl` a body of the dump stands in.
    pub(crate) fn block(&self, body: usize) -> Option<usize> {
        self.impl_of[body]
    }

    /// Whether a `#[derive(…)]` made a body.
    pub(crate) fn is_derived(&self, body: usize) -> bool {
        self.block(body).is_some_and(|i| self.specs.krate.impls[i].derived)
    }

    /// Whether nothing undefined can come of what a body does itself, whatever it calls does.
    pub(crate) fn is_careful(&self, f: &MirFn) -> bool {
        let safe = |body: usize| match self.source(body) {
            Some(f) => self.specs.krate.is_safe_throughout(f),
            None => self.is_derived(body),
        };
        // A closure is written in the function that it is in.
        let body = match f.name.split_once("::{closure#") {
            Some((outer, _)) => match self.printed(outer) {
                [only] => Some(*only),
                _ => None,
            },
            None => self.origin(f),
        };
        body.is_some_and(safe)
    }

    /// Whether a body is what is run when a value of its type is dropped.
    pub(crate) fn is_drop(&self, f: &MirFn) -> bool {
        let of = self.number(f).and_then(|i| self.block(i));
        let of = of.and_then(|i| self.specs.krate.impls[i].of.as_ref());
        of.is_some_and(TraitRef::is_drop) && split_last(&f.name).1 == "drop"
    }

    /// The bodies that can be what is run when a value of a type of the crate is dropped, and
    /// those where it is not known of what type they are.
    pub(crate) fn drops(&self, of: &str) -> impl Iterator<Item = usize> {
        [of, ""].into_iter().filter_map(|of| self.all_drops().get(of)).flatten().copied()
    }

    /// Whether one of them can be for a type of some kind.
    pub(crate) fn some_destructor(&self, of: &dyn Fn(&Ty) -> bool) -> bool {
        let mut all = self.all_drops().values().flatten().map(|i| &self.prog.fns[*i]);
        all.any(|f| f.ty_of(f.arg_locals[0]).is_some_and(of))
    }

    /// Every method `drop` that takes a `&mut self` and no more, by the path of its type.
    fn all_drops(&self) -> &BTreeMap<String, Vec<usize>> {
        let find = || {
            let mut all: BTreeMap<String, Vec<usize>> = BTreeMap::new();
            for (i, f) in self.prog.fns.iter().enumerate() {
                let (within, name) = split_last(&f.name);
                let [me] = f.arg_locals[..] else { continue };
                let Some(Ty::Ref { to, mutable: true }) = f.ty_of(me) else { continue };
                if name != "drop" || !within.ends_with('>') {
                    continue;
                }
                let known = match &**to {
                    Ty::Other(name) => self.specs.krate.type_named(type_head(name)),
                    _ => Ok(None),
                };
                let path = known.ok().flatten().map_or("", |(path, _)| path);
                all.entry(path.to_string()).or_default().push(i);
            }
            all
        };
        self.drops.get_or_init(find)
    }

    /// The structs whose invariant a function says that it breaks, by their paths. `Err` when
    /// it may not say so: somebody could call it who does not know that.
    pub(crate) fn broken(&self, claim: &Claim<'_>) -> Result<BTreeSet<String>, String> {
        let krate = &self.specs.krate;
        let f = claim.source;
        let mut out = BTreeSet::new();
        for name in &claim.contract.breaks {
            let found = krate.resolve(f.scope, name, Space::Types);
            let Res::Item(Item::Struct(i)) = found else {
                return Err(format!("`breaks: {name}`, and that is no struct of the crate"));
            };
            if krate.structs[i].invariant.is_none() {
                return Err(format!("`breaks: {name}`, and that struct has no `invariant:`"));
            }
            out.insert(krate.structs[i].path.clone());
        }
        match self.who_else_calls(f).filter(|_| !out.is_empty()) {
            None => Ok(out),
            Some(who) => Err(format!(
                "a function that `breaks:` an invariant is for the crate to call: {who}"
            )),
        }
    }

    /// Who can call a function besides those that name it in the crate.
    fn who_else_calls(&self, f: &SourceFn) -> Option<&'static str> {
        let of_trait = match f.owner {
            Owner::Impl(i) => self.specs.krate.impls[i].of.is_some(),
            Owner::Trait(_) => true,
            Owner::Free => false,
        };
        match () {
            () if of_trait => Some("it is a trait's, and whoever knows the trait can call it"),
            () if f.exported => Some("it is `pub`, and code outside the crate can call it"),
            () if self.is_a_value(&f.name) => {
                Some("a function of that name is used as a value, and can be called through it")
            }
            () => None,
        }
    }

    /// Whether everybody who calls a function can see to something: its name is there where it is
    /// called, in the crate or in an `unsafe` block.
    pub(crate) fn can_ask_its_caller(&self, f: &SourceFn) -> bool {
        let of_none = SourceFn { exported: f.exported && !f.is_unsafe, ..f.clone() };
        self.who_else_calls(&of_none).is_none()
    }

    /// Whether the dump has a function of this name where a value can be.
    fn is_a_value(&self, name: &str) -> bool {
        let find = || {
            let operands = self.bodies().flat_map(|(_, f)| f.operands());
            let named = operands.filter_map(|o| match o {
                Operand::Const(Const::Other(text)) => Some(tail(type_head(text)).to_string()),
                _ => None,
            });
            named.collect()
        };
        self.values.get_or_init(find).contains(name)
    }

    /// Whether the compiler is known to be one whose `format_args!` panics for a width or a
    /// precision of more than 65535. Rust 1.85 takes any. Those that write the text and its
    /// placeholders into one string panic, as Rust 1.97 does, and of others it is not known here.
    pub(crate) fn widths_are_u16(&self) -> bool {
        let is_one = |f: &MirFn| {
            f.blocks.iter().any(|b| match &b.term {
                Term::Call { callee: Callee::Name(name), .. } => {
                    name.contains("Arguments::") && split_last(name).1.starts_with("new::<")
                }
                _ => false,
            })
        };
        *self.widths_are_u16.get_or_init(|| self.bodies().any(|(_, f)| is_one(f)))
    }

    /// Whether code that came from elsewhere may be given a reference that it can keep, for it was
    /// told how long that lives. A dump has no word of it, so the source has to say so, and it has
    /// to be there: a trait of another crate can ask for any, and so can what a macro makes.
    pub(crate) fn lets_keep(&self) -> bool {
        let krate = &self.specs.krate;
        let is_elsewhere = |path: &str| {
            let path = without_arguments(path);
            let is_std = match path.split_once("::") {
                Some((first, _)) => matches!(first, "std" | "core" | "alloc"),
                None => OF_CORE.contains(&&*path) && !krate.is_of_another(&path),
            };
            let mut own = krate.traits_ending(&path).iter().map(|&t| &krate.traits[t].path);
            !own.any(|own| krate.prints(own, &path)) && !is_std
        };
        let asks = |name: &str| {
            let of = split_last(name).0.strip_prefix('<').and_then(|of| of.strip_suffix('>'));
            of.and_then(|of| split_as(of).1).is_some_and(is_elsewhere)
        };
        let calls = |f: &MirFn| {
            f.blocks.iter().any(|b| match &b.term {
                Term::Call { callee: Callee::Name(name), .. } => asks(name),
                _ => false,
            })
        };
        *self.lets_keep.get_or_init(|| {
            krate.lets_keep
                || krate.not_seen.files
                || krate.not_seen.others.is_some()
                || krate.not_seen.attributes.is_some()
                || krate.not_seen.calls.iter().any(|name| krate.macros.contains(name))
                || self.prog.fns.iter().any(calls)
        })
    }

    /// Whether a function of the dump is of the crate itself and not of one that it is built with.
    pub(crate) fn is_own(&self, body: usize) -> bool {
        self.prog.others_from.is_none_or(|others| body < others)
    }

    /// The functions the dump prints under exactly this name.
    pub(crate) fn printed(&self, name: &str) -> &[usize] {
        self.by_name.get(name).map_or(&[], Vec::as_slice)
    }

    /// The name over the body of a free function, or of a closure in one, for one that a pointer is
    /// made of or that has a constant in it. That is printed there by its whole path: `m::f::<u8>`,
    /// where the dump has `f`.
    pub(crate) fn name_of_path(&self, name: &str) -> Option<String> {
        let path = name.split_once("::{closure#").map_or(name, |(path, _)| path);
        let path = type_head(path);
        let own = &self.at(self.body_at(path)?).name;
        (self.printed(own).len() == 1).then(|| format!("{own}{}", &name[path.len()..]))
    }

    /// The body of the function, which is no method, that the source has at a path.
    pub(crate) fn body_at(&self, path: &str) -> Option<usize> {
        let krate = &self.specs.krate;
        let is = |i: &usize| krate.fns[*i].path == path && krate.fns[*i].owner == Owner::Free;
        let mut all = krate.fns_named(tail(path)).iter().copied().filter(is);
        self.body(all.next().filter(|_| all.next().is_none())?)
    }

    /// Whether a path is that of a tuple struct or a variant, which is a function as well.
    pub(crate) fn is_constructor(&self, name: &str) -> bool {
        let hits = self.printed(&without_arguments(name));
        !hits.is_empty() && hits.iter().all(|&i| self.prog.fns[i].is_constructor())
    }

    /// The number of a body of the dump.
    pub(crate) fn number(&self, f: &MirFn) -> Option<usize> {
        let mut named = self.printed(&f.name).iter().copied();
        let function = named.find(|&i| std::ptr::eq(&self.prog.fns[i], f));
        function.or_else(|| self.fixed.get(&address(f)).copied())
    }

    /// The methods of a name in an `impl` of the source.
    pub(crate) fn in_block(&self, block: usize, name: &str) -> impl Iterator<Item = usize> {
        let all = self.in_block.get(&block).into_iter().flatten().copied();
        // A closure or a function inside the method has a longer name.
        all.filter(move |&i| {
            let (within, last) = split_last(&self.prog.fns[i].name);
            last == name && within.ends_with('>')
        })
    }

    /// The functions whose first argument is of a type of this name, or leads to one.
    pub(crate) fn by_first(&self, ty: &str) -> &[usize] {
        self.by_first.get(ty).map_or(&[], Vec::as_slice)
    }

    /// The closures in a function.
    pub(crate) fn closures_in(&self, f: &MirFn) -> impl Iterator<Item = &'a MirFn> {
        let within = format!("{}::{{closure#", f.name);
        let all =
            self.by_name.range::<str, _>((Bound::Included(within.as_str()), Bound::Unbounded));
        let all: Vec<_> = all.take_while(|(n, _)| n.starts_with(&within)).collect();
        all.into_iter().flat_map(|(_, all)| all).map(|&i| &self.prog.fns[i])
    }

    /// Whether there is a function or a constant of this name in an `impl` that the source was not
    /// read to have.
    pub(crate) fn is_unread(&self, name: &str) -> bool {
        self.unread.contains_key(name)
    }

    /// The type of the first argument of each such function, if it has one.
    pub(crate) fn first_of_unread(&self, name: &str) -> impl Iterator<Item = &'a Ty> {
        let all = self.unread.get(name).into_iter().flatten().map(|&i| &self.prog.fns[i]);
        all.filter_map(|f| f.ty_of(*f.arg_locals.first()?))
    }

    /// The dump's definition of a constant of the source.
    pub(crate) fn const_item(&self, id: usize) -> Option<&'a ConstItem> {
        self.const_of[id].map(|i| &self.prog.consts[i].item)
    }

    /// The definition printed as `name`, among those that are no constant the source
    /// reader knows: promoted ones, and what a macro declares.
    pub(crate) fn loose_const(&self, name: &str) -> Option<&'a ConstItem> {
        match self.loose_consts.get(name)?.as_slice() {
            [only] => Some(&self.prog.consts[*only].item),
            _ => None,
        }
    }

    /// The definition of a constant that `rustc` lifted out of a function. Functions that a
    /// macro makes print alike, and then so do theirs.
    pub(crate) fn promoted(&self, body: usize, number: &str) -> Option<&'a ConstItem> {
        let name = format!("{}::{number}", self.prog.fns[body].name);
        let first = self.prog.fns.len();
        let named = self.loose_consts.get(name.as_str())?.iter();
        let mut hits = named.filter(|&&i| self.impl_of[first + i] == self.impl_of[body]);
        let hit = hits.next()?;
        hits.next().is_none().then_some(&self.prog.consts[*hit].item)
    }

    /// The definition of a constant that the source has in the body of a function.
    pub(crate) fn const_within(&self, body: usize, name: &str) -> Option<&'a ConstItem> {
        let krate = &self.specs.krate;
        let path = format!("{}::{name}", self.source(body)?.path);
        let named = krate.consts_ending(&path).iter().copied();
        let mut hits = named.filter(|i| krate.consts[*i].path == path);
        let hit = hits.next()?;
        hits.next().is_none().then(|| self.const_item(hit))?
    }

    /// The const parameters in effect in a body.
    pub(crate) fn const_params(&self, body: usize) -> Vec<(&'a str, &'a Ty)> {
        let Some(f) = self.source(body) else {
            let of = self.made_for(body).into_iter();
            return of.filter_map(|g| Some((g.name.as_str(), g.constant.as_ref()?))).collect();
        };
        let own = f.generics.iter().filter_map(|g| Some((g.name.as_str(), g.constant.as_ref()?)));
        own.chain(self.specs.krate.const_params(f.scope)).collect()
    }

    /// The parameters that a body without a source of its own is under: a method that a
    /// `#[derive(…)]` made has those of the struct, and a constant those of the `impl`.
    fn made_for(&self, body: usize) -> Vec<&'a Generic> {
        let of = self.block(body).map(|i| &self.specs.krate.impls[i]);
        let method = !self.at(body).name.contains("{closure#");
        let of = of.filter(|of| method && (of.derived || self.is_fixed(body)));
        of.map_or(Vec::new(), |of| of.params.iter().collect())
    }

    /// The parameter of its own that a method has which a `#[derive(…)]` made. There is one:
    /// `fn hash<__H: Hasher>(&self, state: &mut __H)`.
    pub(crate) fn hashed_by(&self, body: usize) -> Option<&'static str> {
        (self.is_derived(body) && split_last(&self.at(body).name).1 == "hash").then_some("__H")
    }

    /// The names of the parameters in effect in a body. `Self` is one in what a trait provides.
    pub(crate) fn params(&self, body: usize) -> Vec<&'a str> {
        let Some(f) = self.source(body) else {
            let own = self.made_for(body).into_iter().map(|g| g.name.as_str());
            return own.chain(self.hashed_by(body)).collect();
        };
        let own = f.generics.iter().map(|g| g.name.as_str());
        let of_trait = matches!(f.owner, Owner::Trait(_)).then_some("Self");
        own.chain(self.specs.krate.params(f.scope)).chain(of_trait).collect()
    }

    /// Whether a const parameter prints like a constant of the crate: `const K` is either
    /// one where both are called `K`.
    pub(crate) fn is_constant_too(&self, param: &str) -> bool {
        let krate = &self.specs.krate;
        krate.consts_ending(param).iter().any(|&i| krate.consts[i].path == param)
            || self.loose_consts.contains_key(param)
    }

    fn fill(&self, f: &MirFn, tag: usize, bindings: &Bindings, consts: &[(&str, &Ty)]) -> MirFn {
        fill(f, tag, bindings, consts, &|n| self.is_constant_too(n))
    }

    /// A body with its parameters filled in, or the body itself when it has none to fill.
    pub(crate) fn instance(&'a self, body: usize, bindings: Bindings) -> &'a MirFn {
        let f = &self.prog.fns[body];
        let consts = self.const_params(body);
        // A parameter bound to itself is a generic function calling itself.
        let itself = |name: &str, ty: &Ty| matches!(ty, Ty::Other(n) if n == name);
        let same = bindings.iter().all(|(n, t)| itself(n, t))
            && consts.iter().all(|(n, _)| bindings.contains_key(*n));
        if same {
            return f;
        }
        self.instances.get(body, bindings, |tag, bindings| self.fill(f, tag, bindings, &consts))
    }

    /// The body of a method that comes with the trait `Iterator`, with its parameters filled in.
    pub(crate) fn of_library(&'a self, name: &str, bindings: Bindings) -> Option<&'a MirFn> {
        let n = library::named(name)?;
        let fill = |tag, bindings: &_| self.fill(&library::bodies()[n], tag, bindings, &[]);
        Some(self.of_library.get(n, bindings, fill))
    }

    /// The body that computes a constant, with its parameters filled in.
    pub(crate) fn const_body(&'a self, c: Definition<'a>) -> Option<&'a MirFn> {
        let ConstItem::Body(f) = c.item else { return None };
        if c.bindings.is_empty() && c.consts.is_empty() {
            return Some(f);
        }
        let n = *self.fixed.get(&address(f))?;
        let fill = |tag, bindings: &_| self.fill(f, tag, bindings, &c.consts);
        Some(self.instances.get(n, c.bindings, fill))
    }

    /// The bindings of the instance a closure's type is tagged with.
    pub(crate) fn closure<'t>(&self, ty: &'t str) -> (&'t str, Bindings) {
        match ty.split_once("}#") {
            Some((_, tag)) => {
                let made = tag.parse().ok().and_then(|n| self.instances.bindings(n));
                (&ty[..ty.len() - tag.len() - 1], made.unwrap_or_default())
            }
            None => (ty, Bindings::new()),
        }
    }

    /// Why a function of the source has no body here.
    pub(crate) fn unpaired(&self, source: usize) -> String {
        let f = &self.specs.krate.fns[source];
        let krate = &self.specs.krate;
        let named = krate.fns_named(&f.name).iter().map(|&i| &krate.fns[i]);
        let alike = named.filter(|g| g.path == f.path && g.has_body);
        if !f.sure() {
            return "whether it is in the build depends on a `cfg` nothing here decides".into();
        }
        if alike.count() > 1 {
            return "the crate has two functions of that path".into();
        }
        "no function in the dump is certainly this one".into()
    }

    /// What a body of the dump is to be checked against. `Err` when two contracts say so.
    pub(crate) fn claim(&self, body: usize) -> Result<Option<Claim<'a>>, String> {
        let Some(source) = self.source(body) else {
            return match self.lookalike(body) {
                Some(path) => Err(format!(
                    "`{path}` has a contract, and whether this is that function is not certain"
                )),
                None => Ok(None),
            };
        };
        let own = source.contract.as_ref();
        let of_trait = self.declaration(source).and_then(|d| Some((d, d.contract.as_ref()?)));
        match (own, of_trait) {
            (Some(_), Some((d, _))) => Err(format!(
                "both this function and `{}`, which it implements, have a contract; which one it \
                 answers to is not for this tool to choose",
                d.path
            )),
            (Some(contract), None) => Ok(Some(Claim { contract, source, inherited: false })),
            (None, Some((source, contract))) => {
                Ok(Some(Claim { contract, source, inherited: true }))
            }
            (None, None) => Ok(None),
        }
    }

    /// A function with a contract that found no body, and that a body with no source could
    /// be.
    fn lookalike(&self, body: usize) -> Option<&'a str> {
        let name = split_last(&self.prog.fns.get(body)?.name).1;
        let krate = &self.specs.krate;
        let named = krate.fns_named(name).iter().map(|&i| (i, &krate.fns[i]));
        let mut alike = named.filter(|(s, f)| {
            let owes =
                f.contract.is_some() || self.declaration(f).is_some_and(|d| d.contract.is_some());
            f.has_body && owes && self.body(*s).is_none()
        });
        alike.next().map(|(_, f)| f.path.as_str())
    }

    /// The method of a trait of this crate that a method of an `impl` implements.
    pub(crate) fn declaration(&self, f: &SourceFn) -> Option<&'a SourceFn> {
        let Owner::Impl(i) = f.owner else { return None };
        let krate = &self.specs.krate;
        let TraitId::Local(t) = krate.impls[i].of.as_ref()?.id else {
            return None;
        };
        krate.fn_in(Owner::Trait(t), &f.name).map(|i| &krate.fns[i])
    }
}
