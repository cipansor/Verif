//! What a crate declares, as far as its contracts and its layouts need.

use crate::mir::parse::path::{split_last, std_path};
use crate::mir::parse::{Int, LocalIdx, MirFn, Ty};
pub(crate) use crate::mir::spec::cfg::Presence;
use crate::mir::spec::contract::FnContract;
use crate::mir::spec::index::Index;
use crate::mir::spec::joined::Root;
pub(crate) use crate::mir::spec::token::Pos;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

pub(crate) type ScopeId = usize;

/// A crate's items.
///
/// A path here is the one the item is written at: `m::f`, `outer::inner`, `Trait::m`, and
/// `m::impl#3::f` for a function in the crate's fourth `impl`. rustc prints the same
/// path, or the end of it that is unique, with the place of the `impl` for its number.
#[derive(Clone, Debug, Default)]
pub(crate) struct Crate {
    pub(crate) scopes: Vec<Scope>,
    pub(crate) fns: Vec<SourceFn>,
    pub(crate) structs: Vec<StructDef>,
    pub(crate) enums: Vec<EnumDef>,
    /// The path of each `union`, which this reader does not look inside.
    pub(crate) unions: Vec<String>,
    pub(crate) traits: Vec<TraitDef>,
    pub(crate) impls: Vec<ImplDef>,
    pub(crate) aliases: Vec<AliasDef>,
    pub(crate) consts: Vec<ConstDef>,
    /// The path of each `static`.
    pub(crate) statics: Vec<String>,
    /// The files read, in order. The first is the root, and has no path when only its
    /// text was given.
    pub(crate) files: Vec<Option<PathBuf>>,
    /// Contracts that belong to no function this reader found, and files it did not find.
    pub(crate) strays: Vec<Stray>,
    /// Functions with a contract that a `cfg` leaves out of this build.
    pub(crate) left_out: Vec<Stray>,
    /// The names of its macros.
    pub(crate) macros: BTreeSet<String>,
    /// Whether `#[macro_use]` brings in those of another crate.
    pub(crate) uses_macros_of_another: bool,
    /// Whether the build has no library of procedural macros, so that each `#[derive]` of a name
    /// that the standard library has is that one.
    pub(crate) has_no_derives: bool,
    /// What may be made by the macros that were not expanded.
    pub(crate) not_seen: NotSeen,
    /// The crates of the standard library that it certainly has.
    pub(crate) library: Library,
    /// True before the 2018 edition, whose paths start elsewhere.
    pub(crate) edition_2015: bool,
    /// True once the types in it are resolved.
    pub(crate) settled: bool,
    /// Where its items are, once the types in it are resolved.
    pub(super) index: Index,
    /// The text of every file.
    pub(crate) text: String,
    /// What the build is for a processor with.
    pub(crate) features: Vec<String>,
    /// Whether some function is for a processor that has more, or could be.
    pub(crate) minds_features: bool,
    /// Whether code that came from elsewhere may be given a reference that it can keep.
    pub(crate) lets_keep: bool,
    /// What it is called, and then the crates that were joined to it.
    pub(crate) roots: Vec<Root>,
    /// Whether the dump of it has every path whole.
    pub(crate) whole: bool,
}

/// What the items that a macro makes can be about, where the macro was not expanded.
#[derive(Clone, Debug, Default)]
pub(crate) struct NotSeen {
    /// The names of the macros.
    pub(crate) calls: BTreeSet<String>,
    /// Every name in what they were given, and in those of them that are the crate's.
    pub(crate) words: BTreeSet<String>,
    /// Those of the macros that are called outside of any body. What another one makes is in the
    /// function that it is called in.
    pub(crate) of_items: BTreeSet<String>,
    /// A macro that is called and that another crate defines.
    pub(crate) others: Option<String>,
    /// A `#[derive]` or an attribute that is another crate's macro.
    pub(crate) attributes: Option<String>,
    /// Every name that a macro of another crate was given, as its input or in the item it is over.
    pub(crate) given: BTreeSet<String>,
    /// Whether there is a file or a module that could not be read.
    pub(crate) files: bool,
}

/// Which parts of the standard library a crate has besides `core`: `std` unless it is
/// `#![no_std]`, and what an `extern crate` says.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Library {
    /// Whether it is `#![no_std]`, or could be.
    pub(crate) no_std: bool,
    pub(crate) has_std: bool,
    pub(crate) has_alloc: bool,
}

/// Somewhere in the source.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Place {
    pub(crate) file: usize,
    pub(crate) pos: Pos,
}

#[derive(Clone, Debug)]
pub(crate) struct Stray {
    pub(crate) at: Place,
    pub(crate) what: String,
}

/// Where names are looked up: a module, or the body of a function, `impl` or trait.
#[derive(Clone, Debug, Default)]
pub(crate) struct Scope {
    pub(crate) parent: Option<ScopeId>,
    /// The module this is, or is in.
    pub(crate) module: ScopeId,
    pub(crate) path: String,
    pub(crate) names: BTreeMap<String, Vec<Named>>,
    pub(crate) uses: Vec<Use>,
    /// The type and const parameters declared here.
    pub(crate) params: Vec<Generic>,
    /// What `Self` is, inside an `impl` or a trait.
    pub(crate) owner: Owner,
}

/// A type parameter, or a const parameter with its type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Generic {
    pub(crate) name: String,
    pub(crate) constant: Option<Ty>,
    /// The traits that a type for it has.
    pub(crate) bounds: Vec<TraitRef>,
    /// What it stands for where it is left out, as it is in `struct Rgba<T, A = T>`.
    pub(crate) default: Option<Ty>,
}

impl Generic {
    /// What `args` are with those that are left out.
    pub(crate) fn with_defaults(params: &[Generic], mut args: Vec<Ty>) -> Vec<Ty> {
        while let Some(next) = params.get(args.len()).and_then(|p| p.default_among(params, &args)) {
            args.push(next);
        }
        args
    }

    /// What `args` are without the last of them, where that is what they would stand for.
    /// rustc prints no others.
    pub(crate) fn as_printed(params: &[Generic], mut args: Vec<Ty>) -> Vec<Ty> {
        if params.len() != args.len() {
            return args;
        }
        while let Some((last, before)) = args.split_last() {
            if params[before.len()].default_among(params, before).as_ref() != Some(last) {
                break;
            }
            args.pop();
        }
        args
    }

    fn default_among(&self, params: &[Generic], before: &[Ty]) -> Option<Ty> {
        let known = |n: &str| before.get(params.iter().position(|p| p.name == n)?).cloned();
        self.default.as_ref().map(|d| d.substitute(&known))
    }
}

/// Who can name something, by what is written before it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Sight {
    /// There is no `pub` of any kind, so a glob import elsewhere does not see it.
    Module,
    /// Some of the crate, by a `pub(…)`.
    Crate,
    /// Everybody who can name what it is in.
    Everyone,
}

/// One item a name stands for.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Named {
    pub(crate) item: Item,
    pub(crate) presence: Presence,
    pub(crate) sight: Sight,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Item {
    Module(ScopeId),
    Struct(usize),
    Enum(usize),
    Union(usize),
    Trait(usize),
    Alias(usize),
    Fn(usize),
    Const(usize),
    Static,
}

/// `use path as name;`, or `use path::*;` with no name.
#[derive(Clone, Debug)]
pub(crate) struct Use {
    pub(crate) path: Vec<String>,
    pub(crate) name: Option<String>,
    pub(crate) presence: Presence,
    pub(crate) sight: Sight,
    /// What a glob is over, once [`Crate::follow_globs`] has found it.
    pub(crate) glob: Glob,
    /// Whether it is an `extern crate`, whose name `rustc` prints in front of what is in it.
    pub(crate) is_crate: bool,
}

impl NotSeen {
    /// Whether there is something of which nothing is known but that it can make items.
    pub(crate) fn can_be_anything(&self) -> bool {
        self.others.is_some() || self.attributes.is_some() || self.files
    }
}

/// The place whose names a glob import brings in.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) enum Glob {
    /// Not found yet. It counts as nothing.
    #[default]
    Pending,
    Module(ScopeId),
    /// Another crate's module, by its path.
    External(String),
    /// An enum's variants, which are looked up by the enum.
    Variants,
    /// It could bring in any name.
    Unknown,
}

/// What a function or constant belongs to.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Owner {
    #[default]
    Free,
    Impl(usize),
    Trait(usize),
}

/// One function, with or without a contract.
#[derive(Clone, Debug)]
pub(crate) struct SourceFn {
    pub(crate) name: String,
    pub(crate) path: String,
    pub(crate) owner: Owner,
    /// Where the names in its contract are looked up.
    pub(crate) scope: ScopeId,
    pub(crate) at: Place,
    pub(crate) presence: Presence,
    /// True for a `pub fn` and for one that a linker finds by its name. Those with a
    /// `pub(…)` are for this crate alone.
    pub(crate) exported: bool,
    pub(crate) sight: Sight,
    pub(crate) is_unsafe: bool,
    /// The structs of which it does not keep what was found to be true of them, by their paths.
    /// Whoever calls it sees to that.
    pub(crate) loosens: Vec<String>,
    /// Whether the word `unsafe` is in it, in front of it or in its body.
    pub(crate) says_unsafe: bool,
    /// The macros that it calls, each as it is written there.
    pub(crate) calls: BTreeSet<String>,
    pub(crate) contract: Option<FnContract>,
    pub(crate) has_body: bool,
    /// The brace that closes its body.
    pub(crate) end: Pos,
    /// The loops in its body that have a contract of their own.
    pub(crate) loops: Vec<LoopDef>,
    /// Its own type and const parameters, in order.
    pub(crate) generics: Vec<Generic>,
    /// The traits that its `where` asks of `Self`.
    pub(crate) of_self: Vec<TraitRef>,
    /// What it asks of others than its own parameters.
    pub(crate) wheres: Vec<Where>,
    /// `None` when the parameter list has something in it this reader does not know.
    pub(crate) params: Option<Vec<Param>>,
    pub(crate) ret: Ty,
    /// What its `#[target_feature]` says that the processor has.
    pub(crate) needs: Vec<Needed>,
}

impl SourceFn {
    /// What there is to say of a function that nobody wrote here, by what the compiler calls its
    /// parameters.
    pub(crate) fn of_body(f: &MirFn) -> SourceFn {
        let param = |l: &LocalIdx| Param {
            name: f.local_names.get(l).cloned(),
            ty: f.ty_of(*l).cloned().unwrap_or(Ty::Other("_".into())),
        };
        SourceFn {
            name: split_last(&f.name).1.to_string(),
            path: f.name.clone(),
            owner: Owner::Free,
            scope: 0,
            at: Place::default(),
            presence: Presence::Yes,
            exported: false,
            sight: Sight::Module,
            is_unsafe: false,
            loosens: Vec::new(),
            says_unsafe: false,
            calls: BTreeSet::new(),
            contract: None,
            has_body: true,
            end: Pos::default(),
            loops: Vec::new(),
            generics: Vec::new(),
            of_self: Vec::new(),
            wheres: Vec::new(),
            params: Some(f.arg_locals.iter().map(param).collect()),
            ret: f.ret_ty.clone(),
            needs: Vec::new(),
        }
    }
}

/// A feature of a processor that a function is for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Needed {
    pub(crate) name: String,
    /// False where a `cfg_attr` that nothing here decides may leave it out.
    pub(crate) sure: bool,
}

/// A loop with a `spec!` block above it.
#[derive(Clone, Debug)]
pub(crate) struct LoopDef {
    /// The first word of the loop, or its label.
    pub(crate) at: Place,
    /// The brace that closes it.
    pub(crate) end: Pos,
    /// The variable of a `for i in …` or a `for (i, _) in …`.
    pub(crate) counter: Option<String>,
    /// The loops written inside it, first word and last brace.
    pub(crate) inner: Vec<(Pos, Pos)>,
    /// Where the names in the contract are looked up.
    pub(crate) scope: ScopeId,
    pub(crate) contract: FnContract,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Param {
    /// `None` for a pattern that takes the argument apart.
    pub(crate) name: Option<String>,
    pub(crate) ty: Ty,
}

/// What an `impl` says that a type of its trait is: `type Out<T> = [T; 2];`
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct TypeDef {
    pub(crate) params: Vec<Generic>,
    pub(crate) ty: Ty,
}

impl TypeDef {
    /// The type that it is for these arguments. What the parameters of the `impl` are is open.
    pub(crate) fn with(&self, args: &[Ty]) -> Option<Ty> {
        let arg = |n: &str| Some(args[self.params.iter().position(|p| p.name == n)?].clone());
        (args.len() == self.params.len()).then(|| self.ty.substitute(&arg))
    }
}

/// The fields of a struct or an enum's variant, in the order written.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Fields {
    /// True for `(A, B)`, whose fields have no names.
    pub(crate) tuple: bool,
    pub(crate) list: Vec<(String, Ty)>,
}

/// Whose word the invariant of a struct is.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum By {
    /// It is written there, and every function owes it.
    #[default]
    Contract,
    /// Nobody said it. Which part of it is true is being found out.
    Guess,
    /// Nobody said it, and every function that can change such a value was found to keep it.
    Search,
}

#[derive(Clone, Debug)]
pub(crate) struct StructDef {
    pub(crate) path: String,
    pub(crate) scope: ScopeId,
    pub(crate) params: Vec<Generic>,
    /// `None` when which fields it has is not known.
    pub(crate) fields: Option<Fields>,
    /// Those of its fields that are `pub`, with nothing in brackets.
    pub(crate) open: Vec<String>,
    pub(crate) repr: Repr,
    /// The `invariant:` clauses over it, and where the first one is.
    pub(crate) invariant: Option<(FnContract, Place)>,
    pub(crate) by: By,
    pub(crate) over: Vec<Over>,
}

/// An attribute over a type, or over what it is declared in, that the language gives no meaning to,
/// and where it is. It is a macro, or a word for the macro of a `#[derive]`.
#[derive(Clone, Debug)]
pub(crate) struct Over {
    pub(crate) scope: ScopeId,
    pub(crate) path: String,
}

/// What `#[repr(…)]` says of where the parts of a type are.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Repr {
    /// Which rules there are for it.
    pub(crate) rules: Rules,
    /// What the address of a field is a multiple of at most.
    pub(crate) packed: Option<u64>,
    /// What the address of a value is a multiple of at least.
    pub(crate) align: Option<u64>,
}

impl Repr {
    /// Whether the size of a struct is that of its fields one after another. Those of a
    /// `packed` one have nothing between them in whatever order they are.
    pub(crate) fn in_order(&self) -> bool {
        self.rules != Rules::Rust || self.packed == Some(1)
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Rules {
    /// Those of Rust, which leaves nearly everything open. What could not be read is also this.
    #[default]
    Rust,
    C,
    Transparent,
    /// The tag of an enum is this integer.
    Tag(Int),
}

#[derive(Clone, Debug)]
pub(crate) struct EnumDef {
    pub(crate) path: String,
    pub(crate) scope: ScopeId,
    pub(crate) params: Vec<Generic>,
    /// `None` when which variants it has is not known.
    pub(crate) variants: Option<Vec<VariantDef>>,
    pub(crate) repr: Repr,
    pub(crate) over: Vec<Over>,
}

#[derive(Clone, Debug)]
pub(crate) struct VariantDef {
    pub(crate) name: String,
    pub(crate) fields: Fields,
    /// The expression after `=`.
    pub(crate) explicit: Option<String>,
    /// The discriminant, once every expression before it is evaluated.
    pub(crate) discriminant: Option<i128>,
}

#[derive(Clone, Debug)]
pub(crate) struct TraitDef {
    pub(crate) path: String,
    pub(crate) params: Vec<Generic>,
    /// The scope inside of it.
    pub(crate) scope: ScopeId,
    /// The traits that what has this one has too.
    pub(crate) supers: Vec<TraitRef>,
    /// What its `where` asks of others than its parameters and `Self`.
    pub(crate) wheres: Vec<Where>,
    /// The names of the types that are certainly declared in it.
    pub(crate) types: Vec<String>,
}

/// An `impl` block, or the one a `#[derive]` stands for.
#[derive(Clone, Debug)]
pub(crate) struct ImplDef {
    /// Where rustc says it is: its first word, or the derived trait's name.
    pub(crate) at: Place,
    pub(crate) scope: ScopeId,
    pub(crate) presence: Presence,
    /// The path of what it is written in.
    pub(crate) within: String,
    pub(crate) params: Vec<Generic>,
    /// What its `where` asks of others than its parameters.
    pub(crate) wheres: Vec<Where>,
    pub(crate) ty: Ty,
    /// The type's name as the source has it, for a report.
    pub(crate) label: String,
    pub(crate) of: Option<TraitRef>,
    /// True for one that a `#[derive(…)]` stands for.
    pub(crate) derived: bool,
    pub(crate) is_unsafe: bool,
    /// `type Name = T;`
    pub(crate) types: BTreeMap<String, TypeDef>,
}

/// `where Vec<T>: Tr`
#[derive(Clone, Debug)]
pub(crate) struct Where {
    pub(crate) ty: Ty,
    pub(crate) bounds: Vec<TraitRef>,
}

/// The trait an `impl` is of.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct TraitRef {
    /// As written, then as resolved.
    pub(crate) path: String,
    pub(crate) args: Vec<Ty>,
    pub(crate) id: TraitId,
}

impl TraitRef {
    /// What is not asked of a type parameter: that its types have a size.
    pub(crate) const UNSIZED: &str = "?Sized";
    /// Something that is asked of a type parameter and is no trait with its arguments.
    pub(crate) const OTHER: &str = "?";
    /// Something that is asked besides a trait which is there too: the `Out = u8` of a
    /// `Tr<Out = u8>`, or for which lifetimes it is.
    pub(crate) const OF_IT: &str = "?=";

    pub(crate) fn named(path: &str) -> TraitRef {
        TraitRef { path: path.to_string(), args: Vec::new(), id: TraitId::Unknown }
    }

    /// Whether it is certainly the trait whose method is run when a value is dropped.
    pub(crate) fn is_drop(&self) -> bool {
        matches!(&self.id, TraitId::External(p) if std_path(p) == Some("ops::Drop"))
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) enum TraitId {
    Local(usize),
    External(String),
    /// Not found, or not certainly.
    #[default]
    Unknown,
}

#[derive(Clone, Debug)]
pub(crate) struct AliasDef {
    pub(crate) scope: ScopeId,
    pub(crate) params: Vec<Generic>,
    pub(crate) ty: Ty,
}

#[derive(Clone, Debug)]
pub(crate) struct ConstDef {
    pub(crate) path: String,
    pub(crate) owner: Owner,
    pub(crate) scope: ScopeId,
    pub(crate) ty: Ty,
    pub(crate) sight: Sight,
    /// The expression it is set to.
    pub(crate) init: Option<String>,
}
