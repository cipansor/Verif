//! What a type is made of.
//!
//! A dump prints a type by name and says nothing about its fields, so the shape of a
//! struct or an enum comes from the source. This is the one place that turns a
//! printed type into a shape: building an input, typing a projection, deciding drop
//! glue and naming a field in a contract all ask here, so they cannot disagree about
//! which `Outer` a type is or what its second field holds.
//!
//! A name that fits two declarations, or none, is [`Shape::Opaque`]. Nothing is read
//! out of an opaque value.

use crate::mir::exec::callee::CalleeName;
use crate::mir::exec::destructor::{CLOSURE, is_function};
use crate::mir::exec::models::vector::is_module_of_vectors;
use crate::mir::exec::promised::Promised;
use crate::mir::exec::symbols::is_code;
use crate::mir::exec::value::Grant;
use crate::mir::link::{Bindings, Linked};
use crate::mir::parse::path::{
    can_stand_for, is_one_of_std, is_std_alias, std_path, tail, type_args, type_head,
};
use crate::mir::parse::{Int, Len, Proj, Real, Ty, split_top_level};
use crate::mir::spec::index::ImplOf;
use crate::mir::spec::krate::{
    self, By, Crate, Fields, Generic, ImplDef, Item, Repr, Rules, StructDef, TraitDef, TraitId,
    TraitRef,
};
use crate::mir::spec::names::{Res, Space};
use crate::mir::spec::specs::DERIVED;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// A named or positional field and its type.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Field {
    pub(crate) name: Option<String>,
    pub(crate) ty: Ty,
}

/// A struct or a tuple.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct RecordDef {
    pub(crate) name: String,
    /// What a generic type's parameters are.
    pub(crate) args: Vec<Ty>,
    pub(crate) fields: Vec<Field>,
}

impl RecordDef {
    /// The position of a field a contract names: `lo`, or `0` for a tuple component.
    pub(crate) fn position(&self, name: &str) -> Option<usize> {
        self.fields.iter().enumerate().position(|(i, f)| match &f.name {
            Some(n) => n == name,
            None => name.parse() == Ok(i),
        })
    }

    pub(crate) fn tuple(tys: Vec<Ty>) -> RecordDef {
        let fields = tys.into_iter().map(|ty| Field { name: None, ty }).collect();
        RecordDef { name: String::new(), args: Vec::new(), fields }
    }

    /// The type itself.
    pub(crate) fn ty(&self) -> Ty {
        match (self.name.is_empty(), self.fields.is_empty()) {
            (true, true) => Ty::Unit,
            (true, false) => Ty::Tuple(self.fields.iter().map(|f| f.ty.clone()).collect()),
            _ => applied(&self.name, &self.args),
        }
    }
}

/// `name<args>`
fn applied(name: &str, args: &[Ty]) -> Ty {
    let args: Vec<String> = args.iter().map(Ty::label).collect();
    Ty::Other(match args.is_empty() {
        true => name.to_string(),
        false => format!("{name}<{}>", args.join(", ")),
    })
}

/// One variant of an enum.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct VariantDef {
    pub(crate) name: String,
    pub(crate) discriminant: i128,
    pub(crate) payload: Rc<RecordDef>,
}

/// An enum. A value's tag is the *position* of its variant here, never the
/// discriminant: two enums can share a discriminant, and one enum's discriminants
/// can be negative or sparse, but positions are always `0..n`.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct EnumDef {
    pub(crate) name: String,
    pub(crate) args: Vec<Ty>,
    pub(crate) variants: Vec<VariantDef>,
}

impl EnumDef {
    pub(crate) fn position(&self, variant: &str) -> Option<u32> {
        self.variants.iter().position(|v| v.name == variant).map(|i| i as u32)
    }

    /// The width of a tag: enough bits for every position, and no more.
    pub(crate) fn tag_width(&self) -> u8 {
        let last = self.variants.len().saturating_sub(1) as u64;
        (64 - last.leading_zeros()).max(1) as u8
    }

    /// True when no variant carries a payload, so `as` can cast a value of it.
    pub(crate) fn is_fieldless(&self) -> bool {
        self.variants.iter().all(|v| v.payload.fields.is_empty())
    }

    /// Whether a byte says which of them it is.
    pub(crate) fn has_a_small_tag(&self) -> bool {
        let all = || self.variants.iter().map(|v| v.discriminant);
        all().all(|d| (0..256).contains(&d)) || all().all(|d| (-128..128).contains(&d))
    }

    pub(crate) fn payload_len(&self, variant: u32) -> usize {
        self.variants.get(variant as usize).map_or(0, |v| v.payload.fields.len())
    }

    /// True for an enum of the standard library, which a crate's own enum of the same
    /// name is not.
    pub(crate) fn is_std(&self) -> bool {
        self.name.starts_with("std::")
    }

    fn new(name: &str, args: &[Ty], variants: &[(&str, i128, Vec<Ty>)]) -> Rc<EnumDef> {
        let variants = variants
            .iter()
            .map(|(name, d, tys)| VariantDef {
                name: name.to_string(),
                discriminant: *d,
                payload: Rc::new(RecordDef::tuple(tys.clone())),
            })
            .collect();
        Rc::new(EnumDef { name: name.to_string(), args: args.to_vec(), variants })
    }

    pub(crate) fn ty(&self) -> Ty {
        applied(&self.name, &self.args)
    }

    pub(crate) fn option(some: Ty) -> Rc<EnumDef> {
        let variants = [("None", 0, vec![]), ("Some", 1, vec![some.clone()])];
        Self::new("std::option::Option", &[some], &variants)
    }

    pub(crate) fn result(ok: Ty, err: Ty) -> Rc<EnumDef> {
        let variants = [("Ok", 0, vec![ok.clone()]), ("Err", 1, vec![err.clone()])];
        Self::new("std::result::Result", &[ok, err], &variants)
    }

    pub(crate) fn ordering() -> Rc<EnumDef> {
        Self::new(
            "std::cmp::Ordering",
            &[],
            &[("Less", -1, vec![]), ("Equal", 0, vec![]), ("Greater", 1, vec![])],
        )
    }

    /// `sync::atomic::Ordering`
    fn memory_order() -> Rc<EnumDef> {
        let names = ["Relaxed", "Release", "Acquire", "AcqRel", "SeqCst"];
        let variants: Vec<_> = (0..).zip(names).map(|(i, name)| (name, i, vec![])).collect();
        Self::new("std::sync::atomic::Ordering", &[], &variants)
    }

    /// Where older compilers say that something is to be printed, as `{:>5}` does.
    fn alignment() -> Rc<EnumDef> {
        let names = ["Left", "Right", "Center", "Unknown"];
        let variants: Vec<_> = (0..).zip(names).map(|(i, name)| (name, i, vec![])).collect();
        Self::new("std::fmt::rt::Alignment", &[], &variants)
    }

    /// And how wide.
    fn count() -> Rc<EnumDef> {
        let n = vec![Ty::Usize];
        let variants = [("Is", 0, n.clone()), ("Param", 1, n), ("Implied", 2, vec![])];
        Self::new("std::fmt::rt::Count", &[], &variants)
    }

    /// What an `ops::Bound` is called here.
    pub(crate) const BOUND: &'static str = "std::ops::Bound";

    fn bound(of: Ty) -> Rc<EnumDef> {
        let held = vec![of.clone()];
        let variants =
            [("Included", 0, held.clone()), ("Excluded", 1, held), ("Unbounded", 2, vec![])];
        Self::new(Self::BOUND, &[of], &variants)
    }

    pub(crate) fn control_flow(brk: Ty, cont: Ty) -> Rc<EnumDef> {
        let variants = [("Continue", 0, vec![cont.clone()]), ("Break", 1, vec![brk.clone()])];
        Self::new("std::ops::ControlFlow", &[brk, cont], &variants)
    }
}

/// How one gets at what is in a cell behind a `&`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CellKind {
    /// A `Cell`: by a copy, or by putting another in its place.
    Plain,
    /// A `RefCell`, which counts who has borrowed what is in it.
    Counting,
    /// An atomic: another thread that has a `&` to it can write in it at any time.
    Atomic,
    /// An `UnsafeCell`: by a raw pointer only.
    Raw,
}

/// A `Cell<T>`, a `RefCell<T>`, an `UnsafeCell<T>` or an atomic.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct CellOf {
    pub(crate) kind: CellKind,
    pub(crate) of: Ty,
}

impl CellOf {
    pub(crate) fn counts(&self) -> bool {
        self.kind == CellKind::Counting
    }

    pub(crate) fn is_atomic(&self) -> bool {
        self.kind == CellKind::Atomic
    }

    /// Whether `get` gives a copy of what is in it.
    pub(crate) fn gives_copies(&self) -> bool {
        self.kind == CellKind::Plain
    }

    /// Whether all that can be in it is one value, which nobody else can write in while the
    /// function runs unless it is told to.
    pub(crate) fn is_plain(&self) -> bool {
        matches!(self.kind, CellKind::Plain | CellKind::Raw)
    }

    /// The type of all that is in it.
    pub(crate) fn content(&self) -> Ty {
        match self.counts() {
            true => Ty::Tuple(vec![Ty::parse("isize"), self.of.clone()]),
            false => self.of.clone(),
        }
    }
}

/// What a type is, as far as a value of it can be modelled.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Shape {
    Int(Int),
    Float(Real),
    Bool,
    Record(Rc<RecordDef>),
    Enum(Rc<EnumDef>),
    Array(Ty, Len),
    Slice(Ty),
    Str,
    Vec(Ty),
    String,
    Box(Ty),
    /// `slice::Iter<T>` or `slice::IterMut<T>`.
    Iter {
        elem: Ty,
        mutable: bool,
    },
    /// `str::Chars`.
    Chars,
    /// `&T`, `&mut T` or a raw pointer.
    Pointer {
        to: Ty,
        mutable: bool,
        raw: bool,
    },
    /// Not a type this tool can look inside, with the name to report.
    Opaque(String),
}

/// The types a crate declares, and the shapes they give.
pub(crate) struct Layouts<'a> {
    pub(super) krate: &'a Crate,
    memo: RefCell<BTreeMap<String, Shape>>,
    /// Whether a struct with an invariant can be in a type, for those that were asked for: one
    /// with any, or one with an invariant that the function owes.
    with: RefCell<BTreeMap<(bool, String), bool>>,
    /// Whether a value of a type can have another one of that type in it.
    nested: RefCell<BTreeMap<String, bool>>,
    /// Which types a cell is in, or behind a reference in them.
    reach: RefCell<BTreeMap<String, bool>>,
    /// Which types have something in them that only a name is known of, or behind a reference.
    unseen: RefCell<BTreeMap<String, bool>>,
    /// The same of [`Self::leads_to_code`].
    runs: RefCell<BTreeMap<String, bool>>,
    /// The one struct whose invariant counts, where not all do.
    pub(crate) only: Option<usize>,
    /// Whether the function is only asked whether it keeps a guess. What is written is for the
    /// others to show then.
    pub(crate) guesses: bool,
    /// Whether a parameter of a type of the crate can be left out.
    has_defaults: bool,
    /// The bodies of the crate, where they are at hand.
    pub(super) code: Option<&'a Linked<'a>>,
    /// Whether a `MaybeUninit` was seen by now.
    uninit: Cell<bool>,
    /// What the caller of the function under check has to see to.
    pub(crate) promised: Promised,
}

/// The library's struct whose order is the other way round.
pub(crate) const REVERSE: &str = "std::cmp::Reverse";
/// What `iter::from_fn` makes: the function, which gives the next item each time it is called.
pub(crate) const FROM_FN: &str = "std::iter::FromFn";
/// The library's types that rustc prints without a path.
const PRELUDE: [&str; 5] = ["Box", "Option", "Result", "String", "Vec"];

/// The traits of other crates that a `#[derive]` with their names is known to be about, and none
/// of which is about the bytes of a value.
const HARMLESS: [&str; 24] = [
    "Serialize",
    "Deserialize",
    "Error",
    "Display",
    "From",
    "Into",
    "TryFrom",
    "TryInto",
    "FromStr",
    "AsRef",
    "AsMut",
    "Deref",
    "DerefMut",
    "Index",
    "IndexMut",
    "IntoIterator",
    "Constructor",
    "Builder",
    "Arbitrary",
    "Parser",
    "Args",
    "Subcommand",
    "ValueEnum",
    "Zeroize",
];

/// How deep one type's associated types may lead to another's.
const MAX_PROJECTIONS: usize = 8;

impl<'a> Layouts<'a> {
    pub(crate) fn new(krate: &'a Crate) -> Layouts<'a> {
        let structs = krate.structs.iter().flat_map(|s| &s.params);
        let mut params = structs.chain(krate.enums.iter().flat_map(|e| &e.params));
        let has_defaults = params.any(|p| p.default.is_some());
        let promised = Promised::default();
        Layouts {
            krate,
            memo: RefCell::default(),
            with: RefCell::default(),
            nested: RefCell::default(),
            reach: RefCell::default(),
            unseen: RefCell::default(),
            runs: RefCell::default(),
            only: None,
            guesses: false,
            has_defaults,
            code: None,
            uninit: Cell::new(false),
            promised,
        }
    }

    /// The declaration that a path names.
    fn declared(&self, path: &str) -> Result<Option<(&'a str, Item)>, ()> {
        self.krate.type_named(path)
    }

    /// True when the crate declares a type `path` could name.
    pub(crate) fn declares(&self, path: &str) -> bool {
        !matches!(self.declared(path), Ok(None))
    }

    /// Whether a path certainly names a type that the crate declares.
    pub(super) fn is_declared(&self, path: &str) -> bool {
        matches!(self.declared(path), Ok(Some(_)))
    }

    /// Whether the crate declares a `union` at all.
    pub(crate) fn has_unions(&self) -> bool {
        !self.krate.unions.is_empty()
    }

    /// Whether a pointer to a type is certainly an address and nothing else.
    pub(crate) fn is_thin(&self, to: &Ty) -> bool {
        match self.shape(to) {
            Shape::Slice(_) | Shape::Str => false,
            Shape::Opaque(_) => self.cell(to).is_some_and(|cell| self.is_thin(&cell.of)),
            Shape::Record(def) if def.has_counts() => self.is_thin(&def.args[0]),
            _ => true,
        }
    }

    /// Whether a type is a `union` of the crate, or could be one.
    pub(crate) fn is_union(&self, ty: &Ty) -> bool {
        let Ty::Other(name) = ty else { return false };
        self.has_unions()
            && self.krate.types_ending(type_head(name)).any(|(_, i)| matches!(i, Item::Union(_)))
            && !matches!(
                self.declared(type_head(name)),
                Ok(Some((_, Item::Struct(_) | Item::Enum(_))))
            )
    }

    /// Whether a type parameter of this name could be taken for a type.
    ///
    /// The dump prints the parameter of `fn f<Item>()` and the `Item` that the crate declares in
    /// one way, so what is said of `Item` in that body can be about either. The library's types
    /// that are known without a path are no different.
    pub(crate) fn is_ambiguous(&self, param: &str) -> bool {
        let ty = Ty::parse(param);
        self.declares(param)
            || !matches!(self.shape(&ty), Shape::Opaque(_))
            || self.size(&ty).is_some()
    }

    /// What is said of how a type is laid out. `None` for one that the crate does not declare.
    pub(crate) fn repr(&self, def: &str) -> Option<Repr> {
        match self.declared(def) {
            Ok(Some((_, Item::Struct(i)))) => Some(self.krate.structs[i].repr),
            Ok(Some((_, Item::Enum(i)))) => Some(self.krate.enums[i].repr),
            _ => None,
        }
    }

    /// What the address of a field of a struct is a multiple of at most, when it is packed.
    pub(crate) fn packing(&self, def: &str) -> Option<u64> {
        self.repr(def)?.packed
    }

    /// What an atomic holds: a `usize` for `AtomicUsize`, which newer libraries call
    /// `Atomic<usize>`.
    pub(crate) fn atomic(&self, ty: &Ty) -> Option<Ty> {
        let Ty::Other(name) = ty else { return None };
        let head = type_head(name);
        let path = std_path(head).unwrap_or(head);
        let own = path.strip_prefix("sync::atomic::").unwrap_or(path);
        if own.contains("::") || !matches!(self.declared(head), Ok(None)) {
            return None;
        }
        match (own.strip_prefix("Atomic")?, type_args(name).as_slice()) {
            ("", [of]) => Some(of.clone()),
            ("Bool", []) => Some(Ty::Bool),
            ("Ptr", [of]) => Some(Ty::Ptr { to: Box::new(of.clone()), mutable: true }),
            (of, []) => {
                let of = Ty::parse(&of.to_lowercase());
                Int::of(&of).map(|_| of)
            }
            _ => None,
        }
    }

    /// What is in a `NonZero` of the library: a `u32` for a `NonZero<u32>`, and for a
    /// `NonZeroU32`, which is another name of it.
    fn non_zero(&self, ty: &Ty) -> Option<Ty> {
        let Ty::Other(name) = ty else { return None };
        let head = type_head(name);
        if !matches!(self.declared(head), Ok(None)) {
            return None;
        }
        let path = std_path(head).unwrap_or(head);
        match (path, type_args(name).as_slice()) {
            ("num::NonZero" | "NonZero", [of]) => Some(of.clone()),
            (path, []) => old_non_zero(path),
            _ => None,
        }
    }

    /// What a `Cell`, a `RefCell`, an `UnsafeCell` or an atomic of the library is of.
    pub(crate) fn cell(&self, ty: &Ty) -> Option<CellOf> {
        if let Some(of) = self.atomic(ty) {
            return Some(CellOf { kind: CellKind::Atomic, of });
        }
        let (kind, of) = match self.in_cell(ty)? {
            ("Cell", of) => (CellKind::Plain, of),
            ("RefCell", of) => (CellKind::Counting, of),
            ("UnsafeCell", of) => (CellKind::Raw, of),
            _ => return None,
        };
        Some(CellOf { kind, of })
    }

    /// What an `Rc`, an `Arc` or a `Weak` of the library is of.
    pub(crate) fn counted(&self, ty: &Ty) -> Option<Counted> {
        let Ty::Other(name) = ty else { return None };
        let head = type_head(name);
        let path = std_path(head).unwrap_or(head);
        let (atomic, weak) = match path {
            "Rc" | "rc::Rc" => (false, false),
            "Arc" | "sync::Arc" => (true, false),
            "rc::Weak" => (false, true),
            "sync::Weak" => (true, true),
            _ => return None,
        };
        let [of] = &type_args(name)[..] else { return None };
        let of = Counted { atomic, weak, of: of.clone() };
        (!self.declares(head)).then_some(of)
    }

    /// Whether a type is `RefMut<'_, T>` or `Ref<'_, T>`, and what `T` is.
    pub(crate) fn guard(&self, ty: &Ty) -> Option<(bool, Ty)> {
        match self.in_cell(ty)? {
            ("Ref", of) => Some((false, of)),
            ("RefMut", of) => Some((true, of)),
            _ => None,
        }
    }

    /// The name and the argument of a type of `std::cell`. The dump leaves the module out when
    /// nothing shares the name.
    fn in_cell<'t>(&self, ty: &'t Ty) -> Option<(&'t str, Ty)> {
        let Ty::Other(name) = ty else { return None };
        let head = type_head(name);
        let path = std_path(head).map_or(Some(head), |path| path.strip_prefix("cell::"))?;
        let of = match type_args(name).as_slice() {
            [of] if !path.contains("::") && !self.declares(head) => of.clone(),
            _ => return None,
        };
        Some((path, of))
    }

    /// Whether there is a cell in a value of a type, and not only behind a pointer in it.
    pub(crate) fn has_a_cell(&self, ty: &Ty) -> bool {
        let is_none = |s: &Shape| match s {
            Shape::Opaque(name) => self.cell(&Ty::Other(name.clone())).is_none(),
            _ => true,
        };
        !self.holds_only(ty, &mut BTreeSet::new(), &is_none)
    }

    /// Whether a value of one of two types can be the other, or a part of it that somebody can
    /// have a `&Cell` of: an element of an array.
    pub(crate) fn may_overlap(&self, a: &Ty, b: &Ty) -> bool {
        let (a, b) = (self.normal(a), self.normal(b));
        let has = |all: &Ty, part: &Ty| {
            let mut all = all;
            loop {
                if self.may_be(all, part) {
                    return true;
                }
                let (Ty::Array(of, _) | Ty::Slice(of)) = all else { return false };
                all = of;
            }
        };
        has(&a, &b) || has(&b, &a)
    }

    /// The same as [`Self::has_a_cell`], or behind the references in it.
    pub(crate) fn reaches_a_cell(&self, ty: &Ty) -> bool {
        let label = ty_label(ty);
        if let Some(known) = self.reach.borrow().get(&label) {
            return *known;
        }
        let is_cell = |s: &Shape| match s {
            Shape::Opaque(name) => self.cell(&Ty::Other(name.clone())).is_some(),
            _ => false,
        };
        let reaches = self.reaches(ty, &is_cell);
        self.reach.borrow_mut().insert(label, reaches);
        reaches
    }

    /// Whether there is such a shape in a type, or in what its pointers lead to.
    fn reaches(&self, ty: &Ty, is_it: &dyn Fn(&Shape) -> bool) -> bool {
        let left = RefCell::new(vec![ty.clone()]);
        let mut seen = BTreeSet::new();
        let is_none = |s: &Shape| {
            if let Shape::Pointer { to, .. } = s {
                left.borrow_mut().push(to.clone());
            }
            !is_it(s)
        };
        loop {
            let Some(ty) = left.borrow_mut().pop() else { return false };
            if !self.holds_only(&ty, &mut seen, &is_none) {
                return true;
            }
        }
    }

    /// Whether a value of a type has a function in it, or something that is only known as a
    /// `dyn Tr`, or leads to one.
    pub(crate) fn leads_to_code(&self, ty: &Ty) -> bool {
        let label = ty_label(ty);
        if let Some(known) = self.runs.borrow().get(&label) {
            return *known;
        }
        let is_code = |s: &Shape| matches!(s, Shape::Opaque(name) if is_code(name) || name.starts_with(CLOSURE));
        let leads = self.reaches(ty, &is_code);
        self.runs.borrow_mut().insert(label, leads);
        leads
    }

    /// The same, or whether it has something of which only a name is known, as a type parameter,
    /// so that it can be code or have some.
    pub(crate) fn may_lead_to_code(&self, ty: &Ty) -> bool {
        let label = ty_label(ty);
        if let Some(known) = self.unseen.borrow().get(&label) {
            return *known;
        }
        // One in a cell can have a cell of the same type in it.
        let (mut left, mut seen) = (vec![ty.clone()], BTreeSet::new());
        let mut leads = false;
        while let Some(ty) = left.pop().filter(|_| !leads) {
            if !seen.insert(ty_label(&ty)) {
                continue;
            }
            let in_cells = RefCell::new(Vec::new());
            leads = self.reaches(&ty, &|s| match s {
                Shape::Opaque(name) => match self.cell(&Ty::Other(name.clone())) {
                    Some(cell) => {
                        in_cells.borrow_mut().push(cell.of);
                        false
                    }
                    None => true,
                },
                _ => false,
            });
            left.append(&mut in_cells.borrow_mut());
        }
        self.unseen.borrow_mut().insert(label, leads);
        leads
    }

    /// Whether what a value of a type leads to can have a cell in it.
    pub(crate) fn may_lead_to_a_cell(&self, ty: &Ty) -> bool {
        let has_none =
            |s: &Shape| !matches!(s, Shape::Opaque(_) | Shape::Pointer { .. } | Shape::Iter { .. });
        !self.holds_only(ty, &mut BTreeSet::new(), &has_none)
    }

    /// Whether a value of a type stays as it is as long as there are only `&` to it, atomics
    /// aside.
    pub(crate) fn is_fixed(&self, ty: &Ty) -> bool {
        self.is_fixed_at(ty, 0)
    }

    fn is_fixed_at(&self, ty: &Ty, depth: usize) -> bool {
        let is = |ty: &Ty| depth < MAX_PROJECTIONS && self.is_fixed_at(ty, depth + 1);
        match self.shape(ty) {
            _ if self.atomic(ty).is_some() => true,
            Shape::Int(_) | Shape::Float(_) | Shape::Bool | Shape::Str | Shape::String => true,
            Shape::Array(of, _) | Shape::Slice(of) | Shape::Vec(of) | Shape::Box(of) => is(&of),
            Shape::Pointer { to, raw, .. } => !raw && is(&to),
            Shape::Record(def) => def.fields.iter().all(|f| is(&f.ty)),
            Shape::Enum(def) => {
                def.variants.iter().flat_map(|v| &v.payload.fields).all(|f| is(&f.ty))
            }
            Shape::Iter { .. } | Shape::Chars | Shape::Opaque(_) => false,
        }
    }

    /// Whether a type has no value, as `Infallible` and what has one in it.
    pub(crate) fn has_no_value(&self, ty: &Ty) -> bool {
        self.has_no_value_at(ty, 0)
    }

    fn has_no_value_at(&self, ty: &Ty, depth: usize) -> bool {
        let none = |ty: &Ty| depth < MAX_PROJECTIONS && self.has_no_value_at(ty, depth + 1);
        match self.shape(ty) {
            // What is in a `MaybeUninit` need not be there.
            _ if self.wrapped(ty).is_some() => false,
            Shape::Record(def) => def.fields.iter().any(|f| none(&f.ty)),
            // It leads to a value, or it is none itself.
            Shape::Pointer { to, raw: false, .. } | Shape::Box(to) => none(&to),
            Shape::Enum(def) => {
                def.variants.iter().all(|v| v.payload.fields.iter().any(|f| none(&f.ty)))
            }
            Shape::Opaque(_) => match ty {
                Ty::Never => true,
                Ty::Other(name) => {
                    let known = matches!(std_path(name), Some("convert::Infallible"));
                    (known || name == "Infallible") && !self.declares(name)
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// What a raw pointer to a value of this type allows when it was made of a `&`.
    pub(crate) fn behind_shared(&self, ty: &Ty) -> Grant {
        self.behind_shared_at(ty, 0)
    }

    fn behind_shared_at(&self, ty: &Ty, depth: usize) -> Grant {
        // Each byte of an atomic can be written, and in a struct those of its other fields not.
        let all = |tys: Vec<&Ty>| match depth < MAX_PROJECTIONS {
            true if tys.iter().all(|ty| self.behind_shared_at(ty, depth + 1) == Grant::Read) => {
                Grant::Read
            }
            _ => Grant::Unsure,
        };
        match self.shape(ty) {
            _ if self.atomic(ty).is_some() => Grant::Write,
            Shape::Array(of, _) | Shape::Slice(of) if depth < MAX_PROJECTIONS => {
                self.behind_shared_at(&of, depth + 1)
            }
            Shape::Record(def) => all(def.fields.iter().map(|f| &f.ty).collect()),
            Shape::Enum(def) => {
                all(def.variants.iter().flat_map(|v| &v.payload.fields).map(|f| &f.ty).collect())
            }
            Shape::Array(..) | Shape::Slice(_) | Shape::Iter { .. } | Shape::Opaque(_) => {
                Grant::Unsure
            }
            // What is behind these has a place of its own.
            _ => Grant::Read,
        }
    }

    /// Whether a printed path is of one type only: one that the crate declares, or one that is
    /// known to be the library's.
    pub(crate) fn is_one_declared(&self, path: &str) -> bool {
        match self.declared(path) {
            Ok(Some(_)) => true,
            Ok(None) => std_path(path).is_some() || PRELUDE.contains(&path),
            Err(()) => false,
        }
    }

    /// Whether a printed path is of one trait only.
    pub(crate) fn is_one_trait(&self, path: &str) -> bool {
        let own = |t: &TraitDef| self.krate.prints(&t.path, path);
        let alike = self.krate.traits_ending(path).iter().map(|&t| &self.krate.traits[t]);
        match alike.filter(|t| own(t)).count() {
            0 => std_path(path).is_some(),
            n => n == 1,
        }
    }

    /// Whether a path in a contract names the type that is called `def` here.
    pub(crate) fn names(&self, path: &str, def: &str) -> bool {
        match self.declared(path) {
            Ok(Some((full, _))) => full == def,
            Ok(None) => def.starts_with("std::") && tail(path) == tail(def),
            Err(()) => false,
        }
    }

    /// The shape of a type as the dump prints it.
    pub(crate) fn shape(&self, ty: &Ty) -> Shape {
        if let Some(int) = Int::of(ty) {
            return Shape::Int(int);
        }
        if let Some(real) = Real::of(ty) {
            return Shape::Float(real);
        }
        match ty {
            Ty::Bool => Shape::Bool,
            Ty::Unit => Shape::Record(Rc::new(RecordDef::tuple(Vec::new()))),
            Ty::Tuple(ts) => Shape::Record(Rc::new(RecordDef::tuple(ts.clone()))),
            Ty::Array(elem, n) => Shape::Array((**elem).clone(), Len::Is(*n)),
            Ty::Slice(elem) => Shape::Slice((**elem).clone()),
            Ty::Ref { to, mutable } => {
                Shape::Pointer { to: (**to).clone(), mutable: *mutable, raw: false }
            }
            Ty::Ptr { to, .. } => Shape::Pointer { to: (**to).clone(), mutable: true, raw: true },
            Ty::Other(name) => {
                if let Some(s) = self.memo.borrow().get(name) {
                    return s.clone();
                }
                let shape = self.named(name);
                self.memo.borrow_mut().insert(name.clone(), shape.clone());
                shape
            }
            other => Shape::Opaque(ty_label(other)),
        }
    }

    /// The size and the alignment of a type, for one that Rust fixes them of.
    pub(crate) fn size(&self, ty: &Ty) -> Option<(u64, u64)> {
        if let Ty::U128 | Ty::I128 = ty {
            return Some((16, 16));
        }
        if let Some(held) = self.wrapped(ty) {
            return self.size(&held);
        }
        match self.shape(ty) {
            // On some machines with the high byte first it is aligned as half of it is.
            Shape::Int(int) if int.width() > 64 && cfg!(target_endian = "big") => None,
            Shape::Int(int) => Some(u64::from(int.width() / 8)).map(|n| (n, n)),
            Shape::Float(real) => Some(u64::from(real.width() / 8)).map(|n| (n, n)),
            Shape::Bool => Some((1, 1)),
            Shape::Record(def)
                if (def.name.is_empty() || def.is_std()) && def.fields.is_empty() =>
            {
                Some((0, 1))
            }
            Shape::Array(elem, Len::Is(n)) => {
                let (size, align) = self.size(&elem)?;
                Some((size.checked_mul(n)?, align))
            }
            Shape::Pointer { to, .. } | Shape::Box(to) => self.size_of_a_pointer_to(&to),
            Shape::Record(def) if def.is_non_zero() => self.size(&def.fields[0].ty),
            // It is aligned as a whole, and not as its halves are.
            Shape::Record(def) if def.is_wide_vector() => Some((32, 32)),
            Shape::Record(def) if def.is_shared() => self.size(&def.fields[0].ty),
            Shape::Record(def) => self.size_in_order(&def, self.repr(&def.name)?),
            Shape::Enum(def) if def.is_fieldless() => match self.repr(&def.name)? {
                Repr { rules: Rules::Tag(int), align: None, .. } => {
                    Some(u64::from(int.width() / 8)).map(|n| (n, n))
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn size_of_a_pointer_to(&self, to: &Ty) -> Option<(u64, u64)> {
        match self.shape(to) {
            Shape::Slice(_) | Shape::Str => Some((16, 8)),
            // It may be a `dyn Trait`.
            Shape::Opaque(_) => self.size_of_a_pointer_to(&self.cell(to)?.of),
            Shape::Record(def) if def.has_counts() => self.size_of_a_pointer_to(&def.args[0]),
            _ => Some((8, 8)),
        }
    }

    /// How far a field is from where its struct begins, as `repr(C)` has it.
    pub(crate) fn offset(&self, def: &RecordDef, field: u32) -> Option<u64> {
        let repr = self.repr(&def.name)?;
        if !matches!(repr.rules, Rules::C | Rules::Transparent) {
            return None;
        }
        let mut end = 0u64;
        for (k, f) in (0..).zip(&def.fields) {
            let (size, align) = self.size(&f.ty)?;
            let at = end.checked_next_multiple_of(align.min(repr.packed.unwrap_or(align)))?;
            if k == field {
                return Some(at);
            }
            end = at.checked_add(size)?;
        }
        None
    }

    /// The size and the alignment of a struct whose fields are where the source has them: one
    /// after another, each at the next address that its type can be at.
    fn size_in_order(&self, def: &RecordDef, repr: Repr) -> Option<(u64, u64)> {
        if !repr.in_order() {
            return None;
        }
        let (mut end, mut most) = (0u64, repr.align.unwrap_or(1));
        for f in &def.fields {
            let (size, align) = self.size(&f.ty)?;
            let align = align.min(repr.packed.unwrap_or(align));
            end = end.checked_next_multiple_of(align)?.checked_add(size)?;
            most = most.max(align);
        }
        Some((end.checked_next_multiple_of(most)?, most))
    }

    /// The type of a part of a value, or `None` when its parts are not known. `variant` is the
    /// one that the step before went into.
    pub(crate) fn part_ty(
        &self,
        ty: &Ty,
        step: &Proj,
        variant: &mut Option<Rc<RecordDef>>,
    ) -> Option<Ty> {
        if let (Proj::Field(_), Some(held)) = (step, self.unwrapped(ty)) {
            return Some(held);
        }
        Some(match (step, self.shape(ty)) {
            (Proj::Downcast(name), Shape::Enum(def)) => {
                *variant = Some(def.variants.get(def.position(name)? as usize)?.payload.clone());
                ty.clone()
            }
            (Proj::Field(i), shape) => {
                let fields: Rc<RecordDef> = match (variant.take(), shape) {
                    (Some(payload), _) => payload,
                    (None, Shape::Record(def)) => def,
                    _ => return None,
                };
                fields.fields.get(*i as usize)?.ty.clone()
            }
            (Proj::Deref, Shape::Pointer { to, .. } | Shape::Box(to)) => to,
            (
                Proj::Index(_) | Proj::ConstIndex { .. },
                Shape::Array(elem, _) | Shape::Slice(elem),
            ) => elem,
            (Proj::Subslice { .. }, Shape::Array(elem, _) | Shape::Slice(elem)) => {
                Ty::Slice(Box::new(elem))
            }
            _ => return None,
        })
    }

    /// The array in the `MaybeUninit` that `vec![..]` writes its elements to.
    ///
    /// How many private types there are around the array depends on the compiler. An array
    /// has no fields, so each of them is a wrapper and stands for the array itself.
    pub(crate) fn unwrapped(&self, ty: &Ty) -> Option<Ty> {
        let held = match ty {
            Ty::Array(..) => return Some(ty.clone()),
            Ty::Other(name) if !self.declares(type_head(name)) => {
                let std = std_path(type_head(name)) == Some("mem::MaybeUninit");
                type_args(name).into_iter().next().filter(|_| std)?
            }
            _ => return None,
        };
        matches!(held, Ty::Array(..)).then_some(held)
    }

    /// What is in one of the library's wrappers that have the same bytes as what is in them.
    /// A vector of x86 is 128 bits, and any of them are one.
    pub(crate) fn wrapped(&self, ty: &Ty) -> Option<Ty> {
        const SAME: [&str; 3] = ["MaybeUninit", "ManuallyDrop", "MaybeDangling"];
        let Ty::Other(name) = ty else { return None };
        if self.vector_bits(name) == Some(128) {
            return Some(Int::U128.ty());
        }
        self.is_library(name, "mem", &SAME).then(|| type_args(name).into_iter().next())?
    }

    /// Whether what is in a value of this type stays when that is dropped.
    pub(crate) fn is_never_dropped(&self, ty: &Ty) -> bool {
        const KEEP: [&str; 2] = ["MaybeUninit", "ManuallyDrop"];
        matches!(ty, Ty::Other(name) if self.is_library(name, "mem", &KEEP))
    }

    /// How many bits there are in a type that is a vector of x86. What an `__m128` or an
    /// `__m128d` stands for is only looked at as bits.
    fn vector_bits(&self, name: &str) -> Option<u32> {
        let of = name.strip_suffix(['i', 'd']).unwrap_or(name);
        let (module, bits) = match of.strip_suffix("__m128") {
            Some(module) => (module, 128),
            None => (of.strip_suffix("__m256")?, 256),
        };
        let is = is_module_of_vectors(module.trim_end_matches("::")) && !self.declares(name);
        is.then_some(bits)
    }

    /// Whether a type says that nothing may have been written.
    pub(crate) fn is_uninit(&self, ty: &Ty) -> bool {
        let is = matches!(ty, Ty::Other(name) if self.is_library(name, "mem", &["MaybeUninit"]));
        self.uninit.set(self.uninit.get() || is);
        is
    }

    /// The `MaybeUninit` of a type.
    pub(crate) fn uninit_of(&self, ty: &Ty) -> Ty {
        self.uninit.set(true);
        Ty::Other(format!("std::mem::MaybeUninit<{}>", ty_label(ty)))
    }

    /// Whether the program was seen to have something that need not have been written.
    pub(crate) fn has_uninit(&self) -> bool {
        self.uninit.get()
    }

    /// Whether a type is that of what `format_args!` makes, which runs what its parts have for that.
    pub(crate) fn is_arguments(&self, name: &str) -> bool {
        self.is_library(name, "fmt", &["Arguments"])
    }

    /// Whether a type of the library has no reference in it that somebody else put there: a
    /// `Formatter` only has one to where it writes.
    pub(crate) fn takes_no_reference(&self, name: &str) -> bool {
        let known: [(&str, &[&str]); 11] = [
            ("fmt", &["Formatter", "Error"]),
            ("num", &["ParseIntError", "ParseFloatError", "TryFromIntError", "IntErrorKind"]),
            ("str", &["Utf8Error", "ParseBoolError"]),
            ("string", &["FromUtf8Error", "FromUtf16Error"]),
            ("char", &["ParseCharError", "CharTryFromError", "TryFromCharError"]),
            ("alloc", &["Layout", "LayoutError"]),
            ("time", &["Duration", "Instant", "SystemTime", "SystemTimeError"]),
            ("array", &["TryFromSliceError"]),
            ("cell", &["BorrowError", "BorrowMutError"]),
            ("collections", &["TryReserveError"]),
            ("any", &["TypeId"]),
        ];
        known.iter().any(|(module, all)| self.is_library(name, module, all))
    }

    /// Whether a printed type is one of these in a module of the library.
    fn is_library(&self, name: &str, module: &str, all: &[&str]) -> bool {
        let head = type_head(name);
        let path = std_path(head);
        let last = match path.unwrap_or(head).split_once("::") {
            Some((m, last)) if m == module && path.is_some() => last,
            Some(_) => return false,
            None => head,
        };
        all.contains(&last) && !self.declares(head)
    }

    /// A type without what the library wraps around it that has the same bytes.
    pub(crate) fn bare(&self, ty: &Ty) -> Ty {
        let mut ty = ty.clone();
        while let Some(inner) = self.wrapped(&ty) {
            ty = inner;
        }
        if self.has_defaults { self.as_printed(&ty) } else { ty }
    }

    /// A type as rustc prints it. In a function that is generic one can have more arguments,
    /// once those of a call are in the place of its parameters.
    fn as_printed(&self, ty: &Ty) -> Ty {
        let one = |t: &Ty| Box::new(self.as_printed(t));
        match ty {
            Ty::Ref { to, mutable } => Ty::Ref { to: one(to), mutable: *mutable },
            Ty::Ptr { to, mutable } => Ty::Ptr { to: one(to), mutable: *mutable },
            Ty::Slice(of) => Ty::Slice(one(of)),
            Ty::Array(of, n) => Ty::Array(one(of), *n),
            Ty::Tuple(all) => Ty::Tuple(all.iter().map(|t| self.as_printed(t)).collect()),
            Ty::Other(name) if name.ends_with('>') && !name.starts_with('<') => {
                let (head, all) = (type_head(name), type_args(name));
                let mut args: Vec<Ty> = all.iter().map(|t| self.as_printed(t)).collect();
                if let Ok(Some((_, item))) = self.declared(head) {
                    args = Generic::as_printed(self.krate.params_of(item), args);
                }
                match args.iter().map(ty_label).collect::<Vec<_>>().join(", ") {
                    _ if args == all => ty.clone(),
                    args if args.is_empty() => Ty::Other(head.to_string()),
                    args => Ty::Other(format!("{head}<{args}>")),
                }
            }
            _ => ty.clone(),
        }
    }

    /// Whether there has to be a value somewhere in the second of two types, where nothing may
    /// have been written in the first.
    pub(crate) fn drops_uninit(&self, from: &Ty, to: &Ty) -> bool {
        if self.is_uninit(from) != self.is_uninit(to) {
            return self.is_uninit(from);
        }
        match (self.bare(from), self.bare(to)) {
            (
                Ty::Ref { to: x, .. } | Ty::Ptr { to: x, .. } | Ty::Slice(x) | Ty::Array(x, _),
                Ty::Ref { to: y, .. } | Ty::Ptr { to: y, .. } | Ty::Slice(y) | Ty::Array(y, _),
            ) => self.drops_uninit(&x, &y),
            (x, y) => x != y && ty_label(&x).contains("MaybeUninit"),
        }
    }

    /// Whether the values of two types have the same bytes, by what the library promises of
    /// its wrappers: `&mut [MaybeUninit<T>]` is as good as `&mut [T]`.
    pub(crate) fn alike(&self, a: &Ty, b: &Ty) -> bool {
        match (&self.bare(a), &self.bare(b)) {
            (Ty::Ref { to: x, .. }, Ty::Ref { to: y, .. }) => self.alike(x, y),
            (Ty::Ptr { to: x, .. }, Ty::Ptr { to: y, .. }) => self.alike(x, y),
            (Ty::Slice(x), Ty::Slice(y)) => self.alike(x, y),
            (Ty::Array(x, n), Ty::Array(y, m)) => n == m && self.alike(x, y),
            (x, y) => self.is_one(x, y),
        }
    }

    /// Whether two types are certainly one. The dump prints `Option<T>` for what a field of the
    /// source is, by its whole path.
    pub(crate) fn is_one(&self, a: &Ty, b: &Ty) -> bool {
        a == b || self.unify(a, &[], b, &mut Bindings::new(), Want::Certain)
    }

    /// Whether a pointer to this type is certainly nothing but an address.
    pub(crate) fn is_sized(&self, ty: &Ty) -> bool {
        match self.shape(ty) {
            Shape::Slice(_) | Shape::Str => false,
            // A parameter can be `?Sized`, and a `dyn Trait` is no type of a known size.
            Shape::Opaque(name) => std_path(type_head(&name)).is_some(),
            // Only its last field can be of a type without a size.
            Shape::Record(def) => def.fields.last().is_none_or(|f| self.is_sized(&f.ty)),
            _ => true,
        }
    }

    /// How many bytes a value of this type takes at least.
    pub(crate) fn least_size(&self, ty: &Ty) -> u64 {
        self.at_least(ty).0
    }

    /// The least that the size and the alignment of a type can be. Where the compiler puts the
    /// fields is up to it, but there is room for each, and each is where its type asks for.
    fn at_least(&self, ty: &Ty) -> (u64, u64) {
        if let Some(known) = self.size(ty) {
            return known;
        }
        let all = |fields: &[Field], repr: Repr| {
            let (mut size, mut align) = (0u64, repr.align.unwrap_or(1));
            for f in fields {
                let (n, a) = self.at_least(&f.ty);
                size = size.saturating_add(n);
                align = align.max(a.min(repr.packed.unwrap_or(a)));
            }
            (size, align)
        };
        let (size, align) = match self.shape(ty) {
            Shape::Record(def) => all(&def.fields, self.repr(&def.name).unwrap_or_default()),
            Shape::Enum(def) => {
                let repr = self.repr(&def.name).unwrap_or_default();
                let tag = u64::from(def.is_fieldless() && def.variants.len() > 1);
                let each = def.variants.iter().map(|v| all(&v.payload.fields, repr));
                each.fold((tag, 1), |(n, a), (m, b)| (n.max(m), a.max(b)))
            }
            Shape::Array(elem, n) => {
                let (size, align) = self.at_least(&elem);
                match n {
                    Len::Is(n) => (size.saturating_mul(n), align),
                    Len::Param(_) => (0, align),
                }
            }
            // To what has a size, or with one word more.
            Shape::Pointer { .. } | Shape::Box(_) => (8, 8),
            // A pointer, a length and a capacity.
            Shape::Vec(_) | Shape::String => (24, 8),
            Shape::Slice(_) | Shape::Str | Shape::Opaque(_) => (0, 1),
            Shape::Int(_) | Shape::Float(_) | Shape::Bool => (1, 1),
            Shape::Iter { .. } | Shape::Chars => (1, 1),
        };
        (size.checked_next_multiple_of(align).unwrap_or(size), align)
    }

    /// What the address of a value of this type is a multiple of.
    pub(crate) fn alignment(&self, ty: &Ty) -> Aligned {
        if let Some((_, align)) = self.size(ty) {
            return Aligned { to: align, only: true };
        }
        // How rustc aligns the tag of an enum is up to it, and of what is opaque nothing is known.
        let is_plain = |shape: &Shape| {
            let is_open = matches!(shape, Shape::Enum(_) | Shape::Opaque(_));
            !is_open && !matches!(shape, Shape::Int(int) if int.width() > 64)
        };
        let only = self.holds_only(ty, &mut BTreeSet::new(), &is_plain);
        Aligned { to: self.at_least(ty).1, only }
    }

    /// Whether a value of this type certainly takes some space.
    pub(crate) fn takes_space(&self, ty: &Ty) -> bool {
        self.least_size(ty) > 0
    }

    /// Whether a value of this type can have another one of the type in it, as a tree does.
    pub(crate) fn is_in_itself(&self, ty: &Ty) -> bool {
        let label = ty_label(ty);
        if let Some(known) = self.nested.borrow().get(&label) {
            return *known;
        }
        let is_it = |t: &Ty| ty_label(t) == label;
        let nested = self.has_a_part(ty, &is_it);
        self.nested.borrow_mut().insert(label, nested);
        nested
    }

    /// Whether there can be something in a value of this type that has more of its own type in it.
    pub(crate) fn has_a_tree(&self, ty: &Ty) -> bool {
        self.is_in_itself(ty) || self.has_a_part(ty, &|t| self.is_in_itself(t))
    }

    /// The same of what the references lead to that are in such a value.
    pub(crate) fn refers_to_a_tree(&self, ty: &Ty) -> bool {
        let of_one = |shape: &Shape| match shape {
            Shape::Pointer { to, raw: false, .. } => !self.has_a_tree(to),
            _ => true,
        };
        !self.holds_only(ty, &mut BTreeSet::new(), &of_one)
    }

    /// Whether what a value of this type owns can be of a type that passes.
    fn has_a_part(&self, ty: &Ty, is_it: &dyn Fn(&Ty) -> bool) -> bool {
        let has_none = |s: &Shape| match s {
            Shape::Record(def) => !def.fields.iter().any(|f| is_it(&f.ty)),
            Shape::Enum(def) => {
                !def.variants.iter().flat_map(|v| &v.payload.fields).any(|f| is_it(&f.ty))
            }
            Shape::Array(t, _) | Shape::Slice(t) | Shape::Vec(t) | Shape::Box(t) => !is_it(t),
            _ => true,
        };
        !self.holds_only(ty, &mut BTreeSet::new(), &has_none)
    }

    /// Whether every type a value of `ty` is made of passes.
    pub(crate) fn holds_only(
        &self,
        ty: &Ty,
        seen: &mut BTreeSet<String>,
        ok: &dyn Fn(&Shape) -> bool,
    ) -> bool {
        if !seen.insert(ty_label(ty)) {
            return true;
        }
        let shape = self.shape(ty);
        if !ok(&shape) {
            return false;
        }
        match shape {
            Shape::Record(def) => def.fields.iter().all(|f| self.holds_only(&f.ty, seen, ok)),
            Shape::Enum(def) => def
                .variants
                .iter()
                .flat_map(|v| &v.payload.fields)
                .all(|f| self.holds_only(&f.ty, seen, ok)),
            Shape::Array(t, _) | Shape::Slice(t) | Shape::Vec(t) | Shape::Box(t) => {
                self.holds_only(&t, seen, ok)
            }
            Shape::Iter { elem, .. } => self.holds_only(&elem, seen, ok),
            _ => true,
        }
    }

    /// Whether there is something in a value of this type that is not dropped with it.
    pub(crate) fn keeps_some(&self, ty: &Ty) -> bool {
        self.keeps(ty, &mut BTreeSet::new())
    }

    fn keeps(&self, ty: &Ty, seen: &mut BTreeSet<String>) -> bool {
        if let Some(held) = self.wrapped(ty) {
            return self.owns_heap(&held);
        }
        if !seen.insert(ty_label(ty)) {
            return false;
        }
        match self.shape(ty) {
            Shape::Record(def) => def.fields.iter().any(|f| self.keeps(&f.ty, seen)),
            Shape::Enum(def) => {
                let mut fields = def.variants.iter().flat_map(|v| &v.payload.fields);
                fields.any(|f| self.keeps(&f.ty, seen))
            }
            Shape::Array(t, _) | Shape::Slice(t) | Shape::Vec(t) | Shape::Box(t) => {
                self.keeps(&t, seen)
            }
            _ => false,
        }
    }

    /// The type that a reference or a `Box` leads to.
    pub(crate) fn leads_to(&self, ty: &Ty) -> Option<Ty> {
        match (ty, self.shape(ty)) {
            (Ty::Ref { to, .. }, _) => Some((**to).clone()),
            (_, Shape::Box(to)) => Some(to),
            _ => None,
        }
    }

    /// Whether there can be a `Box` in a value of this type that is not behind a pointer.
    pub(crate) fn owns_a_box(&self, ty: &Ty) -> bool {
        !self.holds_only(ty, &mut BTreeSet::new(), &|s| !matches!(s, Shape::Box(_)))
    }

    /// Whether a value of this type can own something on the heap.
    pub(crate) fn owns_heap(&self, ty: &Ty) -> bool {
        let owns = |s: &Shape| matches!(s, Shape::Box(_) | Shape::Vec(_) | Shape::String);
        !self.holds_only(ty, &mut BTreeSet::new(), &|s| !owns(s))
    }

    /// The same, where a type of which nothing is known counts as one that can.
    pub(crate) fn may_own_heap(&self, ty: &Ty) -> bool {
        let hidden = |s: &Shape| matches!(s, Shape::Opaque(name) if !is_function(name));
        self.owns_heap(ty) || !self.holds_only(ty, &mut BTreeSet::new(), &|s| !hidden(s))
    }

    /// Whether some struct of the crate has an invariant.
    pub(crate) fn have_invariants(&self) -> bool {
        self.krate.has_invariants()
    }

    /// The struct whose invariant is a guess, while one is looked for.
    pub(crate) fn guess(&self) -> Option<&'a StructDef> {
        self.krate.structs.iter().find(|s| s.invariant.is_some() && s.by == By::Guess)
    }

    /// The struct with an invariant that a printed path names.
    pub(crate) fn with_invariant(&self, path: &str) -> Option<&'a StructDef> {
        match self.declared(path) {
            Ok(Some((_, Item::Struct(i)))) => {
                Some(&self.krate.structs[i]).filter(|s| self.says_something(s))
            }
            _ => None,
        }
    }

    fn says_something(&self, item: &StructDef) -> bool {
        let counts = |only: usize| self.krate.structs[only].path == item.path;
        item.invariant.is_some() && self.only.is_none_or(counts)
    }

    /// Whether a value of this type can lead to one of a struct that has an invariant, as far
    /// as the type says it: what is behind a `dyn` is not seen.
    pub(crate) fn has_invariant(&self, ty: &Ty) -> bool {
        self.knows_of(ty, false)
    }

    /// The same for an invariant that the function has to keep. What was found is kept.
    pub(crate) fn owes_invariant(&self, ty: &Ty) -> bool {
        self.knows_of(ty, true)
    }

    /// Whether the invariant of a struct is one that the function has to keep.
    pub(crate) fn is_owed(&self, item: &StructDef) -> bool {
        match item.by {
            By::Contract => !self.guesses,
            By::Guess => true,
            By::Search => false,
        }
    }

    /// The structs of the crate that a value of this type can lead to, by their paths. `None`
    /// where it could be any.
    pub(crate) fn structs_in(&self, ty: &Ty) -> Option<BTreeSet<String>> {
        let all = RefCell::new(BTreeSet::new());
        let more = self.leads_to_one(ty, &|s| {
            all.borrow_mut().insert(s.path.clone());
            false
        });
        (!more).then(|| all.into_inner())
    }

    fn knows_of(&self, ty: &Ty, owed: bool) -> bool {
        if !self.have_invariants() {
            return false;
        }
        let key = (owed, ty_label(ty));
        if let Some(known) = self.with.borrow().get(&key) {
            return *known;
        }
        let is = |s: &StructDef| self.says_something(s) && !(owed && !self.is_owed(s));
        let has = self.leads_to_one(ty, &is);
        self.with.borrow_mut().insert(key, has);
        has
    }

    /// Why code outside of the crate can make a value of a struct, or could, that no function of
    /// the crate makes: some traits say of a type that any bytes are one.
    pub(crate) fn made_elsewhere(&self, item: &StructDef) -> Option<String> {
        let is_it = |s: &StructDef| s.path == item.path;
        let could = "so that code outside the crate could make one of any bytes";
        let of_the_library = |of: &TraitRef| match &of.id {
            TraitId::External(path) => {
                ["core::", "std::", "alloc::"].iter().any(|k| path.starts_with(k))
            }
            _ => false,
        };
        let mut impls = self.krate.impls.iter();
        let by_trait = impls.find_map(|i| {
            let of = i.of.as_ref().filter(|_| i.presence != krate::Presence::No)?;
            let name = tail(&of.path);
            let says = if i.derived {
                let known = DERIVED.iter().any(|(n, _)| *n == name) || HARMLESS.contains(&name);
                (!known)
                    .then(|| format!("what `#[derive({name})]` says of it is not known, {could}"))
            } else {
                let asks =
                    i.is_unsafe && !matches!(of.id, TraitId::Local(_)) && !of_the_library(of);
                asks.then(|| format!("there is an `unsafe impl {name}`, {could}"))
            };
            says.filter(|_| self.leads_to_one(&i.ty, &is_it))
        });
        by_trait.or_else(|| {
            let mut given = self.krate.not_seen.given.iter();
            let name = given.find(|name| self.can_name_one(name, &is_it))?;
            Some(format!("what a macro of another crate makes of `{name}` is not known, {could}"))
        })
    }

    /// Whether a word is, anywhere in the crate, the name of a type that leads to one of a struct
    /// of some kind.
    fn can_name_one(&self, name: &str, is: &dyn Fn(&StructDef) -> bool) -> bool {
        let of_it = |item: Item| match item {
            Item::Alias(i) => {
                let of = &self.krate.aliases[i];
                self.leads_to_one(&self.krate.ty(&of.ty, of.scope, &of.params), is)
            }
            Item::Struct(_) | Item::Enum(_) | Item::Union(_) => {
                self.item_leads_to_one(item, &mut BTreeSet::new(), is)
            }
            _ => false,
        };
        self.krate.scopes.iter().enumerate().any(|(scope, s)| {
            let mut declared = s.names.get(name).into_iter().flatten();
            let imported = || s.uses.iter().any(|u| u.name.as_deref() == Some(name));
            declared.any(|n| of_it(n.item))
                || imported()
                    && match self.krate.resolve(scope, name, Space::Types) {
                        Res::Item(item) => of_it(item),
                        _ => false,
                    }
        })
    }

    /// Whether a value of this type can lead to one of a struct of some kind.
    fn leads_to_one(&self, ty: &Ty, is: &dyn Fn(&StructDef) -> bool) -> bool {
        self.find_struct(ty, &mut BTreeSet::new(), is)
    }

    fn find_struct(
        &self,
        ty: &Ty,
        seen: &mut BTreeSet<String>,
        is: &dyn Fn(&StructDef) -> bool,
    ) -> bool {
        if !seen.insert(ty_label(ty)) {
            return false;
        }
        let field = |f: &Field, seen: &mut _| self.find_struct(&f.ty, seen, is);
        match self.shape(ty) {
            Shape::Int(_) | Shape::Float(_) | Shape::Bool => false,
            Shape::Str | Shape::String | Shape::Chars => false,
            Shape::Record(def) => {
                matches!(self.declared(&def.name), Ok(Some((_, Item::Struct(i))))
                    if is(&self.krate.structs[i]))
                    || def.fields.iter().any(|f| field(f, seen))
            }
            Shape::Enum(def) => {
                def.variants.iter().flat_map(|v| &v.payload.fields).any(|f| field(f, seen))
            }
            Shape::Array(t, _) | Shape::Slice(t) | Shape::Vec(t) | Shape::Box(t) => {
                self.find_struct(&t, seen, is)
            }
            Shape::Pointer { to: t, .. } | Shape::Iter { elem: t, .. } => {
                self.find_struct(&t, seen, is)
            }
            // Whatever type is named in it.
            Shape::Opaque(name) => {
                let words = name.split(|c: char| !(c.is_alphanumeric() || c == '_'));
                let mut all = words.flat_map(|w| self.krate.types_ending(w));
                all.any(|(_, item)| self.item_leads_to_one(item, seen, is))
            }
        }
    }

    /// The same for a type of the crate, whatever its parameters stand for.
    fn item_leads_to_one(
        &self,
        item: Item,
        seen: &mut BTreeSet<String>,
        is: &dyn Fn(&StructDef) -> bool,
    ) -> bool {
        if !seen.insert(format!("{item:?}")) {
            return false;
        }
        let defaults = self.krate.params_of(item).iter().filter_map(|p| p.default.as_ref());
        let by_default = defaults.into_iter().any(|ty| self.find_struct(ty, seen, is));
        let mut any = |f: &Fields| f.list.iter().any(|(_, ty)| self.find_struct(ty, seen, is));
        // Where the fields are not known, there can be one.
        by_default
            || match item {
                Item::Struct(i) => {
                    let def = &self.krate.structs[i];
                    is(def) || def.fields.as_ref().is_none_or(any)
                }
                Item::Enum(i) => {
                    let variants = self.krate.enums[i].variants.as_ref();
                    variants.is_none_or(|all| all.iter().any(|v| any(&v.fields)))
                }
                _ => true,
            }
    }

    /// Whether code outside the crate cannot name this field of a record.
    pub(crate) fn is_private(&self, def: &str, field: Option<&str>, n: usize) -> bool {
        match self.declared(def) {
            _ if def.is_empty() => false,
            Ok(Some((_, Item::Struct(i)))) => {
                let open = &self.krate.structs[i].open;
                !open.iter().any(|f| field.map_or(f.parse() == Ok(n), |name| f == name))
            }
            _ => true,
        }
    }

    /// Whether something can be written through a value of this type that is not part of it.
    pub(crate) fn can_write_through(&self, ty: &Ty) -> bool {
        let closed = |s: &Shape| !matches!(s, Shape::Opaque(_));
        self.holds_exclusive(ty) || !self.holds_only(ty, &mut BTreeSet::new(), &closed)
    }

    /// Whether there is a pointer in a value of this type that something is written through.
    pub(crate) fn holds_exclusive(&self, ty: &Ty) -> bool {
        let reads = |s: &Shape| !matches!(s, Shape::Pointer { mutable, .. } | Shape::Iter { mutable, .. } if *mutable);
        !self.holds_only(ty, &mut BTreeSet::new(), &reads)
    }

    fn named(&self, name: &str) -> Shape {
        let opaque = || Shape::Opaque(name.to_string());
        if name.starts_with('<') {
            return match self.projected(name) {
                Some(ty) => self.shape(&ty),
                None => opaque(),
            };
        }
        if let Some(inner) = name.strip_prefix('[').and_then(|n| n.strip_suffix(']')) {
            return match split_top_level(inner, ';').as_slice() {
                [elem, len] => match Len::parse(len) {
                    Some(len) => Shape::Array(Ty::parse(elem), len),
                    None => opaque(),
                },
                _ => opaque(),
            };
        }
        // Reading one is the only thing that is not the same, and a `MaybeUninit` is not read.
        if let (Some(held), false) =
            (self.wrapped(&Ty::Other(name.into())), self.is_uninit(&Ty::Other(name.into())))
        {
            return self.shape(&held);
        }
        let head = type_head(name);
        let args = self.args_of(name);
        let record = |f: &krate::Fields, params: &[Generic]| {
            let fields = f.list.iter().map(|(n, ty)| Field {
                name: (!f.tuple).then(|| n.clone()),
                ty: bind(ty, params, &args),
            });
            fields.collect::<Vec<_>>()
        };
        match self.declared(head) {
            Err(()) => opaque(),
            Ok(Some((path, Item::Struct(i)))) => {
                let def = &self.krate.structs[i];
                let Some(fields) = def.fields.as_ref().filter(|_| def.params.len() == args.len())
                else {
                    return opaque();
                };
                let fields = record(fields, &def.params);
                let name = path.to_string();
                // The crate has something of its own that is called as an `Rc` is here.
                if name.starts_with("alloc::") {
                    return opaque();
                }
                Shape::Record(Rc::new(RecordDef { name, args: args.clone(), fields }))
            }
            Ok(Some((path, Item::Enum(i)))) => {
                let def = &self.krate.enums[i];
                let Some(variants) = def.complete().filter(|_| def.params.len() == args.len())
                else {
                    return opaque();
                };
                let variants = variants.into_iter().map(|(v, discriminant)| VariantDef {
                    name: v.name.clone(),
                    discriminant,
                    payload: Rc::new(RecordDef {
                        name: String::new(),
                        args: Vec::new(),
                        fields: record(&v.fields, &def.params),
                    }),
                });
                let variants = variants.collect();
                let name = path.to_string();
                Shape::Enum(Rc::new(EnumDef { name, args: args.clone(), variants }))
            }
            Ok(Some(_)) => opaque(),
            Ok(None) if self.vector_bits(head) == Some(256) => {
                Shape::Record(RecordDef::wide_vector(head))
            }
            Ok(None) => {
                Self::standard(head, &args).or_else(|| self.walks(name)).unwrap_or_else(opaque)
            }
        }
    }

    /// What the parameters of a printed type stand for, with those that rustc does not print.
    fn args_of(&self, name: &str) -> Vec<Ty> {
        let args = type_args(name);
        match self.declared(type_head(name)) {
            Ok(Some((_, item))) => Generic::with_defaults(self.krate.params_of(item), args),
            _ => args,
        }
    }

    /// The type an associated type stands for: `<S as Tr>::Out` where the crate writes
    /// `impl Tr for S { type Out = u8; }`.
    fn projected(&self, name: &str) -> Option<Ty> {
        let path = CalleeName::parse(name);
        path.trait_path.as_ref()?;
        match self.blocks(&path).as_slice() {
            [(i, bindings)] => {
                let of = self.krate.impls[*i].types.get(&path.method)?;
                // What is given to it is of the function that names it, and not of the `impl`.
                let own = |n: &str| of.params.iter().position(|p| p.name == n);
                let arg = |n: &str| match own(n) {
                    Some(k) => path.generics.get(k).cloned(),
                    None => bindings.get(n).cloned(),
                };
                (of.params.len() == path.generics.len()).then(|| of.ty.substitute(&arg))
            }
            _ => None,
        }
    }

    /// A type with the associated type it is, if it is one, looked up.
    pub(crate) fn normal(&self, ty: &Ty) -> Ty {
        let mut ty = ty.clone();
        for _ in 0..MAX_PROJECTIONS {
            match &ty {
                Ty::Other(name) if name.starts_with('<') => match self.projected(name) {
                    Some(next) => ty = next,
                    None => break,
                },
                _ => break,
            }
        }
        ty
    }

    /// A type from the standard library, by its path or by the bare name the dump
    /// prints when nothing in the crate shares it.
    fn standard(head: &str, args: &[Ty]) -> Option<Shape> {
        let path = std_path(head).unwrap_or(head);
        Some(match (path, args) {
            ("option::Option" | "Option", [t]) => Shape::Enum(EnumDef::option(t.clone())),
            ("result::Result" | "Result", [t, e]) => {
                Shape::Enum(EnumDef::result(t.clone(), e.clone()))
            }
            ("cmp::Ordering" | "Ordering", []) => Shape::Enum(EnumDef::ordering()),
            ("sync::atomic::Ordering" | "atomic::Ordering", []) => {
                Shape::Enum(EnumDef::memory_order())
            }
            ("ops::ControlFlow" | "ControlFlow", [b, rest @ ..]) => {
                let cont = rest.first().cloned().unwrap_or(Ty::Unit);
                Shape::Enum(EnumDef::control_flow(b.clone(), cont))
            }
            ("fmt::rt::Alignment", []) => Shape::Enum(EnumDef::alignment()),
            ("fmt::rt::Count", []) => Shape::Enum(EnumDef::count()),
            ("ops::Bound" | "Bound" | "collections::Bound", [t]) => {
                Shape::Enum(EnumDef::bound(t.clone()))
            }
            ("vec::Vec" | "Vec", [t]) => Shape::Vec(t.clone()),
            ("string::String" | "String", []) => Shape::String,
            ("str", []) => Shape::Str,
            ("boxed::Box" | "Box", [t]) => Shape::Box(t.clone()),
            ("slice::Iter", [t]) => Shape::Iter { elem: t.clone(), mutable: false },
            ("str::Chars" | "Chars", []) => Shape::Chars,
            ("slice::IterMut", [t]) => Shape::Iter { elem: t.clone(), mutable: true },
            // One that is never null, which is for whoever makes it to see to.
            ("ptr::NonNull" | "NonNull", [t]) => {
                Shape::Pointer { to: t.clone(), mutable: true, raw: true }
            }
            ("num::NonZero" | "NonZero", [t]) if Int::of(t).is_some_and(|t| t != Int::Char) => {
                Shape::Record(RecordDef::non_zero(t))
            }
            ("time::Duration" | "Duration", []) => Shape::Record(RecordDef::duration()),
            ("alloc::Layout" | "Layout", []) => Shape::Record(RecordDef::layout()),
            ("cmp::Reverse" | "Reverse" | "iter::FromFn" | "FromFn", [t]) => {
                let fields = vec![Field { name: None, ty: t.clone() }];
                let name = if head.ends_with("FromFn") { FROM_FN } else { REVERSE }.to_string();
                Shape::Record(Rc::new(RecordDef { name, args: args.to_vec(), fields }))
            }
            ("marker::PhantomData" | "PhantomData", [_]) => {
                let name = "std::marker::PhantomData".to_string();
                Shape::Record(Rc::new(RecordDef { name, args: args.to_vec(), fields: Vec::new() }))
            }
            ("rc::Rc" | "Rc" | "rc::Weak" | "sync::Arc" | "Arc" | "sync::Weak", [t]) => {
                let (atomic, weak) =
                    (!path.contains("rc::") && path != "Rc", path.ends_with("Weak"));
                Shape::Record(Rc::new(RecordDef::counted(&Counted { atomic, weak, of: t.clone() })))
            }
            ("rc::RcInner" | "sync::ArcInner", [t]) => {
                Shape::Record(Rc::new(RecordDef::with_counts(path == "sync::ArcInner", t)))
            }
            (path, []) if old_non_zero(path).is_some() => {
                Shape::Record(RecordDef::non_zero(&old_non_zero(path)?))
            }
            (path, args) => {
                let (name, fields) = match (path.strip_prefix("ops::").unwrap_or(path), args) {
                    ("Range", [_]) => ("Range", &["start", "end"][..]),
                    ("RangeInclusive", [_]) => ("RangeInclusive", &["start", "end"][..]),
                    ("RangeFrom", [_]) => ("RangeFrom", &["start"][..]),
                    ("RangeTo", [_]) => ("RangeTo", &["end"][..]),
                    ("RangeToInclusive", [_]) => ("RangeToInclusive", &["end"][..]),
                    ("RangeFull", []) => ("RangeFull", &[][..]),
                    _ => return None,
                };
                let bound = args.first().cloned().unwrap_or(Ty::Unit);
                Shape::Record(Rc::new(RecordDef::range(name, &bound, fields)))
            }
        })
    }

    /// The arguments of a trait of the crate in the only `impl` of it that a type can have.
    pub(crate) fn only_impl(&self, t: usize, ty: &Ty) -> Option<Vec<Ty>> {
        let ty = self.normal(ty);
        let all =
            self.krate.impls_for(ImplOf::Trait(t), &ty).into_iter().map(|i| &self.krate.impls[i]);
        let mut hits = all.filter_map(|b| {
            let of = b.of.as_ref().filter(|of| of.id == TraitId::Local(t))?;
            let bound = &mut Bindings::new();
            self.unify(&b.ty, &b.params, &ty, bound, Want::Possible).then_some((of, b))
        });
        let (Some((of, b)), None) = (hits.next(), hits.next()) else { return None };
        let bound = self.bound_by(b, &ty)?;
        let known = |g: &Generic| bound.contains_key(&g.name);
        let args = of.args.iter().map(|a| a.substitute(&|n| bound.get(n).cloned()));
        // One that only the trait's argument says, as in `impl<U> Tr<U> for S`.
        b.params.iter().all(known).then(|| args.collect())
    }

    /// What an `impl`'s parameters are when it is the one a path goes through, or `None`
    /// when it is another type's or another trait's. `of` and `ty` are the trait and the type
    /// in the path.
    pub(super) fn applies(
        &self,
        block: &ImplDef,
        path: &CalleeName,
        of: Option<&Named<'_>>,
        ty: &Ty,
    ) -> Option<Bindings> {
        let mut bound = Bindings::new();
        match (of, &block.of) {
            (Some(want), Some(have)) => {
                let is_it = self.is_trait(want, &have.id) == Some(true);
                if !is_it
                    || !self.unify_all(&have.args, &block.params, &path.trait_args, &mut bound)
                {
                    return None;
                }
            }
            (Some(_), None) => return None,
            // `core::num::<impl u8>::m` says in which module its `impl` stands, or how the path of
            // that ends. No type has two methods of one name.
            (None, of) => {
                let elsewhere = |m: &String| !self.krate.prints(&block.within, m);
                if of.is_some() || path.impl_in.as_ref().is_some_and(elsewhere) {
                    return None;
                }
            }
        }
        self.unify(&block.ty, &block.params, ty, &mut bound, Want::Certain).then_some(bound)
    }

    /// The trait of this crate that a printed path is of.
    pub(crate) fn local_trait(&self, want: &str) -> Option<usize> {
        match self.trait_named(want) {
            Named::Local(t) => Some(t),
            _ => None,
        }
    }

    /// The trait that a printed path is of.
    ///
    /// A path that ends the path of a trait here is that trait: rustc would have printed
    /// more of any other's.
    pub(super) fn trait_named<'p>(&self, want: &'p str) -> Named<'p> {
        let alike = self.krate.traits_ending(want).iter().copied();
        let path = |t: &usize| self.krate.traits[*t].path.as_str();
        let whole = alike.clone().find(|t| path(t) == want);
        let mut ends = alike.filter(|t| self.krate.prints(path(t), want));
        match (whole, ends.next(), ends.next()) {
            (Some(t), ..) | (None, Some(t), None) => Named::Local(t),
            (None, None, _) => Named::External(want),
            _ => Named::Unclear,
        }
    }

    /// Whether a type of an `impl` header is the printed `ty`, or can be, and with what for each
    /// of the `impl`'s parameters.
    fn unify(
        &self,
        have: &Ty,
        params: &[Generic],
        ty: &Ty,
        bound: &mut Bindings,
        want: Want,
    ) -> bool {
        let is_possible = want == Want::Possible;
        let all = |have: &[Ty], tys: &[Ty], bound: &mut Bindings| match want {
            Want::Certain => self.unify_all(have, params, tys, bound),
            Want::Possible => self.may_unify_all(have, params, tys, bound),
        };
        match (have, ty) {
            (Ty::Other(name), _) if params.iter().any(|p| p.name == *name) => {
                match bound.get(name) {
                    Some(known) => {
                        known == ty && (is_possible || !self.has_a_double(ty))
                            || is_possible && self.may_be(known, ty)
                    }
                    None => {
                        bound.insert(name.clone(), ty.clone());
                        true
                    }
                }
            }
            (Ty::Other(n), _) | (_, Ty::Other(n)) if is_possible && is_unsaid(n) => true,
            (Ty::Other(h), Ty::Other(t)) if is_possible && is_literal(h) != is_literal(t) => true,
            // `[T; N]` of a const parameter, for an array of a known length or not.
            (Ty::Other(h), Ty::Array(elem, n)) => match array_of(h) {
                Some(have) => {
                    let known = [(**elem).clone(), Ty::Other(n.to_string())];
                    all(&have, &known, bound)
                }
                None => is_possible && self.is_alias(h),
            },
            (Ty::Other(h), Ty::Other(t)) if h.starts_with('[') => {
                match (array_of(h), array_of(t)) {
                    (Some(have), Some(ty)) => all(&have, &ty, bound),
                    _ => is_possible && self.is_alias(t),
                }
            }
            (Ty::Other(h), Ty::Other(t)) => match self.is_one_type(type_head(h), type_head(t)) {
                Some(true) => all(&self.args_of(h), &self.args_of(t), bound),
                Some(false) => is_possible && self.is_one_number(have, ty),
                None => is_possible,
            },
            (Ty::Other(n), _) | (_, Ty::Other(n)) if is_possible => self.is_alias(n),
            (Ty::Tuple(xs), Ty::Tuple(ys)) => all(xs, ys, bound),
            (Ty::Array(x, n), Ty::Array(y, m)) if n == m => self.unify(x, params, y, bound, want),
            (Ty::Slice(x), Ty::Slice(y)) => self.unify(x, params, y, bound, want),
            (Ty::Ref { to: x, mutable: m }, Ty::Ref { to: y, mutable: n })
            | (Ty::Ptr { to: x, mutable: m }, Ty::Ptr { to: y, mutable: n })
                if m == n =>
            {
                self.unify(x, params, y, bound, want)
            }
            (x, y) => x == y,
        }
    }

    pub(crate) fn unify_all(
        &self,
        have: &[Ty],
        params: &[Generic],
        tys: &[Ty],
        bound: &mut Bindings,
    ) -> bool {
        let mut all = have.iter().zip(tys);
        have.len() == tys.len() && all.all(|(h, t)| self.unify(h, params, t, bound, Want::Certain))
    }

    pub(super) fn may_unify_all(
        &self,
        have: &[Ty],
        params: &[Generic],
        tys: &[Ty],
        bound: &mut Bindings,
    ) -> bool {
        // One that is left out has its default.
        have.iter().zip(tys).all(|(h, t)| self.may_unify(h, params, t, bound))
    }

    /// Whether a type of an `impl` header can be the printed `ty`.
    pub(super) fn may_unify(
        &self,
        have: &Ty,
        params: &[Generic],
        ty: &Ty,
        bound: &mut Bindings,
    ) -> bool {
        self.unify(have, params, ty, bound, Want::Possible)
    }

    /// What the parameters of an `impl` are for a type, if it is for that.
    pub(crate) fn bound_by(&self, b: &ImplDef, ty: &Ty) -> Option<Bindings> {
        let mut bound = Bindings::new();
        self.unify(&b.ty, &b.params, &self.normal(ty), &mut bound, Want::Certain).then_some(bound)
    }

    /// Whether an `impl` can be for a type. Where a type of another crate is in it, that can be
    /// known by another name.
    pub(crate) fn may_be_of(&self, b: &ImplDef, ty: &Ty) -> bool {
        self.unify(&b.ty, &b.params, &self.normal(ty), &mut Bindings::new(), Want::Possible)
    }

    /// Whether a type is a parameter, or one that is not known.
    pub(crate) fn is_open(&self, ty: &Ty) -> bool {
        matches!(ty, Ty::Other(n) if n.starts_with(['<', '?', '{']) || n.contains(' ') || self.is_loose(n))
    }

    /// Whether a type of the source can be what the dump prints as `printed`. True when
    /// either is not known well enough to say.
    pub(crate) fn may_be(&self, ty: &Ty, printed: &Ty) -> bool {
        self.agree(ty, printed, Want::Possible)
    }

    /// Whether the source and the dump say the same of a type, as far as either is known. What
    /// has another name in another crate is not the same.
    pub(crate) fn is_read_as(&self, ty: &Ty, printed: &Ty) -> bool {
        self.agree(ty, printed, Want::Certain)
    }

    fn agree(&self, ty: &Ty, printed: &Ty, want: Want) -> bool {
        let all = |a: &[Ty], b: &[Ty]| {
            a.len() == b.len() && a.iter().zip(b).all(|(a, b)| self.agree(a, b, want))
        };
        let is_path = |t: &Ty| matches!(t, Ty::Other(name) if name.starts_with('<'));
        if want == Want::Certain && (is_path(ty) || is_path(printed)) {
            let (a, b) = (self.normal(ty), self.normal(printed));
            if (&a, &b) != (ty, printed) {
                return self.agree(&a, &b, want);
            }
        }
        match (ty, printed) {
            _ if self.is_one_number(ty, printed) => true,
            (Ty::Other(a), Ty::Other(b)) => {
                // A parameter, a projection, an `impl Tr` or a name nothing declares.
                let open =
                    |t: &str| t.starts_with(['<', '?', '{']) || t.contains(' ') || self.is_loose(t);
                let is_one = self.is_one_type(type_head(a), type_head(b));
                open(a) || open(b) || is_one.unwrap_or(want == Want::Possible)
            }
            (Ty::Other(t), other) | (other, Ty::Other(t)) => {
                t.starts_with(['<', '?', '{'])
                    || t.contains(' ')
                    || self.is_loose(t)
                    || std_path(t).is_some_and(|p| can_stand_for(p, &other.label()))
                    || want == Want::Possible && self.is_alias(t)
            }
            (Ty::Tuple(a), Ty::Tuple(b)) => all(a, b),
            (Ty::Array(a, n), Ty::Array(b, m)) => n == m && self.agree(a, b, want),
            (Ty::Slice(a), Ty::Slice(b)) => self.agree(a, b, want),
            (Ty::Ptr { to: a, .. }, Ty::Ptr { to: b, .. }) => self.agree(a, b, want),
            (Ty::Ref { to: a, .. }, Ty::Ref { to: b, .. }) => self.agree(a, b, want),
            (a, b) => a == b,
        }
    }

    /// A single name that is no type of this crate: a parameter, or one from a macro.
    fn is_loose(&self, name: &str) -> bool {
        !name.contains("::") && !self.declares(type_head(name)) && !name.contains('<')
    }

    /// Two paths naming one type, and certainly that.
    pub(crate) fn same_head(&self, a: &str, b: &str) -> bool {
        self.is_one_type(a, b) == Some(true)
    }

    /// Whether two paths name one type: `None` where that is not certain. Each is resolved to its
    /// declaration first, so a short name meets the full path; a library type may be spelled
    /// bare.
    fn is_one_type(&self, a: &str, b: &str) -> Option<bool> {
        match (self.declared(a), self.declared(b)) {
            (Ok(Some((x, _))), Ok(Some((y, _)))) => Some(x == y),
            (Ok(None), Ok(None)) => self.is_one_elsewhere(a, b),
            // A crate that is not joined can have a `pub use` of what is in one that is.
            (Ok(None), Ok(Some(_))) => (!self.may_lead_here(a)).then_some(false),
            (Ok(Some(_)), Ok(None)) => (!self.may_lead_here(b)).then_some(false),
            _ => None,
        }
    }

    /// Whether another type can be printed like this one.
    fn has_a_double(&self, ty: &Ty) -> bool {
        let is_in_a_path = |c: char| c.is_alphanumeric() || matches!(c, '_' | ':');
        self.krate.has_doubles()
            && ty.label().split(|c| !is_in_a_path(c)).any(|path| self.krate.is_in_either(path))
    }

    /// Whether two paths that are of nothing in the crate are of one item.
    ///
    /// An item can have several paths, and a `pub use` can give it another name. `rustc` prints
    /// one of them and the source can have any other, so two that differ say nothing, unless both
    /// are the library's: there an item has the same name everywhere.
    fn is_one_elsewhere(&self, a: &str, b: &str) -> Option<bool> {
        let is_bare = |p: &str| !p.contains("::");
        match (std_path(a), std_path(b)) {
            _ if a == b => (!self.krate.is_in_either(a)).then_some(true),
            (Some(x), Some(y)) if is_one_of_std(x, y) => Some(true),
            (Some(x), Some(y)) => {
                (tail(x) != tail(y) && !is_std_alias(x) && !is_std_alias(y)).then_some(false)
            }
            (Some(x), None) if is_bare(b) => Some(tail(x) == b),
            (None, Some(y)) if is_bare(a) => Some(tail(y) == a),
            // What only one item is called is printed by its name alone, but for a dump in which
            // every path is whole.
            (None, None) if is_bare(a) && is_bare(b) => Some(false),
            (None, None) if !self.krate.whole && (is_bare(a) || is_bare(b)) => {
                Some(tail(a) == tail(b))
            }
            _ => None,
        }
    }

    /// Whether a path that nothing in the crate has can be of something in a crate that is joined
    /// to it.
    fn may_lead_here(&self, path: &str) -> bool {
        self.krate.is_joined() && path.contains("::") && std_path(path).is_none()
    }

    /// Whether a name of a type can be an alias of a type that has no name.
    fn is_alias(&self, name: &str) -> bool {
        let head = type_head(name);
        match std_path(head) {
            Some(path) => is_std_alias(path),
            None => {
                head.contains("::")
                    && !head.starts_with(['<', '?', '{', '['])
                    && !self.declares(head)
            }
        }
    }

    /// Whether two names are of one type of the library which has an old name too.
    fn is_one_number(&self, a: &Ty, b: &Ty) -> bool {
        self.atomic(a).is_some_and(|of| Some(of) == self.atomic(b))
            || self.non_zero(a).is_some_and(|of| Some(of) == self.non_zero(b))
    }

    /// Whether a printed path of a trait is of this one: `None` where that is not certain.
    pub(super) fn is_trait(&self, want: &Named<'_>, have: &TraitId) -> Option<bool> {
        match (want, have) {
            (Named::Local(i), TraitId::Local(j)) => Some(i == j),
            (Named::External(want), TraitId::External(have)) => {
                match (std_path(want), std_path(have)) {
                    // `std::prelude::v1::Drop`
                    (Some(x), Some(y)) if tail(x) == tail(y) => {
                        let (x, y) = (x.split("::").next(), y.split("::").next());
                        (x == y || [x, y].contains(&Some("prelude"))).then_some(true)
                    }
                    // A bound of a `dyn Tr` is printed without a path.
                    _ if !want.contains("::") || !have.contains("::") => {
                        Some(tail(want) == tail(have))
                    }
                    _ => self.is_one_elsewhere(want, have),
                }
            }
            (Named::Local(_), TraitId::External(path)) => {
                (!self.may_lead_here(path)).then_some(false)
            }
            (Named::External(path), TraitId::Local(_)) => {
                (!self.may_lead_here(path)).then_some(false)
            }
            (Named::Unclear, _) | (_, TraitId::Unknown) => None,
        }
    }
}

/// Whether the text of a type does not say which one it is, or can say it in several ways: that of
/// an associated type, of a `dyn Tr` or of a pointer to a function.
fn is_unsaid(ty: &str) -> bool {
    let head = type_head(ty);
    ty.starts_with(['<', '?', '{']) || head.contains(' ') || head.contains("fn(")
}

/// Whether an argument is the value of a const parameter, and not the name of one.
fn is_literal(arg: &str) -> bool {
    arg.starts_with(|c: char| c.is_ascii_digit() || matches!(c, '-' | '\'' | '"'))
        || matches!(arg, "true" | "false")
}

/// What is asked of two types.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Want {
    /// That they are certainly one.
    Certain,
    /// That they can be one, by all that is known of them.
    Possible,
}

/// What a printed path of a trait is of.
pub(crate) enum Named<'p> {
    Local(usize),
    /// Another crate's, by the path.
    External(&'p str),
    /// More than one of this crate.
    Unclear,
}

/// What the address of a place is a multiple of.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Aligned {
    /// A power of two.
    pub(crate) to: u64,
    /// Whether that is all, so that there is one that is a multiple of nothing more. Otherwise
    /// rustc may put it where it is, and who asks for more is neither right nor wrong.
    pub(crate) only: bool,
}

impl Aligned {
    /// The same of a value in a struct that is `packed`, where it is aligned to so much at most.
    pub(crate) fn within(self, packing: Option<u64>) -> Aligned {
        match packing {
            Some(most) if most <= self.to => Aligned { to: most, only: true },
            _ => self,
        }
    }
}

/// An `Rc`, an `Arc`, or a `Weak` of either.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Counted {
    /// Whether it is an `Arc`, or a `Weak` of one.
    pub(crate) atomic: bool,
    pub(crate) weak: bool,
    pub(crate) of: Ty,
}

/// The `u32` of `NonZeroU32`, which was a type of its own before there was one for all of them.
fn old_non_zero(path: &str) -> Option<Ty> {
    let of = path.strip_prefix("num::").unwrap_or(path).strip_prefix("NonZero")?;
    let is_old = of.starts_with(['U', 'I']);
    let of = Ty::parse(&of.to_ascii_lowercase());
    Int::of(&of).filter(|_| is_old).map(|_| of)
}

/// The element of `[T; N]` and its length, where that has a name.
fn array_of(ty: &str) -> Option<[Ty; 2]> {
    let inner = ty.strip_prefix('[')?.strip_suffix(']')?;
    match split_top_level(inner, ';').as_slice() {
        [elem, len] => Some([Ty::parse(elem), Ty::Other(len.to_string())]),
        _ => None,
    }
}

/// A field's type, with each parameter of the item it is in replaced by the argument the
/// value's own type gives it.
fn bind(ty: &Ty, params: &[Generic], args: &[Ty]) -> Ty {
    let known =
        |n: &str| params.iter().position(|p| p.name == n).and_then(|i| args.get(i).cloned());
    if params.is_empty() { ty.clone() } else { ty.substitute(&known) }
}

impl RecordDef {
    fn range(name: &str, t: &Ty, fields: &[&str]) -> RecordDef {
        let field = |n: &&str| Field { name: Some(n.to_string()), ty: t.clone() };
        let mut fields: Vec<Field> = fields.iter().map(field).collect();
        if name == "RangeInclusive" {
            fields.push(Field { name: Some("exhausted".into()), ty: Ty::Bool });
        }
        RecordDef { name: format!("std::ops::{name}"), args: vec![t.clone()], fields }
    }

    /// An `Rc`, an `Arc` or a `Weak`: a reference to what is on the heap. It does not count as a
    /// type of the library, since it is not made up, compared or taken apart by its fields.
    pub(crate) fn counted(c: &Counted) -> RecordDef {
        let (module, inner) = if c.atomic { ("sync", "ArcInner") } else { ("rc", "RcInner") };
        let name = match (c.weak, c.atomic) {
            (true, _) => "Weak",
            (_, true) => "Arc",
            _ => "Rc",
        };
        let to = Ty::Other(format!("alloc::{module}::{inner}<{}>", ty_label(&c.of)));
        let to = Ty::Ref { to: Box::new(to), mutable: false };
        // A `Weak` need not lead anywhere.
        let ty = match c.weak {
            true => Ty::Other(format!("std::option::Option<{}>", ty_label(&to))),
            false => to,
        };
        let fields = vec![Field { name: Some("ptr".into()), ty }];
        RecordDef { name: format!("alloc::{module}::{name}"), args: vec![c.of.clone()], fields }
    }

    /// What that leads to: how many there are, and the value.
    fn with_counts(atomic: bool, of: &Ty) -> RecordDef {
        let (name, count) = match atomic {
            true => ("alloc::sync::ArcInner", "std::sync::atomic::AtomicUsize"),
            false => ("alloc::rc::RcInner", "std::cell::Cell<usize>"),
        };
        let field = |name: &str, ty: Ty| Field { name: Some(name.into()), ty };
        let count = Ty::Other(count.into());
        let fields =
            vec![field("strong", count.clone()), field("weak", count), field("value", of.clone())];
        RecordDef { name: name.into(), args: vec![of.clone()], fields }
    }

    /// True for an `Rc`, an `Arc` or a `Weak` of either.
    pub(crate) fn is_shared(&self) -> bool {
        let names = ["alloc::rc::Rc", "alloc::rc::Weak", "alloc::sync::Arc", "alloc::sync::Weak"];
        names.contains(&self.name.as_str())
    }

    /// True for what one of these leads to.
    pub(crate) fn has_counts(&self) -> bool {
        ["alloc::rc::RcInner", "alloc::sync::ArcInner"].contains(&self.name.as_str())
    }

    /// True for a type of the standard library.
    pub(crate) fn is_std(&self) -> bool {
        self.name.starts_with("std::")
    }

    /// True for an iterator of the library that is run.
    pub(crate) fn is_walker(&self) -> bool {
        self.name.starts_with("std::iter::") && self.name != FROM_FN
    }

    /// Whether two of them are compared by their fields from the first to the last, unless
    /// somebody wrote something else.
    pub(crate) fn goes_by_parts(&self) -> bool {
        !self.is_std() && !self.is_shared() && !self.has_counts()
            || self.fields.is_empty()
            || self.is_non_zero()
            || self.is_duration()
            || self.is_layout()
    }
}

/// The path of a named type.
pub(crate) fn type_name(ty: &Ty) -> Option<&str> {
    match ty {
        Ty::Other(n) => Some(n),
        _ => None,
    }
}

/// A type as rustc would print it, for a message.
pub(crate) fn ty_label(ty: &Ty) -> String {
    ty.label()
}
