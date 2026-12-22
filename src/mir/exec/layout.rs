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

use crate::mir::parse::{Int, Ty, split_top_level};
use crate::mir::spec::{self, ImplBlock, Specs, is_path_suffix};
use std::cell::RefCell;
use std::collections::BTreeMap;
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
        RecordDef { name: String::new(), fields }
    }
}

/// One variant of an enum.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct VariantDef {
    pub(crate) name: String,
    /// The discriminant, as the bit pattern a 64-bit read of it gives.
    pub(crate) discriminant: u64,
    pub(crate) payload: Rc<RecordDef>,
}

/// An enum. A value's tag is the *position* of its variant here, never the
/// discriminant: two enums can share a discriminant, and one enum's discriminants
/// can be negative or sparse, but positions are always `0..n`.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct EnumDef {
    pub(crate) name: String,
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

    /// True for an enum of the standard library, which a crate's own enum of the same
    /// name is not.
    pub(crate) fn is_std(&self) -> bool {
        self.name.starts_with("std::")
    }

    fn new(name: &str, variants: &[(&str, i64, Vec<Ty>)]) -> Rc<EnumDef> {
        let variants = variants
            .iter()
            .map(|(name, d, tys)| VariantDef {
                name: name.to_string(),
                discriminant: *d as u64,
                payload: Rc::new(RecordDef::tuple(tys.clone())),
            })
            .collect();
        Rc::new(EnumDef { name: name.to_string(), variants })
    }

    pub(crate) fn option(some: Ty) -> Rc<EnumDef> {
        Self::new("std::option::Option", &[("None", 0, vec![]), ("Some", 1, vec![some])])
    }

    pub(crate) fn result(ok: Ty, err: Ty) -> Rc<EnumDef> {
        Self::new("std::result::Result", &[("Ok", 0, vec![ok]), ("Err", 1, vec![err])])
    }

    pub(crate) fn ordering() -> Rc<EnumDef> {
        Self::new(
            "std::cmp::Ordering",
            &[("Less", -1, vec![]), ("Equal", 0, vec![]), ("Greater", 1, vec![])],
        )
    }

    pub(crate) fn control_flow(brk: Ty, cont: Ty) -> Rc<EnumDef> {
        Self::new("std::ops::ControlFlow", &[("Continue", 0, vec![cont]), ("Break", 1, vec![brk])])
    }
}

/// What a type is, as far as a value of it can be modelled.
#[derive(Clone, Debug)]
pub(crate) enum Shape {
    Int(Int),
    Bool,
    Record(Rc<RecordDef>),
    Enum(Rc<EnumDef>),
    Array(Ty, u64),
    Slice(Ty),
    Str,
    Vec(Ty),
    String,
    Box(Ty),
    /// `&T`, `&mut T` or a raw pointer.
    Pointer {
        to: Ty,
        mutable: bool,
    },
    /// Not a type this tool can look inside, with the name to report.
    Opaque(String),
}

/// The element type of a Rust container named by path, by position.
pub(crate) fn type_args(name: &str) -> Vec<Ty> {
    spec::angle_inner(name)
        .map(|inner| {
            split_top_level(inner, ',')
                .iter()
                .filter(|a| !a.starts_with('\''))
                .map(|a| Ty::parse(a))
                .collect()
        })
        .unwrap_or_default()
}

/// A path without its generic arguments: `std::vec::Vec::<u8>` is `std::vec::Vec`.
pub(crate) fn type_head(name: &str) -> &str {
    let head = name.split('<').next().unwrap_or(name).trim();
    head.strip_suffix("::").unwrap_or(head)
}

/// The path of a standard library item below its crate: `std::vec::Vec` is
/// `vec::Vec`. `None` for a path that does not start in the standard library.
pub(crate) fn std_path(head: &str) -> Option<&str> {
    ["std::", "core::", "alloc::"].iter().find_map(|c| head.strip_prefix(c))
}

/// The types a crate declares, and the shapes they give.
pub(crate) struct Layouts<'a> {
    structs: BTreeMap<&'a str, &'a spec::StructDef>,
    enums: BTreeMap<&'a str, &'a spec::EnumDef>,
    memo: RefCell<BTreeMap<String, Shape>>,
}

/// The declaration a path names.
enum Declared<'a> {
    Struct(&'a str, &'a spec::StructDef),
    Enum(&'a str, &'a spec::EnumDef),
}

impl<'a> Layouts<'a> {
    pub(crate) fn new(specs: &'a Specs) -> Layouts<'a> {
        let structs = specs.structs.values().map(|d| (d.key.as_str(), d)).collect();
        // A module's enum is also listed under its bare name when that is unique.
        // The two are one declaration, so only the full path is kept.
        let enums = specs
            .enums
            .iter()
            .filter(|(k, d)| !specs.enums.iter().any(|(p, o)| is_path_suffix(p, k) && o == *d))
            .map(|(k, d)| (k.as_str(), d))
            .collect();
        Layouts { structs, enums, memo: RefCell::default() }
    }

    /// The declaration `path` names, or `None` when it fits none or more than one.
    ///
    /// rustc prints a type by its shortest crate-unique path, so a path matches a
    /// declaration whose full path ends with it.
    fn declared(&self, path: &str) -> Result<Option<Declared<'a>>, ()> {
        if std_path(path).is_some() {
            return Ok(None);
        }
        let mut hit = None;
        let structs = self.structs.iter().map(|(k, d)| (*k, Declared::Struct(k, d)));
        let enums = self.enums.iter().map(|(k, d)| (*k, Declared::Enum(k, d)));
        for (key, decl) in structs.chain(enums) {
            if key == path {
                return Ok(Some(decl));
            }
            if is_path_suffix(key, path) {
                if hit.is_some() {
                    return Err(());
                }
                hit = Some(decl);
            }
        }
        Ok(hit)
    }

    /// True when the crate declares a type `path` could name.
    pub(crate) fn declares(&self, path: &str) -> bool {
        !matches!(self.declared(path), Ok(None))
    }

    /// The shape of a type as the dump prints it.
    pub(crate) fn shape(&self, ty: &Ty) -> Shape {
        if let Some(int) = Int::of(ty) {
            return Shape::Int(int);
        }
        match ty {
            Ty::Bool => Shape::Bool,
            Ty::Unit => Shape::Record(Rc::new(RecordDef::tuple(Vec::new()))),
            Ty::Tuple(ts) => Shape::Record(Rc::new(RecordDef::tuple(ts.clone()))),
            Ty::Array(elem, n) => Shape::Array((**elem).clone(), *n),
            Ty::Slice(elem) => Shape::Slice((**elem).clone()),
            Ty::Ref { to, mutable } => Shape::Pointer { to: (**to).clone(), mutable: *mutable },
            Ty::Ptr(to) => Shape::Pointer { to: (**to).clone(), mutable: true },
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

    fn named(&self, name: &str) -> Shape {
        let head = type_head(name);
        let args = type_args(name);
        match self.declared(head) {
            Err(()) => Shape::Opaque(name.to_string()),
            Ok(Some(Declared::Struct(path, def))) => {
                let Some(params) = &def.params else { return Shape::Opaque(name.to_string()) };
                let fields = def.fields.iter().map(|(n, ty)| Field {
                    // A tuple struct's fields are listed by position.
                    name: n.parse::<u32>().is_err().then(|| n.clone()),
                    ty: self.field_ty(ty, path, params, &args),
                });
                let fields = fields.collect();
                Shape::Record(Rc::new(RecordDef { name: path.to_string(), fields }))
            }
            Ok(Some(Declared::Enum(path, def))) => {
                let variants = def.variants.iter().map(|(n, tys, d)| VariantDef {
                    name: n.clone(),
                    discriminant: *d,
                    payload: Rc::new(RecordDef::tuple(
                        tys.iter().map(|t| self.field_ty(t, path, &[], &[])).collect(),
                    )),
                });
                let variants = variants.collect();
                Shape::Enum(Rc::new(EnumDef { name: path.to_string(), variants }))
            }
            Ok(None) => Self::standard(head, &args).unwrap_or(Shape::Opaque(name.to_string())),
        }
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
            ("ops::ControlFlow" | "ControlFlow", [b, rest @ ..]) => {
                let cont = rest.first().cloned().unwrap_or(Ty::Unit);
                Shape::Enum(EnumDef::control_flow(b.clone(), cont))
            }
            ("vec::Vec" | "Vec", [t]) => Shape::Vec(t.clone()),
            ("string::String" | "String", []) => Shape::String,
            ("str", []) => Shape::Str,
            ("boxed::Box" | "Box", [t]) => Shape::Box(t.clone()),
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

    /// Whether an `impl` block covers a printed type:
    /// `Some(true)` when it names the type itself, `Some(false)` when a parameter
    /// stands for some of it, `None` when it is for another type.
    pub(crate) fn covers(&self, block: &ImplBlock, ty: &Ty) -> Option<bool> {
        let here = match block.module.as_str() {
            "" => "_".to_string(),
            module => format!("{module}::_"),
        };
        let owner = self.field_ty(&Ty::parse(&block.ty), &here, &[], &[]);
        self.unify(&owner, &block.params, ty)
    }

    fn unify(&self, owner: &Ty, params: &[String], ty: &Ty) -> Option<bool> {
        let all = |xs: &[Ty], ys: &[Ty]| {
            let zipped = xs.iter().zip(ys).map(|(x, y)| self.unify(x, params, y));
            (xs.len() == ys.len()).then(|| zipped.collect::<Option<Vec<bool>>>())?
        };
        let exact = |parts: Vec<bool>| parts.iter().all(|e| *e);
        match (owner, ty) {
            (Ty::Other(o), _) if params.contains(o) => Some(false),
            (Ty::Other(o), Ty::Other(t)) => {
                let same = self.same_head(type_head(o), type_head(t));
                same.then(|| all(&type_args(o), &type_args(t)).map(exact))?
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) => all(xs, ys).map(exact),
            (Ty::Array(x, n), Ty::Array(y, m)) if n == m => self.unify(x, params, y),
            (Ty::Slice(x), Ty::Slice(y)) | (Ty::Ptr(x), Ty::Ptr(y)) => self.unify(x, params, y),
            (Ty::Ref { to: x, mutable: m }, Ty::Ref { to: y, mutable: n }) if m == n => {
                self.unify(x, params, y)
            }
            (x, y) => (x == y).then_some(true),
        }
    }

    /// Two paths naming one type. Each is resolved to its declaration first, so an
    /// import's short name meets the full path; a library type may be spelled bare.
    pub(crate) fn same_head(&self, a: &str, b: &str) -> bool {
        let key = |p: &str| match self.declared(p) {
            Ok(Some(Declared::Struct(k, _) | Declared::Enum(k, _))) => Ok(Some(k.to_string())),
            Ok(None) => Ok(None),
            Err(()) => Err(()),
        };
        match (key(a), key(b)) {
            (Ok(Some(x)), Ok(Some(y))) => x == y,
            (Ok(None), Ok(None)) => {
                let (x, y) = (std_path(a).unwrap_or(a), std_path(b).unwrap_or(b));
                x == y || is_path_suffix(x, y) || is_path_suffix(y, x)
            }
            _ => false,
        }
    }

    /// A field's type, as the source of the item at `owner` spells it.
    ///
    /// The name is looked up from the module that declares the item, and a generic
    /// parameter becomes the argument the value's own type gives it.
    fn field_ty(&self, ty: &Ty, owner: &str, params: &[String], args: &[Ty]) -> Ty {
        let go = |t: &Ty| Box::new(self.field_ty(t, owner, params, args));
        match ty {
            Ty::Tuple(ts) => {
                Ty::Tuple(ts.iter().map(|t| self.field_ty(t, owner, params, args)).collect())
            }
            Ty::Array(t, n) => Ty::Array(go(t), *n),
            Ty::Slice(t) => Ty::Slice(go(t)),
            Ty::Ref { to, mutable } => Ty::Ref { to: go(to), mutable: *mutable },
            Ty::Ptr(t) => Ty::Ptr(go(t)),
            Ty::Other(name) => {
                if let Some(i) = params.iter().position(|p| p == name) {
                    return args.get(i).cloned().unwrap_or(Ty::Other(format!("?{name}")));
                }
                let head = type_head(name);
                let inner: Vec<String> = type_args(name)
                    .iter()
                    .map(|t| ty_label(&self.field_ty(t, owner, params, args)))
                    .collect();
                let head = self.source_path(head, owner);
                match inner.is_empty() {
                    true => Ty::Other(head),
                    false => Ty::Other(format!("{head}<{}>", inner.join(", "))),
                }
            }
            other => other.clone(),
        }
    }

    /// The crate path of a type name written in the module that declares `owner`.
    fn source_path(&self, name: &str, owner: &str) -> String {
        let module = owner.rsplit_once("::").map(|(m, _)| m);
        let join = |m: Option<&str>, n: &str| match m {
            Some(m) if !m.is_empty() => format!("{m}::{n}"),
            _ => n.to_string(),
        };
        let path = if let Some(rest) = name.strip_prefix("crate::") {
            rest.to_string()
        } else if let Some(rest) = name.strip_prefix("self::") {
            join(module, rest)
        } else if let Some(rest) = name.strip_prefix("super::") {
            join(module.and_then(|m| m.rsplit_once("::")).map(|(p, _)| p), rest)
        } else {
            name.to_string()
        };
        // The declaring module's own item wins over a same-named one elsewhere.
        let local = join(module, &path);
        if self.structs.contains_key(local.as_str()) || self.enums.contains_key(local.as_str()) {
            return local;
        }
        path
    }
}

impl RecordDef {
    fn range(name: &str, t: &Ty, fields: &[&str]) -> RecordDef {
        let field = |n: &&str| Field { name: Some(n.to_string()), ty: t.clone() };
        let mut fields: Vec<Field> = fields.iter().map(field).collect();
        if name == "RangeInclusive" {
            fields.push(Field { name: Some("exhausted".into()), ty: Ty::Bool });
        }
        RecordDef { name: format!("std::ops::{name}"), fields }
    }

    /// True for a type of the standard library.
    pub(crate) fn is_std(&self) -> bool {
        self.name.starts_with("std::")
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
    if let Some(int) = Int::of(ty) {
        return int.name().to_string();
    }
    match ty {
        Ty::Bool => "bool".into(),
        Ty::U128 => "u128".into(),
        Ty::I128 => "i128".into(),
        Ty::Unit => "()".into(),
        Ty::Never => "!".into(),
        Ty::Ref { to, mutable: true } => format!("&mut {}", ty_label(to)),
        Ty::Ref { to, mutable: false } => format!("&{}", ty_label(to)),
        Ty::Ptr(to) => format!("*mut {}", ty_label(to)),
        Ty::Tuple(ts) => {
            let parts: Vec<String> = ts.iter().map(ty_label).collect();
            match parts.as_slice() {
                [one] => format!("({one},)"),
                _ => format!("({})", parts.join(", ")),
            }
        }
        Ty::Array(inner, n) => format!("[{}; {n}]", ty_label(inner)),
        Ty::Slice(inner) => format!("[{}]", ty_label(inner)),
        Ty::Other(s) => s.clone(),
        _ => unreachable!("every integer type is an `Int`"),
    }
}
