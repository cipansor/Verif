//! Turning a counterexample into a `#[test]`.

use crate::mir::exec::layout::{CellKind, Counted, EnumDef, Field, Layouts, Shape};
use crate::mir::link::nested::{IMPL, shown};
use crate::mir::parse::path::{split_last, type_args, type_head};
use crate::mir::parse::{Len, Real, Ty};
use crate::mir::spec::Specs;
use crate::mir::spec::krate::{Owner, Param, SourceFn, TraitId, TraitRef};
use crate::mir::verify::report::{FileReport, FnOutcome};
use std::collections::BTreeSet;

/// Emit a `#[test]` that calls a function on the input that makes it panic.
///
/// The test fails for as long as the function panics there, and passes once it is fixed.
/// `profile` is the Cargo profile the crate was checked under: a panic can be there in one
/// and not in another.
///
/// Only a panic becomes a test. A postcondition that fails would have to be written again
/// in Rust.
pub fn emit_test_source(
    specs: &Specs,
    report: &FileReport,
    name: &str,
    profile: &str,
) -> Result<String, String> {
    let outcome = report.outcomes.iter().find(|(n, _)| n == name).map(|(_, o)| o);
    let Some(FnOutcome::Failed { kind, detail, .. }) = outcome else {
        return Err(match outcome {
            Some(o) => format!("`{name}` has no counterexample to reproduce: {o}"),
            None => format!("`{name}` was not checked"),
        });
    };
    if !kind.starts_with("panic") {
        return Err(format!(
            "`{name}` failed on `{kind}`, not a panic; a non-panic failure has no call \
             to reproduce, so it is not emitted as a test"
        ));
    }
    if detail.contains(", and ") {
        return Err(format!("the counterexample of `{name}` has more values than are shown"));
    }
    let input = Input { layouts: Layouts::new(&specs.krate), values: assignments(detail) };
    let (f, call) = called(specs, &input.layouts, name)?;
    let params = f.params.as_deref().ok_or("its parameters could not be read")?;
    let (before, args) = input.arguments(params)?;
    if let Some(what) = [&call, &args].into_iter().find_map(|text| out_of_reach(specs, text)) {
        return Err(format!(
            "`{name}` needs `{what}`, which is declared in the body of a function, where no test \
             can name it"
        ));
    }
    let test: String =
        name.chars().map(|c| if c.is_alphanumeric() || c == '_' { c } else { '_' }).collect();
    // `cargo test` builds with the `test` profile, whose settings can be other ones.
    Ok(format!(
        "#[test]\nfn {test}_reproduces_the_counterexample() {{\n    \
         // `verif` refuted `{name}` under the `{profile}` profile: {kind} at `{detail}`.\n    \
         // While the bug exists this call panics, so the test fails; fix the\n    \
         // function and it passes.\n    \
         // Replay it with `cargo test --profile {profile}`: the profile decides whether\n    \
         // the panic exists.\n    \
         {before}let _ = {call}({args});\n}}\n"
    ))
}

/// The first path in some Rust that goes through a function.
fn out_of_reach(specs: &Specs, text: &str) -> Option<String> {
    let krate = &specs.krate;
    let is_function = |path: &str| {
        path.starts_with(IMPL)
            || krate.fns_named(split_last(path).1).iter().any(|&f| krate.fns[f].path == path)
    };
    text.split("crate::").skip(1).find_map(|rest| {
        let is_part = |c: char| c.is_alphanumeric() || matches!(c, '_' | ':' | '#');
        let path = &rest[..rest.find(|c| !is_part(c)).unwrap_or(rest.len())];
        let mut within = path.match_indices("::").map(|(at, _)| &path[..at]);
        within.any(is_function).then(|| shown(path, krate))
    })
}

/// The function that a report calls `name`, and how to call it from anywhere in the crate.
fn called<'a>(
    specs: &'a Specs,
    layouts: &Layouts<'_>,
    name: &str,
) -> Result<(&'a SourceFn, String), String> {
    let krate = &specs.krate;
    let named = krate.fns_named(split_last(name).1).iter().map(|&i| &krate.fns[i]);
    let mut hits = named.filter_map(|f| match f.owner {
        Owner::Free => (f.path == name).then(|| (f, format!("crate::{}", f.path))),
        Owner::Impl(i) => {
            let of = krate.impls.get(i)?;
            let whole = |t: &TraitRef| format!("<{} as {}>::{}", of.ty.label(), t.path, f.name);
            let known = f.name == name
                || format!("{}::{}", of.label, f.name) == name
                || of.of.as_ref().is_some_and(|t| whole(t) == name);
            // What the parameters of the `impl` are is for the compiler to find out.
            let ty = |t: &Ty| match t {
                Ty::Other(n) if layouts.declares(type_head(n)) => {
                    let args = vec!["_"; type_args(n).len()].join(", ");
                    let args = if args.is_empty() { args } else { format!("<{args}>") };
                    format!("crate::{}{args}", type_head(n))
                }
                t => t.label(),
            };
            let call = match &of.of {
                Some(t) => {
                    let path = match &t.id {
                        TraitId::Local(t) => format!("crate::{}", krate.traits[*t].path),
                        TraitId::External(path) => in_core(path),
                        TraitId::Unknown => t.path.clone(),
                    };
                    let args: Vec<String> = match of.params.is_empty() {
                        true => t.args.iter().map(ty).collect(),
                        false => t.args.iter().map(|_| "_".into()).collect(),
                    };
                    let args = args.join(", ");
                    let args = if args.is_empty() { args } else { format!("<{args}>") };
                    format!("<{} as {path}{args}>::{}", ty(&of.ty), f.name)
                }
                None => format!("<{}>::{}", ty(&of.ty), f.name),
            };
            known.then_some((f, call))
        }
        Owner::Trait(_) => None,
    });
    match (hits.next(), hits.next()) {
        (Some(hit), None) => Ok(hit),
        _ => Err(format!(
            "`{name}` is not one function of this crate, so how to call it is not known"
        )),
    }
}

/// The path of a trait for a crate that may be without `std`.
fn in_core(path: &str) -> String {
    let rest = path.strip_prefix("std::").filter(|p| {
        let here = ["cmp", "clone", "convert", "default", "fmt", "hash", "iter", "ops", "str"];
        here.contains(&p.split("::").next().unwrap_or(""))
    });
    rest.map_or(path.to_string(), |rest| format!("core::{rest}"))
}

/// `a = 1, e is B` as `(a, 1)` and `(e, B)`.
fn assignments(detail: &str) -> Vec<(&str, &str)> {
    let one = |p| str::split_once(p, " = ").or_else(|| p.split_once(" is "));
    detail.split(", ").filter_map(one).collect()
}

/// The two that `` `a` and `b` are one `` is about.
fn pair(label: &str) -> Option<[&str; 2]> {
    let (a, b) = label.strip_prefix('`')?.strip_suffix("` are one")?.split_once("` and `")?;
    Some([a, b])
}

/// The most elements that a test writes down.
const MAX_WRITTEN: u64 = 256;

/// The most `Rc`s that a test makes of one thing.
const MAX_FORGOTTEN: u64 = 1_000_000;

/// A counterexample: each part of the arguments that matters, by the name that the report
/// has for it. What is not there was checked as 0, `false` or the first variant.
struct Input<'a> {
    layouts: Layouts<'a>,
    values: Vec<(&'a str, &'a str)>,
}

impl Input<'_> {
    fn value(&self, label: &str) -> Option<&str> {
        self.values.iter().find(|(n, _)| *n == label).map(|(_, v)| *v)
    }

    /// The first of the arguments that are a `&` to the same cell as this one, if there is
    /// another one.
    fn same_as<'n>(&'n self, name: &'n str) -> Option<&'n str> {
        let known = self.values.iter().filter(|(_, v)| *v == "true");
        let pairs: Vec<[&str; 2]> = known.filter_map(|(label, _)| pair(label)).collect();
        let mut all = BTreeSet::from([name]);
        for _ in &pairs {
            let with = pairs.iter().filter(|p| p.iter().any(|n| all.contains(n)));
            let with: Vec<&str> = with.flatten().copied().collect();
            all.extend(with);
        }
        all.first().copied().filter(|_| all.len() > 1)
    }

    /// What a call is given, and what has to be there before it.
    fn arguments(&self, params: &[Param]) -> Result<(String, String), String> {
        let (mut args, mut before) = (Vec::new(), String::new());
        for p in params {
            let what =
                p.name.as_ref().ok_or("a parameter without a name has no value to look up")?;
            let Some(first) = self.same_as(what) else {
                args.push(self.write(&p.ty, what)?);
                continue;
            };
            // It is one cell, or what one `Rc` leads to.
            let is_it = |n: &&String| self.same_as(n) == Some(first);
            let same = || params.iter().filter(|p| p.name.as_ref().filter(is_it).is_some());
            let is_owned = |p: &&Param| self.shared(&p.ty).is_some();
            let is_lent = !same().all(|p| is_owned(&p));
            if first == *what {
                // What is behind a `&` can be what an `Rc` leads to, and not the other way round.
                let of = match same().find_map(|p| self.shared(p.ty.referent())) {
                    Some(rc) => {
                        let names = same().filter_map(|p| p.name.as_deref()).collect();
                        let has = same().filter(is_owned).count() as u64 + is_lent as u64;
                        self.write_shared(&rc, names, has)?
                    }
                    None => self.write(p.ty.referent(), what)?,
                };
                before += &format!("let the_{what} = {of};\n    ");
            }
            // The last one can be the one that is there.
            let last = same().filter(is_owned).last().filter(|_| !is_lent);
            args.push(match is_owned(&p) {
                true if last.is_some_and(|l| l.name == p.name) => format!("the_{first}"),
                true => format!("the_{first}.clone()"),
                false => format!("&the_{first}"),
            });
        }
        Ok((before, args.join(", ")))
    }

    /// The part `label` of the arguments, as an expression of type `ty`.
    fn write(&self, ty: &Ty, label: &str) -> Result<String, String> {
        let cannot =
            || Err(format!("`{label}` is a `{}`, which cannot be written down", ty.label()));
        Ok(match self.layouts.shape(ty) {
            Shape::Int(_) | Shape::Float(_) | Shape::Bool => {
                return scalar(ty, self.value(label)).map_or_else(cannot, Ok);
            }
            Shape::Record(def) if def.is_non_zero() => {
                let x = self.write(&def.fields[0].ty, &format!("{label}.0"))?;
                format!("core::num::NonZero::new({x}).unwrap()")
            }
            Shape::Record(def) if def.is_duration() => {
                let part =
                    |k: usize, name| self.write(&def.fields[k].ty, &format!("{label}.{name}"));
                format!("core::time::Duration::new({}, {})", part(0, "secs")?, part(1, "nanos")?)
            }
            Shape::Record(def) if def.is_layout() => {
                let part =
                    |k: usize, name| self.write(&def.fields[k].ty, &format!("{label}.{name}"));
                let (size, align) = (part(0, "size")?, part(1, "align")?);
                format!("core::alloc::Layout::from_size_align({size}, {align}).unwrap()")
            }
            Shape::Record(def) if def.is_shared() => match self.shared(ty) {
                Some(rc) => self.write_shared(&rc, vec![label], 1)?,
                None => return cannot(),
            },
            Shape::Record(def) if def.name.starts_with("std::") => return cannot(),
            Shape::Record(def) => {
                let label = |i: usize, f: &Field| match &f.name {
                    Some(n) => format!("{label}.{n}"),
                    None => format!("{label}.{i}"),
                };
                let fields = self.fields(&def.fields, label)?;
                let name =
                    if def.name.is_empty() { "".into() } else { format!("crate::{}", def.name) };
                match (name.as_str(), &def.fields[..]) {
                    ("", [_]) => format!("({fields},)"),
                    (name, []) if !name.is_empty() => format!("{name} {{}}"),
                    (name, [Field { name: Some(_), .. }, ..]) => format!("{name} {{ {fields} }}"),
                    (name, _) => format!("{name}({fields})"),
                }
            }
            Shape::Enum(def) => self.variant(&def, label)?,
            Shape::Array(elem, Len::Is(n)) => format!("[{}]", self.elements(&elem, n, label)?),
            Shape::Vec(elem) => format!("vec![{}]", self.elements(&elem, self.len(label)?, label)?),
            Shape::String => format!("String::from({})", self.text(label)?),
            Shape::Box(to) => format!("Box::new({})", self.write(&to, label)?),
            Shape::Iter { elem, mutable } => {
                let method = if mutable { "iter_mut" } else { "iter" };
                format!("[{}].{method}()", self.elements(&elem, self.len(label)?, label)?)
            }
            Shape::Chars => format!("{}.chars()", self.text(label)?),
            Shape::Pointer { .. } if matches!(ty, Ty::Ptr { .. }) => return cannot(),
            Shape::Pointer { to, mutable, .. } => {
                let mark = if mutable { "&mut " } else { "&" };
                match self.layouts.shape(&to) {
                    Shape::Slice(elem) => {
                        format!("{mark}[{}]", self.elements(&elem, self.len(label)?, label)?)
                    }
                    Shape::Str if !mutable => self.text(label)?,
                    _ => format!("{mark}{}", self.write(&to, label)?),
                }
            }
            Shape::Opaque(_) => match self.layouts.cell(ty) {
                Some(of) if of.is_atomic() => return cannot(),
                Some(of) if of.counts() => self.ref_cell(&of.of, label)?,
                Some(of) => {
                    let name = if of.kind == CellKind::Raw { "UnsafeCell" } else { "Cell" };
                    format!("core::cell::{name}::new({})", self.write(&of.of, label)?)
                }
                None => return cannot(),
            },
            Shape::Slice(_) | Shape::Str | Shape::Array(..) => return cannot(),
        })
    }

    /// An `Rc` or an `Arc`.
    fn shared(&self, ty: &Ty) -> Option<Counted> {
        self.layouts.counted(ty).filter(|of| !of.weak)
    }

    /// One that the function knows by these names, and of which the test has some itself. There
    /// can be others that nobody drops, and `Weak`s.
    fn write_shared(&self, rc: &Counted, names: Vec<&str>, has: u64) -> Result<String, String> {
        let name = if rc.atomic { "std::sync::Arc" } else { "std::rc::Rc" };
        let known = |n: &&&str| self.values.iter().any(|(l, _)| l.starts_with(**n));
        let label = names.iter().find(known).or(names.first()).copied().unwrap_or("");
        let new = match self.layouts.shape(&rc.of) {
            Shape::Str => format!("{name}::from({})", self.text(label)?),
            Shape::Slice(elem) => {
                format!("{name}::from(vec![{}])", self.elements(&elem, self.len(label)?, label)?)
            }
            _ => format!("{name}::new({})", self.write(&rc.of, label)?),
        };
        let mut more = String::new();
        let other = if rc.atomic { "other `Arc`" } else { "other `Rc`" };
        for (what, has, how) in [(other, has - 1, "clone"), ("`Weak`", 0, "downgrade")] {
            let count = |n: &&str| {
                self.value(&format!("how many {what}s there are of `{n}`"))?.parse::<u64>().ok()
            };
            let all = names.iter().filter_map(count).max().unwrap_or(0);
            if all > MAX_FORGOTTEN {
                return Err(format!("there would have to be {all} {what}s of `{label}`"));
            }
            let n = all.saturating_sub(has);
            if n > 0 {
                more += &format!("for _ in 0..{n} {{ core::mem::forget({name}::{how}(&it)); }} ");
            }
        }
        Ok(match more.is_empty() {
            true => new,
            false => format!("{{ let it = {new}; {more}it }}"),
        })
    }

    /// A `RefCell`, which can be borrowed already. How often does not matter: a function that is
    /// given a `&` to it cannot tell, and gives none of those borrows back.
    fn ref_cell(&self, of: &Ty, label: &str) -> Result<String, String> {
        let new = format!("core::cell::RefCell::new({})", self.write(of, label)?);
        let is_mut = self.value(&format!("`{label}` is borrowed as mutable")) == Some("true");
        let times = self.value(&format!("how often `{label}` is borrowed")).unwrap_or("0");
        let borrow = match (is_mut, times) {
            (false, "0") => return Ok(new),
            (false, _) => "borrow",
            (true, _) => "borrow_mut",
        };
        Ok(format!("{{ let cell = {new}; core::mem::forget(cell.{borrow}()); cell }}"))
    }

    fn fields(
        &self,
        fields: &[Field],
        label: impl Fn(usize, &Field) -> String,
    ) -> Result<String, String> {
        let one = |(i, f): (usize, &Field)| {
            let value = self.write(&f.ty, &label(i, f))?;
            Ok(f.name.as_ref().map_or(value.clone(), |n| format!("{n}: {value}")))
        };
        Ok(fields.iter().enumerate().map(one).collect::<Result<Vec<_>, String>>()?.join(", "))
    }

    fn variant(&self, def: &EnumDef, label: &str) -> Result<String, String> {
        let is = |name| def.variants.iter().find(|v| v.name == name);
        let v = self.value(label).map_or(def.variants.first(), is);
        let v = v.ok_or_else(|| format!("`{label}` has a type without a value"))?;
        // Those of the standard library that are modelled are in the prelude, but for one.
        let path = match (def.is_std(), v.name.as_str()) {
            (true, "Less" | "Equal" | "Greater") => format!("core::cmp::Ordering::{}", v.name),
            (true, "Some" | "None" | "Ok" | "Err") => v.name.clone(),
            (true, _) => {
                return Err(format!("`{label}` is a `{}`, which cannot be written down", def.name));
            }
            (false, _) => format!("crate::{}::{}", def.name, v.name),
        };
        let fields = self.fields(&v.payload.fields, |k, _| match k {
            0 => format!("{label}.{}", v.name),
            k => format!("{label}.{}.{k}", v.name),
        })?;
        Ok(match &v.payload.fields[..] {
            [] => path,
            [Field { name: Some(_), .. }, ..] => format!("{path} {{ {fields} }}"),
            _ => format!("{path}({fields})"),
        })
    }

    /// The length of a sequence, which has at least the elements that are known.
    fn len(&self, label: &str) -> Result<u64, String> {
        let index =
            |n: &str| n.strip_prefix(label)?.strip_prefix('[')?.split(']').next()?.parse().ok();
        let known =
            self.values.iter().filter_map(|(n, _)| index(n)).max().map_or(0, |k: u64| k + 1);
        let len = self.value(&format!("{label}.len()")).and_then(|v| v.parse().ok());
        Ok(len.unwrap_or(known))
    }

    fn elements(&self, elem: &Ty, len: u64, label: &str) -> Result<String, String> {
        if len > MAX_WRITTEN {
            return Err(format!("`{label}` has {len} elements, which is too many for a test"));
        }
        let all: Result<Vec<_>, _> =
            (0..len).map(|k| self.write(elem, &format!("{label}[{k}]"))).collect();
        Ok(all?.join(", "))
    }

    /// A string, whose bytes are what the counterexample has.
    fn text(&self, label: &str) -> Result<String, String> {
        let len = self.len(label)?;
        if len > MAX_WRITTEN {
            return Err(format!("`{label}` has {len} bytes, which is too many for a test"));
        }
        let byte = |k| self.value(&format!("{label}[{k}]")).map_or(Some(0), |v| v.parse().ok());
        let bytes: Option<Vec<u8>> = (0..len).map(byte).collect();
        let text = bytes.and_then(|b| String::from_utf8(b).ok());
        text.map(|t| format!("{t:?}")).ok_or_else(|| format!("`{label}` is not text"))
    }
}

/// A number, `bool` or `char` as the report prints it, or what one that is not there was
/// checked as. The literal has no suffix and takes the type of where it is written.
pub(super) fn scalar(ty: &Ty, shown: Option<&str>) -> Option<String> {
    if let Some(real) = Real::of(ty) {
        let (name, shown) = (real.name(), shown.unwrap_or("0.0"));
        return Some(match shown {
            "inf" => format!("{name}::INFINITY"),
            "-inf" => format!("{name}::NEG_INFINITY"),
            "NaN" => format!("{name}::NAN"),
            shown => match shown.strip_prefix("NaN (").and_then(|n| n.strip_suffix(')')) {
                Some(bits) => format!("{name}::from_bits({bits})"),
                None => real.literal(shown).map(|_| shown.to_string())?,
            },
        });
    }
    let (any, ok): (_, fn(&str) -> bool) = match ty {
        Ty::Bool => ("false", |v| matches!(v, "true" | "false")),
        Ty::Char => ("'\\0'", |v| v.starts_with('\'')),
        ty if ty.width().is_some() => {
            ("0", |v| v.parse::<i128>().is_ok() || v.parse::<u128>().is_ok())
        }
        _ => return None,
    };
    Some(shown.unwrap_or(any)).filter(|v| ok(v)).map(String::from)
}
