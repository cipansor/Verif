//! Methods of `Iterator` that are run as the loops they are, those of what [walkers] there are,
//! and `==` of what holds values that somebody wrote a `PartialEq` for.
//!
//! [walkers]: crate::mir::exec::walkers

use crate::mir::exec::budget::DEFAULT_INLINE_DEPTH;
use crate::mir::exec::call::{Call, Returns, TOO_DEEP};
use crate::mir::exec::callee::{CalleeName, Resolved};
use crate::mir::exec::layout::{Shape, ty_label};
use crate::mir::exec::machine::{Machine, Stuck};
use crate::mir::exec::state::{Frame, State};
use crate::mir::exec::value::Value;
use crate::mir::exec::walkers::walker_named;
use crate::mir::link::{Bindings, library};
use crate::mir::parse::path::{std_path, type_args, type_head};
use crate::mir::parse::{Int, Ty};
use crate::smt;
use std::collections::BTreeSet;

/// A body of the library with what its parameters are, and what it is given.
type Written = (String, Bindings, Vec<Value>);

/// What it is that `up_to` leaves open.
const COUNTED: &str = "what `take` and `enumerate` count of an iterator that goes on after its end";
/// The same in `retain`.
const DROPPED: &str = "whether `retain` drops one before it asks about the next";

/// What asks for one item after the other, and nothing else.
const ASKS_ONE_BY_ONE: [&str; 10] = [
    "any",
    "all",
    "find",
    "find_map",
    "position",
    "nth",
    "size_hint",
    "try_fold",
    "try_for_each",
    "rfind",
];

/// What a function that `?` can stand behind gives where it goes on, how the names of the bodies
/// about it end, and what it gives where it stops, if that has a type.
fn tried(ret: &Ty, shape: &Shape) -> Option<(Ty, &'static str, Option<Ty>)> {
    let Shape::Enum(def) = shape else { return None };
    let args = type_args(&ty_label(ret));
    let mut args = args.into_iter();
    match def.name.as_str() {
        "std::option::Option" => Some((args.next()?, "option", None)),
        "std::result::Result" => {
            let goes_on = args.next()?;
            Some((goes_on, "result", Some(args.next()?)))
        }
        "std::ops::ControlFlow" => {
            let stops = args.next()?;
            Some((args.next().unwrap_or(Ty::Unit), "flow", Some(stops)))
        }
        _ => None,
    }
}

/// Whether nobody can tell how far an iterator of this type went: it calls nothing, and is not only
/// lent. That is for the library to choose where the answer is known before the end. Since there
/// are more items on one side than on the other `eq` may look at none, and once it did.
fn tells_nobody(ty: &Ty) -> bool {
    let name = ty_label(ty);
    !name.contains("{closure@") && !name.contains("fn(") && !is_lent(ty)
}

/// Whether an iterator goes over one that is there after it.
fn is_lent(ty: &Ty) -> bool {
    ty_label(ty).contains("&mut ")
}

/// The first argument of a type that has one.
fn first(ty: &Ty) -> Option<Ty> {
    type_args(&ty_label(ty)).into_iter().next()
}

impl<'a> Machine<'_, 'a> {
    /// Answer a call of a method that comes with `Iterator`, or of one of an iterator of the
    /// library that is run, by running it. `None` for any other, and where it is not known what
    /// the iterator gives.
    pub(super) fn run_of_library(
        &mut self,
        st: &State,
        c: &Call,
    ) -> Option<Result<Returns, Stuck>> {
        // A contract says a value, and what a loop leaves of one is any that it can have.
        if self.owed.is_some() || self.exact || self.out_of_budget() {
            return None;
        }
        let path = CalleeName::parse(&c.name);
        let (name, bindings, args) = match &path.trait_path {
            Some(_) if path.is_std_trait(self.env, "IntoIterator") => {
                let is_run = self.cx.layouts.is_run(path.self_ty.as_ref()?);
                let it = c.args.first().filter(|_| is_run && path.method == "into_iter")?;
                return Some(Ok(vec![(st.clone(), it.clone())]));
            }
            Some(_) if path.is_std_trait(self.env, "Iterator") => match path.method.as_str() {
                "next" => self.next_of(&path, c)?,
                "by_ref" => {
                    self.cx.layouts.is_run(path.self_ty.as_ref()?).then_some(())?;
                    return Some(Ok(vec![(st.clone(), c.args.first()?.clone())]));
                }
                _ => self.adapted(&path, c).or_else(|| self.consumed(&path, c))?,
            },
            Some(_) if path.is_std_trait(self.env, "DoubleEndedIterator") => {
                match path.method.as_str() {
                    "next_back" => self.next_of(&path, c)?,
                    _ => self.consumed(&path, c)?,
                }
            }
            Some(_) if path.is_std_trait(self.env, "Extend") => self.extended(&path, c)?,
            Some(_) if path.is_std_trait(self.env, "ExactSizeIterator") => {
                self.length_of(&path, c)?
            }
            Some(_) if path.is_std_trait(self.env, "PartialEq") => {
                self.asks_what_is_in_it(&path, c)?
            }
            Some(_) => return None,
            None => (self.of_a_peekable(&path, c))
                .or_else(|| self.retained(&path, c))
                .or_else(|| self.made(&path, c))?,
        };
        let f = self.env.of_library(&name, bindings)?;
        // One that goes over what itself is made with a closure that goes over it.
        let is_it = |n: &&u32| self.frames.get(n).is_some_and(|g| std::ptr::eq(*g, f));
        if self.active.iter().filter(is_it).count() >= DEFAULT_INLINE_DEPTH as usize {
            return Some(Err(format!("{TOO_DEEP} at `{}`", c.name)));
        }
        let done = self.attempt(|m| m.run_body(f, args, st.clone(), c.depth + 1));
        Some(done.map_err(|(why, _)| why))
    }

    /// What a body of the library says by `up_to(n)`: a number that is no more than `n`, and which
    /// of them it is depends on what the library calls. Once an iterator gave nothing, `take` may
    /// have counted that or not, and `nth` of an `enumerate` counts all or none. That can be seen
    /// where the iterator goes on after that.
    pub(super) fn up_to(&mut self, frame: &Frame, name: &str, args: &[Value]) -> Option<Value> {
        let [most] = args else { return None };
        (name == "up_to" && library::has(frame.f)).then_some(())?;
        let most = self.cx.force(most).word()?;
        let what = if frame.f.name.contains("retain") { DROPPED } else { COUNTED };
        let any = self.cx.left_open(smt::bits(most), what.into());
        Some(Value::Word(smt::ite(smt::ult(any, most), any, most), Int::Usize))
    }

    /// `next` or `next_back` of an iterator of the library that is run, or of one that is only
    /// lent.
    fn next_of(&self, path: &CalleeName, c: &Call) -> Option<Written> {
        let layouts = &self.cx.layouts;
        let of = path.self_ty.as_ref()?;
        if let Ty::Ref { mutable: true, to } = of {
            let mut bindings = Bindings::from([("I".to_string(), (**to).clone())]);
            bindings.insert("Item".into(), layouts.item_of(to)?);
            return layouts.is_run(to).then(|| (path.method.clone(), bindings, c.args.clone()));
        }
        let name = ty_label(of);
        let walker = layouts.walker(&name)?;
        let args = type_args(&name);
        let bindings = layouts.bound_in(walker, &args)?;
        // These ask what they go over with another method than `next`.
        let asks: &[&str] = match (walker.name, path.method.as_str()) {
            ("Filter" | "SkipWhile", "next") => &["find"],
            ("Filter", _) => &["rfind"],
            ("FilterMap", "next") => &["find_map"],
            _ => &[],
        };
        if !asks.is_empty() && layouts.overrides(&args[0], asks) {
            return None;
        }
        let kept = match walker.name {
            "Fuse" | "Flatten" if layouts.is_fused(&args[0]) => "_kept",
            "FlatMap" if layouts.is_fused(&args[0]) => "_kept",
            _ => "",
        };
        Some((format!("{}::{}{kept}", walker.name, path.method), bindings, c.args.clone()))
    }

    /// How many items there still are, or between how many.
    fn hint_of(&self, path: &CalleeName, c: &Call) -> Option<Written> {
        let layouts = &self.cx.layouts;
        let of = path.self_ty.as_ref()?;
        if let Ty::Ref { mutable: true, to } = of {
            let bindings = Bindings::from([("I".to_string(), (**to).clone())]);
            let is_run = layouts.is_run(to);
            return is_run.then(|| ("size_hint_lent".into(), bindings, c.args.clone()));
        }
        let name = ty_label(of);
        let walker = layouts.walker(&name)?;
        let bindings = layouts.bound_in(walker, &type_args(&name))?;
        // That each has as many as the next one says more.
        let each = bindings.get("U").map(Ty::referent).map(|ty| layouts.shape(ty));
        let mut by = "";
        if walker.name.starts_with("Flat") {
            if matches!(each, Some(Shape::Array(..))) {
                return None;
            }
            if layouts.gives_one_at_most(bindings.get("Inner")?)? {
                by = "_one";
            }
        }
        Some((format!("{}::size_hint{by}", walker.name), bindings, c.args.clone()))
    }

    /// `ExactSizeIterator::len`.
    fn length_of(&self, path: &CalleeName, c: &Call) -> Option<Written> {
        let layouts = &self.cx.layouts;
        let of = path.self_ty.as_ref().filter(|ty| layouts.is_run(ty))?;
        // What the library makes of another iterator can ask that for its own.
        if path.method != "len" || layouts.overrides(of, &["len"]) {
            return None;
        }
        Some(("len".into(), Bindings::from([("I".to_string(), of.clone())]), c.args.clone()))
    }

    /// `==` and `!=` of an `Option` or a `Box`, which ask what is in it. That is for one of which
    /// nothing else says what it gives: it is of a type that somebody wrote a `PartialEq` for, or
    /// that holds itself.
    fn asks_what_is_in_it(&self, path: &CalleeName, c: &Call) -> Option<Written> {
        let layouts = &self.cx.layouts;
        let of = path.self_ty.as_ref()?;
        let is_same = path.trait_args.first().is_none_or(|other| other == of);
        let is_one = is_same && matches!(path.method.as_str(), "eq" | "ne");
        let (name, item) = match layouts.shape(of) {
            Shape::Box(item) => ("Box", item),
            Shape::Enum(def) if def.name == "std::option::Option" => ("Option", first(of)?),
            _ => return None,
        };
        // Whether `!=` asks a `ne` that somebody wrote is not said.
        let has_no_ne = |s: &Shape| {
            let ty = match s {
                Shape::Record(def) => def.ty(),
                Shape::Enum(def) => def.ty(),
                _ => return true,
            };
            let ne = format!("<{} as std::cmp::PartialEq>::ne", ty_label(&ty));
            matches!(self.env.resolve(layouts, &ne), Resolved::Elsewhere)
        };
        let is_open =
            path.method == "ne" && !layouts.holds_only(&item, &mut BTreeSet::new(), &has_no_ne);
        let bindings = Bindings::from([("Item".to_string(), item)]);
        (is_one && !is_open).then(|| (format!("{name}::{}", path.method), bindings, c.args.clone()))
    }

    /// A method that makes another iterator of one.
    fn adapted(&self, path: &CalleeName, c: &Call) -> Option<Written> {
        let Shape::Record(def) = self.cx.layouts.shape(&c.ret) else { return None };
        let walker = walker_named(&def.name)?;
        let is_it = match path.method.as_str() {
            m @ ("map" | "filter" | "inspect" | "enumerate" | "rev" | "copied" | "cloned"
            | "take" | "skip" | "zip" | "chain" | "scan" | "cycle" | "peekable" | "fuse"
            | "flatten") => walker.name.eq_ignore_ascii_case(m),
            "filter_map" => walker.name == "FilterMap",
            "flat_map" => walker.name == "FlatMap",
            "map_while" => walker.name == "MapWhile",
            "take_while" => walker.name == "TakeWhile",
            "skip_while" => walker.name == "SkipWhile",
            "step_by" => walker.name == "StepBy",
            _ => false,
        };
        let mut bindings = self.cx.layouts.bound_in(walker, &def.args)?;
        if matches!(walker.name, "Zip" | "Chain") {
            bindings.insert("U".into(), path.generics.first()?.clone());
        }
        is_it.then(|| (path.method.clone(), bindings, c.args.clone()))
    }

    /// A function that makes an iterator of what is none.
    fn made(&self, path: &CalleeName, c: &Call) -> Option<Written> {
        // Resolving the name found no function that is another one.
        let is_one = matches!(std_path(&path.qualifier).unwrap_or(&path.qualifier), "iter" | "")
            && matches!(path.method.as_str(), "repeat" | "repeat_with" | "successors");
        let Shape::Record(def) = self.cx.layouts.shape(&c.ret) else { return None };
        let walker = walker_named(&def.name).filter(|_| is_one)?;
        let bindings = self.cx.layouts.bound_in(walker, &def.args)?;
        Some((path.method.clone(), bindings, c.args.clone()))
    }

    /// The methods that only a `Peekable` has.
    fn of_a_peekable(&self, path: &CalleeName, c: &Call) -> Option<Written> {
        let layouts = &self.cx.layouts;
        let name = ty_label(path.self_ty.as_ref()?);
        let walker = layouts.walker(&name).filter(|w| w.name == "Peekable")?;
        let mut bindings = layouts.bound_in(walker, &type_args(&name))?;
        let method = path.method.as_str();
        if matches!(method, "next_if" | "next_if_eq") {
            bindings.insert("F".into(), path.generics.first()?.clone());
        }
        let is_one = matches!(method, "peek" | "peek_mut" | "next_if" | "next_if_eq");
        is_one.then(|| (format!("Peekable::{method}"), bindings, c.args.clone()))
    }

    /// A method that goes over the items.
    fn consumed(&self, path: &CalleeName, c: &Call) -> Option<Written> {
        let layouts = &self.cx.layouts;
        let of = path.self_ty.clone()?;
        let method = path.method.as_str();
        let item = layouts.item_of(&of)?;
        let is_in_another = layouts.walker(&ty_label(&of)).is_some();
        if method == "size_hint" && (is_in_another || matches!(of, Ty::Ref { .. })) {
            return self.hint_of(path, c);
        }
        // What the trait says where nothing else does.
        let head = type_head(&ty_label(&of)).to_string();
        let is_from_fn = matches!(std_path(&head).unwrap_or(&head), "iter::FromFn" | "FromFn");
        if method == "size_hint" && !layouts.declares(&head) && !is_from_fn {
            return None;
        }
        // The rest go over the items with `fold`, which one iterator asks of the next, and
        // `collect` asks how many there are.
        if self.own_instead(&of, method).is_some() {
            return None;
        }
        if method == "nth" && layouts.may_go_on_in_steps(&of) {
            return None;
        }
        if let ("nth", Some(w)) = (method, layouts.walker(&ty_label(&of))) {
            if w.name == "RangeFrom" {
                let bindings = layouts.bound_in(w, &type_args(&ty_label(&of)))?;
                return Some(("RangeFrom::nth".into(), bindings, c.args.clone()));
            }
        }
        if let Some(at_once) = self.rest_at_once(&of, &item, c, method) {
            return Some(at_once);
        }
        let mut bindings = Bindings::new();
        let mut args = c.args.clone();
        let mut bind = |name: &str, ty: Ty| {
            bindings.insert(name.to_string(), ty);
        };
        let function = c.tys.get(if method.ends_with("fold") { 2 } else { 1 });
        let is_list = |ty: &Ty, of: &Ty| matches!(layouts.shape(ty), Shape::Vec(to) if to == *of);
        let name = match method {
            "sum" | "product" => {
                let int = Int::of(&c.ret)?;
                args.push(Value::Word(
                    smt::word(u128::from(method == "product"), int.width()),
                    int,
                ));
                bind("N", c.ret.clone());
                match (&item, method) {
                    (Ty::Ref { to, .. }, "sum") if **to == c.ret => "sum_behind",
                    (Ty::Ref { to, .. }, _) if **to == c.ret => "product_behind",
                    (ty, _) if *ty == c.ret => method,
                    _ => return None,
                }
            }
            "collect" => match layouts.shape(&c.ret) {
                // What says how many there are can panic, or be more than there is room for.
                Shape::Vec(to) if to == item && layouts.says_how_many(&of) => "collect_asked",
                Shape::Vec(to) if to == item => method,
                _ if layouts.says_how_many(&of) => return None,
                Shape::String => match (layouts.shape(&item), item.referent()) {
                    (Shape::Int(Int::Char), _) => "collect_chars",
                    (_, Ty::Char) => "collect_chars_behind",
                    (_, to) if matches!(layouts.shape(to), Shape::Str) => "collect_texts",
                    _ => return None,
                },
                shape => {
                    // The first item that there is none in is what comes out.
                    let (all, kind, stops) = tried(&c.ret, &shape)?;
                    let (one, of_item, at) = tried(&item, &layouts.shape(&item))?;
                    if kind != of_item || stops != at || !is_list(&all, &one) {
                        return None;
                    }
                    bind("B", one);
                    if let Some(ty) = stops {
                        bind("E", ty);
                    }
                    match kind {
                        "option" => "collect_option",
                        "result" => "collect_result",
                        _ => return None,
                    }
                }
            },
            "partition" => {
                bind("F", function?.clone());
                if !is_list(path.generics.first()?, &item) {
                    return None;
                }
                method
            }
            "unzip" => {
                let [a, b, into, other] = &path.generics[..] else { return None };
                if layouts.says_how_many(&of) || !is_list(into, a) || !is_list(other, b) {
                    return None;
                }
                bind("A", a.clone());
                bind("B", b.clone());
                method
            }
            "try_fold" | "try_for_each" => {
                bind("F", function?.clone());
                let (goes_on, kind, stops) = tried(&c.ret, &layouts.shape(&c.ret))?;
                if let Some(ty) = stops {
                    bind("E", ty);
                }
                let is_fold = method == "try_fold";
                if is_fold {
                    bind("B", goes_on);
                } else if goes_on != Ty::Unit {
                    return None;
                }
                match (is_fold, kind) {
                    (true, "option") => "try_fold_option",
                    (true, "result") => "try_fold_result",
                    (true, _) => "try_fold_flow",
                    (false, "option") => "try_for_each_option",
                    (false, "result") => "try_for_each_result",
                    (false, _) => "try_for_each_flow",
                }
            }
            "eq" => {
                let of_other = path.generics.first()?;
                let other = layouts.walked_by(of_other)?;
                let gives = layouts.item_of(&other)?;
                let is_known = tells_nobody(&of) && tells_nobody(&other);
                if !is_known || !self.has_an_order(&item) || !self.has_an_order(&gives) {
                    return None;
                }
                bind("U", of_other.clone());
                bind("J", other);
                bind("Other", gives);
                method
            }
            "is_sorted" if is_lent(&of) => return None,
            "is_sorted" if self.has_an_order(&item) => method,
            "max" | "min" if !self.has_an_order(&item) => return None,
            "count" | "last" | "max" | "min" | "nth" | "size_hint" => method,
            "fold" | "rfold" | "for_each" | "any" | "all" | "find" | "rfind" | "find_map"
            | "position" | "reduce" | "max_by" | "min_by" | "max_by_key" | "min_by_key" => {
                bind("F", function?.clone());
                match method {
                    "fold" | "rfold" => bind("B", c.ret.clone()),
                    "find_map" => bind("B", first(&c.ret)?),
                    "max_by_key" | "min_by_key" => {
                        let key = path.generics.first()?;
                        if !self.has_an_order(key) {
                            return None;
                        }
                        bind("B", key.clone());
                    }
                    _ => {}
                }
                method
            }
            _ => return None,
        };
        bind("I", of);
        bind("Item", item);
        Some((name.to_string(), bindings, args))
    }

    /// What goes over all that is left of a `Peekable` over an iterator that is not run, but known
    /// as a whole.
    fn rest_at_once(&self, of: &Ty, item: &Ty, c: &Call, method: &str) -> Option<Written> {
        let layouts = &self.cx.layouts;
        let (over, owned) = match of {
            Ty::Ref { mutable: true, to } => (&**to, ""),
            of => (of, "_owned"),
        };
        let name = ty_label(over);
        let walker = layouts.walker(&name).filter(|w| w.name == "Peekable")?;
        let args = type_args(&name);
        // An item is dropped once there is a next one.
        let is_plain = self.needs_drop(item) == Ok(false) && !layouts.is_run(args.first()?);
        if !is_plain || !matches!(method, "last" | "count") {
            return None;
        }
        let bindings = layouts.bound_in(walker, &args)?;
        Some((format!("Peekable::{method}{owned}"), bindings, c.args.clone()))
    }

    /// `Vec::retain` and `Vec::retain_mut`, of what has a destructor.
    fn retained(&self, path: &CalleeName, c: &Call) -> Option<Written> {
        let Shape::Vec(item) = self.cx.layouts.shape(path.self_ty.as_ref()?) else { return None };
        let is_one = matches!(path.method.as_str(), "retain" | "retain_mut");
        let f = path.generics.first().filter(|_| is_one)?;
        // What nobody else can see can only change by what is asked itself.
        let is_its_own = |s: &Shape| match s {
            Shape::Record(def) => !def.is_shared(),
            Shape::Opaque(_) | Shape::Pointer { .. } | Shape::Iter { .. } => false,
            _ => true,
        };
        let of_its_own = self.cx.layouts.holds_only(&item, &mut BTreeSet::new(), &is_its_own);
        let name = format!("{}{}", path.method, if of_its_own { "" } else { "_or_later" });
        let bindings = Bindings::from([("F".to_string(), f.clone()), ("Item".to_string(), item)]);
        Some((name, bindings, c.args.clone()))
    }

    /// `Vec::extend`.
    fn extended(&self, path: &CalleeName, c: &Call) -> Option<Written> {
        let layouts = &self.cx.layouts;
        let Shape::Vec(to) = layouts.shape(path.self_ty.as_ref()?) else { return None };
        let given = path.generics.first().filter(|_| path.method == "extend")?;
        let of = layouts.walked_by(given)?;
        let item = layouts.item_of(&of)?;
        let is_behind = matches!(&item, Ty::Ref { to: at, .. } if **at == to);
        let name = match (is_behind, layouts.says_how_many(&of)) {
            _ if !is_behind && item != to => return None,
            (false, false) => "extend",
            (false, true) => "extend_asked",
            (true, false) => "extend_behind",
            (true, true) => "extend_behind_asked",
        };
        let mut bindings = Bindings::from([("U".to_string(), given.clone())]);
        bindings.insert("I".into(), of);
        bindings.insert("Item".into(), item);
        bindings.insert("Out".into(), to);
        Some((name.into(), bindings, c.args.clone()))
    }

    /// A method that the crate has for an iterator, and that one of the library may ask instead of
    /// asking for one item after the other.
    fn own_instead(&self, of: &Ty, method: &str) -> Option<(String, String)> {
        let layouts = &self.cx.layouts;
        // With a compiler that lets a crate have one, all the others go over the items with it.
        if let Some(own) = layouts.own_of(of, &["try_fold", "try_rfold"]) {
            return Some(own);
        }
        let is_folded = !ASKS_ONE_BY_ONE.contains(&method);
        let is_in_another = layouts.walker(&ty_label(of)).is_some();
        let folds = is_folded.then(|| layouts.own_of(of, &["fold", "rfold"])).flatten();
        let searches = || layouts.own_of(of, &[method, "find", "rfind", "find_map"]);
        folds.or_else(|| is_in_another.then(searches).flatten())
    }

    /// Why a method of `Iterator` is not run, where that is because of such a method.
    pub(super) fn asks_another(&self, c: &Call) -> Option<String> {
        let path = CalleeName::parse(&c.name);
        let is_one = |name: &str| path.is_std_trait(self.env, name);
        let is_method = is_one("Iterator") || is_one("DoubleEndedIterator");
        let of = path.self_ty.as_ref().filter(|_| is_method)?;
        self.cx.layouts.item_of(of)?;
        if path.method == "nth" && self.cx.layouts.may_go_on_in_steps(of) {
            return Some(format!(
                "whether `step_by` goes on where `{}` gave nothing is for the library to choose",
                ty_label(of)
            ));
        }
        let method = &path.method;
        let shows = match method.as_str() {
            "eq" => !tells_nobody(of) || !path.generics.first().is_some_and(tells_nobody),
            "is_sorted" => is_lent(of),
            _ => false,
        };
        if shows {
            return Some(format!(
                "how many items `{method}` looks at is for the library to choose, and shows"
            ));
        }
        let (ty, own) = self.own_instead(of, &path.method)?;
        Some(format!(
            "`{ty}` has a `{own}` of its own, and whether `{method}` calls it is for the library to \
             choose"
        ))
    }

    /// Whether the order of a type is the one that it has in the library, or was derived, or came
    /// with whoever calls the function, so that nobody can tell what is asked of it.
    fn has_an_order(&self, ty: &Ty) -> bool {
        match self.cx.layouts.shape(ty) {
            Shape::Int(_) | Shape::Bool | Shape::Str | Shape::String => true,
            Shape::Pointer { to, raw: false, .. } => self.has_an_order(&to),
            Shape::Slice(of) | Shape::Vec(of) | Shape::Array(of, _) => self.has_an_order(&of),
            Shape::Record(def) if def.name.is_empty() => {
                def.fields.iter().all(|f| self.has_an_order(&f.ty))
            }
            Shape::Opaque(name) => self.is_brought(&Ty::Other(name)),
            _ => false,
        }
    }
}
