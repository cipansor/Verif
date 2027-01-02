//! Calls of the crate's own functions.

use crate::mir::contract::ast::Expr;
use crate::mir::contract::eval::types::declared;
use crate::mir::contract::eval::{Eval, Known, Term, Truth, USIZE, show};
use crate::mir::exec::{Answer, CalleeName, Meant, Memory, Target, Value, without_a_name};
use crate::mir::parse::{BinOp, Int, MirFn, Ty};
use crate::smt::{self, Pred};

impl<'a> Eval<'_, 'a> {
    /// `f(x)`
    pub(super) fn call(&self, path: &str, args: &[Expr]) -> Result<Known, String> {
        // A variable hides a function of its name.
        if self.is_variable(path) {
            let f = self.name(path)?;
            let is_code = matches!(self.settled(&f), Value::Closure(..) | Value::Fn(_));
            if is_code || !matches!(path, "valid" | "written") {
                return self.call_value(path, &f, args);
            }
        }
        let f = match self.s.words.consts.get(&format!("{path}()")) {
            Some(Value::Fn(name)) => match self.s.cx.function(name, Meant::Path) {
                Err(_) if matches!(path, "std::ptr::eq" | "core::ptr::eq") => {
                    return self.are_one(path, args);
                }
                Err(why) => return self.of_shared(name, args)?.ok_or(why),
                found => found,
            },
            None if path == "valid" => return self.valid(args),
            None if path == "written" => return self.is_written(args),
            _ => return Err(format!("a contract cannot call `{path}`")),
        }?;
        self.run(f, path, None, args)
    }

    /// `f(x)` of a variable that is a closure or a function. What it writes is forgotten.
    fn call_value(&self, name: &str, f: &Known, args: &[Expr]) -> Result<Known, String> {
        let (cx, code) = (self.s.cx, self.settled(f));
        let tys = match &code {
            Value::Closure(..) | Value::Fn(_) => cx.taken_by(&code),
            _ => return Err(format!("what `{name}` does is not known")),
        };
        if tys.as_ref().is_some_and(|tys| tys.len() != args.len()) {
            return Err(format!("`{name}` does not take {} values", args.len()));
        }
        let outer = self.computed.replace(false);
        let mut given = f.given;
        let mut values = Vec::new();
        for (i, e) in args.iter().enumerate() {
            let k = match &tys {
                Some(tys) => self.argument(e, &tys[i])?,
                None => self.known(e, None)?,
            };
            given = smt::and(given, k.given);
            values.push(k.value);
        }
        // What a closure took with it can have changed, as what a reference leads to can.
        let holds = matches!(&code, Value::Closure(_, held) if !held.is_empty());
        let (mem, computed) = self.read_by(&values, holds);
        self.computed.set(outer || computed);
        let answer = cx.run_value(&code, values, mem)?;
        self.owes(name, &answer, computed);
        Ok(Known { given, ..Known::plain(answer.value) })
    }

    /// The memory that a function is run from with these values, and whether what it gives can be
    /// another thing than when the function was entered.
    fn read_by(&self, values: &[Value], holds: bool) -> (&Memory, bool) {
        let entry = self.s.entry.filter(|_| self.past.get()).map(|(_, mem)| mem);
        let refers = |v: &Value| matches!(self.s.cx.force(v), Value::Ref(_));
        let reads = holds || values.iter().any(refers);
        (entry.unwrap_or(self.s.now), self.computed.get() || reads && entry.is_none())
    }

    /// What has to be so for an answer to mean something.
    fn owes(&self, name: &str, answer: &Answer, computed: bool) {
        for (panics, message) in &answer.panics {
            let what = format!("`{name}(..)` not to panic ({})", without_a_name(message));
            self.need(smt::not(*panics), what, !computed);
        }
        for (when, why) in &answer.unclear {
            let what = format!("that `{name}(..)` does nothing undefined ({why})");
            self.need(smt::not(*when), what, !computed);
        }
    }

    /// `valid(p, n)`
    fn valid(&self, args: &[Expr]) -> Result<Known, String> {
        let [p, n] = args else {
            return Err("`valid` takes a raw pointer and how many values there are".into());
        };
        let of = self.known(p, None)?;
        let Value::Ptr(at) = self.settled(&of) else {
            return Err(self.not_a(p, &self.settled(&of), "a raw pointer to one of many values"));
        };
        let many = self.known(n, USIZE)?;
        let Value::Word(count, Int::Usize) = self.settled(&many) else {
            return Err(format!("`{}` is not a `usize`", show(n)));
        };
        let there = self.s.cx.is_valid(self.memory(), &at, count).ok_or_else(|| {
            let p = show(p);
            format!("a `requires` has to say `valid({p}, ..)` of what the function is given")
        })?;
        Ok(Known { given: smt::and(of.given, many.given), ..Known::plain(Value::Bool(there)) })
    }

    /// `std::ptr::eq(a, b)` of two cells
    fn are_one(&self, path: &str, args: &[Expr]) -> Result<Known, String> {
        let cx = self.s.cx;
        let one = |e: &Expr| {
            let k = self.known(e, None)?;
            let cell = match self.settled(&k) {
                Value::Cell(at) if !cx.stays.get() => Some(at),
                _ => None,
            };
            let sized = |at: &Target| {
                let of = at.cases().first().and_then(|(_, loc)| cx.cell_in(loc.slot));
                // What takes no space can be where another one is.
                of.is_some_and(|of| !of.is_atomic() && cx.layouts.takes_space(&of.content()))
            };
            let cell = cell.filter(sized).ok_or_else(|| {
                format!("`{path}` in a contract is about two cells, and `{}` is none", show(e))
            })?;
            Ok::<_, String>((k.given, cell))
        };
        let [a, b] = args else { return Err(format!("`{path}` takes two references")) };
        let ((x, a), (y, b)) = (one(a)?, one(b)?);
        let same = cx.is_the_same_cell(&a, &b);
        let same = same.ok_or("whether one of the cells is a part of the other is not known")?;
        self.computed.set(true);
        Ok(Known { given: smt::and(x, y), ..Known::plain(Value::Bool(same)) })
    }

    /// `Rc::strong_count(&x)`, `Rc::weak_count(&x)` and `Rc::ptr_eq(&x, &y)`, or those of an `Arc`
    fn of_shared(&self, name: &str, args: &[Expr]) -> Result<Option<Known>, String> {
        let (cx, path) = (self.s.cx, CalleeName::parse(name));
        let module = path.qualifier.split_once("::").map_or("", |(_, rest)| rest);
        if !["rc::Rc", "sync::Arc"].contains(&module) || path.trait_path.is_some() {
            return Ok(None);
        }
        if cx.stays.get() {
            return Err(format!("`{}` is about how many there are, which changes", path.method));
        }
        let one = |e: &Expr| {
            let k = self.known(e, None)?;
            let v = cx.follow(self.memory(), &k.value);
            let is = matches!(&v, Value::Record(def, _) if def.name == format!("alloc::{module}"));
            let at = cx.led_to_by(self.memory(), &v).filter(|_| is);
            let at = at.ok_or_else(|| format!("`{}` is no known `{module}`", show(e)))?;
            Ok::<_, String>((k.given, at))
        };
        let (given, value) = match (path.method.as_str(), args) {
            ("ptr_eq", [a, b]) => {
                let ((x, a), (y, b)) = (one(a)?, one(b)?);
                let same = cx.compare_pointers(self.memory(), BinOp::Eq, &a, &b);
                (smt::and(x, y), Value::Bool(same))
            }
            (m @ ("strong_count" | "weak_count"), [a]) => {
                let (given, at) = one(a)?;
                let n = cx.count_in(self.memory(), &at, module == "sync::Arc", m == "weak_count");
                (given, Value::usize(n.ok_or("how many there are is not known")?))
            }
            _ => return Ok(None),
        };
        self.computed.set(true);
        Ok(Some(Known { given, ..Known::plain(value) }))
    }

    /// `written(x)`
    fn is_written(&self, args: &[Expr]) -> Result<Known, String> {
        let [x] = args else {
            return Err("`written` takes a `MaybeUninit`, or a row of them".into());
        };
        let of = self.known(x, None)?;
        let when = self.under.borrow().iter().fold(of.given, |a, b| smt::and(a, *b));
        self.s.cx.claims(&of.value, when);
        let written = self.s.cx.says_written(&self.settled(&of)).ok_or_else(|| {
            let x = show(x);
            format!("`{x}` has parts that need not have been written: say it of each of them")
        })?;
        let whole = written.yes == smt::not(written.no);
        let known = Known::truth(Truth { yes: written.yes, no: written.no, whole });
        Ok(Known { given: smt::and(of.given, known.given), ..known })
    }

    /// `*p` of a raw pointer.
    pub(super) fn pointed_at(&self, p: &Expr, at: &Target, given: Pred) -> Result<Known, String> {
        let cx = self.s.cx;
        let of_entry = !self.computed.get();
        let there = cx.leads_to_one(self.memory(), at);
        let unknown = || format!("what `{}` points at is not known", show(p));
        let there = there.ok_or_else(unknown)?;
        self.need(there, format!("`{}` to lead to a value", show(p)), of_entry);
        let value = self.memory().read_target(cx, &at.landed());
        Ok(Known { given, ..Known::plain(value) })
    }

    /// `x.m(y)` where the crate declares `m` for the type of `x`. `None` where it does not.
    pub(super) fn own_method(
        &self,
        of: &Expr,
        m: &str,
        args: &[Expr],
    ) -> Result<Option<Known>, String> {
        if self.builds(of) {
            return Ok(None);
        }
        let Term::Is(k) = self.term(of, None)? else { return Ok(None) };
        let value = self.settled(&k);
        let body = self.body_of(of, m, args, &value);
        self.nothing_before(of, m, &value, body.as_ref().ok().copied().flatten())?;
        match body {
            Ok(None) => Ok(None),
            Ok(Some(f)) => {
                let name = format!("{}.{m}", show(of));
                self.run(f, &name, Some(k), args).map(Some)
            }
            // What every type has.
            Err(_)
                if args.is_empty()
                    && matches!(m, "clone" | "borrow" | "to_owned")
                    && !self.s.words.asked.iter().any(|a| a.method == m) =>
            {
                let same = self.is_its_clone(&value, m);
                let ty = declared(&value).filter(|ty| m == "clone" && self.is_or_lends(of, ty));
                let (Err(why), Some(ty)) = (&same, ty) else {
                    return same.map(|()| Some(Known { value, fields: false, ..k }));
                };
                let path = format!("<{} as std::clone::Clone>::clone", ty.label());
                let f = self.s.cx.function(&path, Meant::Path).map_err(|_| why.clone())?;
                self.run(f, &format!("{}.{m}", show(of)), Some(k), args).map(Some)
            }
            Err(why) => Err(why),
        }
    }

    /// Refuses a value of which a clone can be another one.
    pub(super) fn is_its_clone(&self, v: &Value, m: &str) -> Result<(), String> {
        let ty = match self.through(v.clone()) {
            // What `Option<&T>::cloned` clones is behind the reference.
            Value::Enum(x) if m == "cloned" => {
                let held = x.def.variants.iter().flat_map(|v| &v.payload.fields);
                Ty::Tuple(held.map(|f| f.ty.referent().clone()).collect())
            }
            Value::Record(def, _) => def.ty(),
            Value::Enum(x) => x.def.ty(),
            Value::Tag(def, _) => def.ty(),
            Value::Seq(s) => s.elem,
            Value::Boxed(v) => return self.is_its_clone(&v, m),
            Value::Closure(..) | Value::Owned(..) | Value::Lazy(_) => {
                return Err(format!("`{m}` of this value is not known here"));
            }
            _ => return Ok(()),
        };
        match self.s.cx.clones_itself(&ty, m) {
            Some(name) if m != "borrow" => Err(format!(
                "`{name}` can have a `Clone` of its own, so say what the parts of the clone are"
            )),
            _ => Ok(()),
        }
    }

    fn run(
        &self,
        f: &'a MirFn,
        name: &str,
        this: Option<Known>,
        args: &[Expr],
    ) -> Result<Known, String> {
        let cx = self.s.cx;
        let tys = cx.parameters(f);
        let taken = usize::from(this.is_some());
        if tys.len() != taken + args.len() {
            return Err(format!("`{name}` does not take {} values", args.len()));
        }
        let outer = self.computed.replace(false);
        let mut given = this.as_ref().map_or(smt::truth(true), |k| k.given);
        let mut values: Vec<Value> = this.map(|k| k.value).into_iter().collect();
        for (e, ty) in args.iter().zip(&tys[taken..]) {
            let k = self.argument(e, ty)?;
            given = smt::and(given, k.given);
            values.push(k.value);
        }
        // What a reference among them points at can have changed since the function was
        // entered.
        let (mem, computed) = self.read_by(&values, false);
        self.computed.set(outer || computed);
        let answer = cx.run(f, values, mem)?;
        self.owes(name, &answer, computed);
        Ok(Known { given, ..Known::plain(answer.value) })
    }

    /// An argument for a parameter of a type.
    fn argument(&self, e: &Expr, ty: &Ty) -> Result<Known, String> {
        let k = self.like(e, &self.s.cx.any(ty.referent(), ""))?;
        // A place stays one: the function gets the reference and not what it points at.
        match self.settled(&k) {
            Value::Word(..) | Value::Float(_) | Value::Bool(_) => Ok(k),
            _ if self.builds(e) => Ok(k),
            _ => self.known(e, None),
        }
    }
}
