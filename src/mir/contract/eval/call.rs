//! Calls of the crate's own functions.

use crate::mir::contract::ast::Expr;
use crate::mir::contract::eval::{Eval, Known, Term, USIZE, show};
use crate::mir::exec::{Meant, Target, Value};
use crate::mir::parse::{Int, MirFn, Ty};
use crate::smt::{self, Pred};

impl<'a> Eval<'_, 'a> {
    /// `f(x)`
    pub(super) fn call(&self, path: &str, args: &[Expr]) -> Result<Known, String> {
        let f = match self.s.words.consts.get(&format!("{path}()")) {
            Some(Value::Fn(name)) => self.s.cx.function(name, Meant::Path),
            None if path == "valid" => return self.valid(args),
            _ => return Err(format!("a contract cannot call `{path}`")),
        }?;
        self.run(f, path, None, args)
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
            // What every type has: a copy of a value is the value.
            Err(_)
                if args.is_empty()
                    && matches!(m, "clone" | "borrow" | "to_owned")
                    && !self.s.words.asked.iter().any(|a| a.method == m) =>
            {
                Ok(Some(Known { value: self.settled(&k), fields: false, ..k }))
            }
            Err(why) => Err(why),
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
        let entry = self.s.entry.filter(|_| self.past.get()).map(|(_, mem)| mem);
        let reads = values.iter().any(|v| matches!(cx.force(v), Value::Ref(_)));
        let computed = self.computed.get() || (reads && entry.is_none());
        self.computed.set(outer || computed);
        let answer = cx.run(f, values, entry.unwrap_or(self.s.now))?;
        for (panics, message) in answer.panics {
            let what = format!("`{name}(..)` not to panic ({message})");
            self.need(smt::not(panics), what, !computed);
        }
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
