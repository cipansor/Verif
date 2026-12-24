//! Calls of the crate's own functions.

use crate::mir::contract::ast::Expr;
use crate::mir::contract::eval::{Eval, Known, Term, show};
use crate::mir::exec::Value;
use crate::mir::parse::{MirFn, Ty};
use crate::smt;

impl<'a> Eval<'_, 'a> {
    /// `f(x)`
    pub(super) fn call(&self, path: &str, args: &[Expr]) -> Result<Known, String> {
        let f = match self.s.consts.get(&format!("{path}()")) {
            Some(Value::Fn(name)) => self.s.cx.function(name, None),
            _ => return Err(format!("a contract cannot call `{path}`")),
        }?;
        self.run(f, path, None, args)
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
        let ty = match self.settled(&k) {
            Value::Record(def, _) if !def.name.is_empty() && !def.is_std() => def.ty(),
            Value::Enum(x) if !x.def.is_std() => x.def.ty(),
            Value::Tag(def, _) if !def.is_std() => def.ty(),
            _ => return Ok(None),
        };
        match self.s.cx.function(m, Some(&ty)) {
            Ok(f) => {
                let name = format!("{}.{m}", show(of));
                self.run(f, &name, Some(k), args).map(Some)
            }
            // What every type has: a copy of a value is the value.
            Err(_) if args.is_empty() && matches!(m, "clone" | "borrow" | "to_owned") => {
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
