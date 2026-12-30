//! What a raw pointer leads to that the function was given.
//!
//! Nothing says so but a clause: `valid(p, n)`, which means what `slice::from_raw_parts` asks
//! for, and for a `*mut T` or a `NonNull` what `from_raw_parts_mut` does. There are `n` values
//! in a row, all written, and nothing else leads to them that would change them, or that would
//! read them where they may be changed. So the pointer is what `as_ptr` gives for a slice that
//! the caller has, of `n` elements or of more: how many more nobody said.

use crate::mir::contract::{Clause, Expr, show};
use crate::mir::exec::layout::Shape;
use crate::mir::exec::machine::Machine;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::symbols::{Show, Symbols};
use crate::mir::exec::value::{Cursor, Lazy, Loc, Slot, Step, Target, Value};
use crate::mir::parse::{BinOp, Int, Ty, USIZE_WIDTH};
use crate::smt::{self, Pred, Var};

/// The pointers that are made for one `valid(p, ..)`.
struct Row {
    slot: Slot,
    len: Var,
    /// When there is something at all. `None` where the function requires it.
    when: Option<Pred>,
}

impl Symbols<'_> {
    /// Whether a raw pointer that the function was given leads to `n` values in a row, by what
    /// the caller promised. `None` for any other pointer.
    pub(crate) fn is_valid(&self, mem: &Memory, at: &Target, n: Var) -> Option<Pred> {
        let mut any = smt::truth(false);
        for (case, loc) in at.cases() {
            if !self.given.borrow().contains(&loc.slot) || !mem.is_there(loc.slot) {
                return None;
            }
            if matches!(loc.slot, Slot::Nowhere(_)) {
                continue;
            }
            let (of, c) = loc.cursor().filter(|(of, c)| of.path.is_empty() && c.view.is_none())?;
            let Value::Seq(s) = self.force(&mem.held(self, &of)) else { return None };
            let len = self.settled(s.len);
            let there = smt::and(smt::ule(c.at, len), smt::ule(n, smt::sub(len, c.at)));
            any = smt::or(any, smt::and(case, there));
        }
        Some(any)
    }

    /// Whether a value is where a raw pointer leads. `None` where this is not known.
    pub(crate) fn leads_to_one(&self, mem: &Memory, at: &Target) -> Option<Pred> {
        let mut any = smt::truth(false);
        for (case, loc) in at.cases() {
            let there = match loc.slot {
                Slot::Nowhere(_) if self.given.borrow().contains(&loc.slot) => continue,
                Slot::Nowhere(_) | Slot::Steps | Slot::Cell(_) | Slot::Lent(_) => return None,
                Slot::Local { .. } | Slot::Heap(_) => mem.holds(&loc.slot),
                Slot::Outside(_) => true,
            };
            if !there || !mem.is_there(loc.slot) {
                return None;
            }
            let one = match loc.cursor() {
                Some((of, c)) if !c.one => {
                    let Value::Seq(s) = self.force(&mem.held(self, &of)) else { return None };
                    let (per, units) = c.view.map_or((1, 1), |v| (v.per_elem(), v.units()));
                    let of = |v: Var, by: u8| smt::mul(v, usize_word(u64::from(by)));
                    let (end, n) = (of(self.settled(s.len), per), usize_word(u64::from(units)));
                    smt::and(smt::ule(n, end), smt::ule(c.at, smt::sub(end, n)))
                }
                _ if loc.path.last() == Some(&Step::Recast) => return None,
                _ => smt::truth(true),
            };
            any = smt::or(any, smt::and(case, one));
        }
        Some(any)
    }

    /// The value itself, behind every reference and box, of what was there at entry.
    fn owned_or_at(&self, v: &Value) -> Value {
        let mut v = self.force(v);
        loop {
            v = match &v {
                Value::Ref(Target::At(loc)) if loc.path.is_empty() => {
                    match self.at_entry(loc.slot) {
                        Some(v) => self.force(&v),
                        None => return v,
                    }
                }
                Value::Boxed(v) => self.force(v),
                _ => return v,
            };
        }
    }

    /// The input that a raw pointer is made for, and what it points at.
    fn unmade<'v>(&self, v: &'v Value) -> Option<(&'v Lazy, Ty)> {
        let Value::Lazy(l) = v else { return None };
        match self.layouts.shape(&l.ty) {
            Shape::Pointer { to, raw: true, .. } if l.cell.get().is_none() => Some((l, to)),
            _ => None,
        }
    }

    fn new_row(&self, l: &Lazy, elem: Ty, certain: bool) -> Row {
        // Whoever has a `*const` may read there, and so may others at the same time.
        let mutable = !matches!(l.ty, Ty::Ptr { mutable: false, .. });
        let when = (!certain).then(|| {
            let name = format!("valid({}, ..)", l.label);
            self.var(1, &name, Show::Bool).eq_val(1)
        });
        let name = format!("number of values at {}", l.label);
        let len = self.var(USIZE_WIDTH, &name, Show::Int(Int::Usize));
        let values = self.row(elem, len, &l.label, when);
        let slot = if mutable { self.outside(values) } else { self.fixed(values) };
        self.given.borrow_mut().insert(slot);
        if mutable {
            self.alone.borrow_mut().insert(slot);
        }
        Row { slot, len, when }
    }

    /// A pointer into a row, some values from its start on.
    fn within_row(&self, row: &Row, at: Var, label: &str) -> Value {
        let there = Target::At(Loc::slot(row.slot).step(Step::Cursor(Cursor::to(at))));
        let Some(when) = row.when else { return Value::Ptr(there) };
        let address = self.var(USIZE_WIDTH, label, Show::Int(Int::Usize));
        let other = self.nowhere(address);
        other.each(&mut |loc| {
            self.given.borrow_mut().insert(loc.slot);
        });
        Value::Ptr(Target::either(when, there, other))
    }
}

impl Machine<'_, '_> {
    /// Make what the precondition says is behind the raw pointers that the function is given.
    pub(super) fn make_given(&mut self, clauses: &[Clause]) -> Result<(), String> {
        if self.root.words.consts.contains_key("valid()") {
            // The crate has a function of this name.
            return Ok(());
        }
        let mut required = Vec::new();
        for c in clauses {
            conjuncts(&c.expr, &mut required);
        }
        let mut said = Vec::new();
        for c in clauses {
            c.expr.visit(&mut |e| {
                if let Expr::Call(f, args) = e {
                    if let ("valid", [p, n]) = (f.as_str(), args.as_slice()) {
                        said.push((p, n, required.iter().any(|r| std::ptr::eq(*r, e))));
                    }
                }
            });
        }
        // What is required is there, whatever else is said of it on a condition.
        said.sort_by_key(|(.., certain)| !certain);
        let mut rows: Vec<(&Expr, Row)> = Vec::new();
        for (p, n, certain) in said {
            let Some(v) = self.input(p) else { continue };
            if let Some((l, elem)) = self.cx.unmade(&v) {
                let unsized_ = match self.cx.layouts.shape(&elem) {
                    Shape::Slice(_) | Shape::Str => true,
                    Shape::Opaque(name) => name.starts_with("dyn "),
                    _ => false,
                };
                if unsized_ {
                    let p = show(p);
                    return Err(format!("`valid({p}, ..)`: `{p}` does not point at one of many"));
                }
                let row = self.cx.new_row(l, elem, certain);
                self.cx.settle(l, || self.cx.within_row(&row, usize_word(0), &l.label));
                rows.push((p, row));
            }
            let Some((_, row)) = rows.iter().find(|(q, _)| *q == p) else { continue };
            // `valid(p, end.offset_from(p) as usize)`: both are in one row.
            n.visit(&mut |e| {
                if let Expr::Method(end, m, args) = e {
                    if matches!(m.as_str(), "offset_from" | "offset_from_unsigned")
                        && args[..] == [p.clone()]
                    {
                        self.place_in_row(end, p, row);
                    }
                }
            });
        }
        // `end == p.add(n)` says so as well.
        for e in required {
            let Expr::Binary(BinOp::Eq, a, b) = e else { continue };
            for (end, from) in [(a, b), (b, a)] {
                let Expr::Method(p, m, _) = &**from else { continue };
                let row = rows.iter().find(|(q, row)| **q == **p && row.when.is_none());
                if let ("add", Some((p, row))) = (m.as_str(), row) {
                    self.place_in_row(end, p, row);
                }
            }
        }
        Ok(())
    }

    /// Make a pointer to somewhere in a row, or right behind the last value of it.
    fn place_in_row(&self, end: &Expr, p: &Expr, row: &Row) {
        let Some(v) = self.input(end) else { return };
        if let Some((l, _)) = self.cx.unmade(&v) {
            self.cx.settle(l, || {
                let name = format!("{} - {}", show(end), show(p));
                let at = self.cx.var(USIZE_WIDTH, &name, Show::Int(Int::Usize));
                self.cx.assume(smt::ule(at, row.len));
                self.cx.within_row(row, at, &l.label)
            });
        }
    }

    /// The part of an argument that an expression names.
    fn input(&self, e: &Expr) -> Option<Value> {
        match e {
            Expr::Name(n) => self.root.args.get(n).cloned(),
            Expr::Field(of, f) => match self.cx.owned_or_at(&self.input(of)?) {
                Value::Record(def, parts) => parts.get(def.position(f)?).cloned(),
                _ => None,
            },
            Expr::Deref(e) => match self.cx.force(&self.input(e)?) {
                Value::Ref(Target::At(loc)) => self.cx.at_entry(loc.slot),
                _ => None,
            },
            // A `NonNull` is the pointer that it has.
            Expr::Method(e, m, args) if args.is_empty() => {
                matches!(m.as_str(), "as_ptr" | "cast_mut" | "cast_const").then(|| self.input(e))?
            }
            _ => None,
        }
    }
}

/// What has to be true for an expression to be.
fn conjuncts<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) {
    match e {
        Expr::And(a, b) => {
            conjuncts(a, out);
            conjuncts(b, out);
        }
        e => out.push(e),
    }
}
