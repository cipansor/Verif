//! `steps()`, and what it is compared with.
//!
//! A bound such as `3 * s.len() + 10` is a number and not a `usize`: it means the same of the
//! longest slice there is. So both sides of such a comparison are computed in 128 bits, from
//! parts that have a type of their own.

use crate::mir::contract::ast::Expr;
use crate::mir::contract::eval::{Eval, Truth, USIZE, show};
use crate::mir::exec::{Value, compare, overflow_pred};
use crate::mir::parse::BinOp;
use crate::smt::{self, Pred, Var};

const WIDTH: u8 = 128;

/// Whether `steps()` is one of the parts that a number is computed from.
pub(super) fn adds_up(e: &Expr) -> bool {
    match e {
        Expr::Steps => true,
        Expr::Binary(BinOp::Add | BinOp::Sub | BinOp::Mul, a, b) => adds_up(a) || adds_up(b),
        _ => false,
    }
}

/// A number, the largest that it can be, and when it exists.
struct Wide {
    value: Var,
    most: u128,
    given: Pred,
}

impl Eval<'_, '_> {
    pub(super) fn compare_steps(&self, op: BinOp, ea: &Expr, eb: &Expr) -> Result<Truth, String> {
        let (a, b) = (self.wide(ea)?, self.wide(eb)?);
        Ok(Truth::is(compare(op, a.value, b.value, false)).given(smt::and(a.given, b.given)))
    }

    fn wide(&self, e: &Expr) -> Result<Wide, String> {
        let given = smt::truth(true);
        Ok(match e {
            Expr::Steps => {
                if self.s.words.consts.contains_key("steps()") {
                    return Err("`steps()` is a function of the crate, and how many steps there \
                                were by now, and what is meant is not known"
                        .into());
                }
                let steps = self.s.steps.ok_or(
                    "`steps()` has a meaning only in an `ensures` or an `invariant` of a function",
                )?;
                if self.past.get() {
                    return Err("`old(steps())` is nothing: they are counted from there on".into());
                }
                self.computed.set(true);
                Wide { value: smt::truncate(steps, WIDTH), most: u64::MAX.into(), given }
            }
            Expr::Int(n, None) => Wide { value: smt::word(*n, WIDTH), most: *n, given },
            Expr::Binary(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), a, b) => {
                let (a, b) = (self.wide(a)?, self.wide(b)?);
                let (x, y) = (a.value, b.value);
                let most = match op {
                    BinOp::Add => a.most.checked_add(b.most),
                    BinOp::Mul => a.most.checked_mul(b.most),
                    _ => None,
                };
                let fits = match most {
                    Some(_) => smt::truth(true),
                    None => smt::not(overflow_pred(*op, x, y, false).expect("it can overflow")),
                };
                let value = match op {
                    BinOp::Add => smt::add(x, y),
                    BinOp::Mul => smt::mul(x, y),
                    _ => smt::sub(x, y),
                };
                let most = if *op == BinOp::Sub { a.most } else { most.unwrap_or(u128::MAX) };
                Wide { value, most, given: smt::all(&[a.given, b.given, fits]) }
            }
            Expr::If(c, a, b) => {
                let (c, a, b) = (self.truth(c)?, self.wide(a)?, self.wide(b)?);
                let given = smt::or(smt::and(c.yes, a.given), smt::and(c.no, b.given));
                let value = smt::ite(c.yes, a.value, b.value);
                Wide { value, most: a.most.max(b.most), given }
            }
            e => {
                let k = self.known(e, USIZE)?;
                let Value::Word(v, int) = self.settled(&k) else {
                    return Err(format!("`{}` is not a number of steps", show(e)));
                };
                if int.is_signed() {
                    return Err(format!(
                        "`{}` can be negative, and a number of steps cannot; convert it, as in \
                         `x as usize`, where it is known not to be",
                        show(e)
                    ));
                }
                Wide { value: smt::truncate(v, WIDTH), most: int.max(), given: k.given }
            }
        })
    }
}
