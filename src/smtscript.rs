//! A verification condition as SMT-LIB2, for another solver to check.
//!
//! A proof made again by a different program from a text anyone can read says more than one
//! made by the program that stated it. It also helps where the engine here gives up, as it
//! may on products of wide numbers.
//!
//! ```
//! # #[cfg(feature = "std")] {
//! use verif::smt::{var, with_fresh};
//! use verif::smtscript::Query;
//!
//! let text = with_fresh(|| {
//!     let x = var(8);
//!     Query::new(&[x], x.le_val(100)).assuming(&[x.lt_val(100)]).to_smtlib2()
//! });
//! assert!(text.ends_with("\
//! (declare-fun x0_8 () (_ BitVec 8))
//! (assert (bvult x0_8 (_ bv100 8)))
//! (assert (not (bvule x0_8 (_ bv100 8))))
//! (check-sat)
//! (get-model)
//! "));
//! # }
//! ```
//!
//! The text is about the terms as the engine has them, which is after the rules that
//! simplify while a term is made. Something used more than once gets a name, so the text is
//! as long as the formula is large, however often its parts occur.

use core::fmt::{self, Write};

use crate::smt::engine::{Engine, with_engine};
use crate::smt::term::{FIRST, FULL, ILL_FORMED, Id, Node, Op};
use crate::smt::{self, Pred, Var, Why};

/// Whether there is an input for which every assumption is true and the goal is not.
///
/// An answer of `unsat` proves the goal under the assumptions, as
/// [`prove_implies`](crate::smt::prove_implies) does.
#[derive(Debug, Clone, Copy)]
pub struct Query<'a> {
    /// The variables to declare first, in this order. Any other the formula has is declared
    /// after them.
    pub vars: &'a [Var],
    /// What may be assumed.
    pub assumptions: &'a [Pred],
    /// What is to be shown.
    pub goal: Pred,
}

/// Expressions are nested this deep and then get a name.
const NESTED: u128 = 12;

/// How a term is written.
#[derive(Clone, Copy)]
enum Place {
    /// Where SMT-LIB wants a `Bool`.
    Bool,
    /// Where it wants a bit vector.
    Word,
}

impl<'a> Query<'a> {
    /// Whether `goal` is true for every input.
    pub const fn new(vars: &'a [Var], goal: Pred) -> Query<'a> {
        Query { vars, assumptions: &[], goal }
    }

    /// The same query with these assumptions.
    pub const fn assuming(mut self, assumptions: &'a [Pred]) -> Query<'a> {
        self.assumptions = assumptions;
        self
    }

    /// Write the query.
    ///
    /// When it is about a term without a meaning, what is written is a comment that says
    /// so: there is nothing to ask a solver then, and the engine would answer
    /// [`Unknown`](crate::smt::Verdict::Unknown) too.
    ///
    /// # Errors
    ///
    /// Those of `out`, and one when `out` itself asks the engine something.
    pub fn write_smtlib2<W: Write>(&self, out: &mut W) -> fmt::Result {
        let text = match with_engine(|e| self.prepare(e)) {
            Ok(text) => text,
            Err(why) => return writeln!(out, "; refused: {why}"),
        };
        writeln!(out, "(set-logic QF_BV)")?;
        writeln!(out, "(set-option :produce-models true)")?;
        for (i, v) in self.vars.iter().enumerate() {
            if smt::is_var(*v) && !self.vars[..i].contains(v) {
                declare(out, var_name(*v))?;
            }
        }
        for i in 0..text.len {
            let (id, n, named) = text.part(i)?;
            let name = Name(n.a, n.width);
            if n.op == Op::Var && !self.vars.iter().any(|v| var_name(*v) == name) {
                declare(out, name)?;
            }
            if named {
                match is_truth(&n) {
                    true => write!(out, "(define-fun t{id} () Bool ")?,
                    false => write!(out, "(define-fun t{id} () (_ BitVec {}) ", n.width)?,
                }
                text.inner(out, &n, if is_truth(&n) { Place::Bool } else { Place::Word })?;
                writeln!(out, ")")?;
            }
        }
        for a in self.assumptions {
            write!(out, "(assert ")?;
            text.write(out, a.0.id(), Place::Bool)?;
            writeln!(out, ")")?;
        }
        write!(out, "(assert (not ")?;
        text.write(out, self.goal.0.id(), Place::Bool)?;
        writeln!(out, "))")?;
        writeln!(out, "(check-sat)")?;
        writeln!(out, "(get-model)")
    }

    /// Find the parts of the query, and which of them get a name.
    fn prepare(&self, e: &mut Engine) -> Result<Text, Why> {
        let roots = self.assumptions.iter().chain([&self.goal]).map(|p| p.0);
        for t in roots.clone() {
            match e.terms.open(t) {
                ILL_FORMED => return Err(Why::IllFormed),
                FULL => return Err(Why::ArenaFull),
                id if id < FIRST => return Err(Why::Stale),
                _ => {}
            }
        }
        e.cone.collect(&e.terms, roots.map(|t| t.id()));
        // Above bit 32 how often a term is used, below it how deep it is written.
        const USE: u128 = 1 << 32;
        e.cone.ids().iter().for_each(|&id| e.number[id as usize] = 0);
        for i in 0..e.cone.len() {
            let n = e.terms.node(e.cone.get(i));
            n.operands().for_each(|x| e.number[x as usize] += USE);
        }
        for i in 0..e.cone.len() {
            let id = e.cone.get(i);
            let n = e.terms.node(id);
            let depth = n.operands().map(|x| match e.known[x as usize] {
                1 => 0,
                _ => e.number[x as usize] % USE,
            });
            let depth = depth.max().map_or(0, |d| d + 1);
            let used = e.number[id as usize] / USE;
            let named = n.op.arity() > 0 && (used > 1 || depth >= NESTED);
            e.known[id as usize] = u8::from(named);
            e.number[id as usize] = depth;
        }
        Ok(Text { version: e.cone.version, len: e.cone.len() })
    }

    /// The query as a string.
    #[cfg(feature = "std")]
    pub fn to_smtlib2(&self) -> std::string::String {
        let mut s = std::string::String::new();
        self.write_smtlib2(&mut s).expect("a string takes everything");
        s
    }
}

fn declare(out: &mut impl Write, name: Name) -> fmt::Result {
    writeln!(out, "(declare-fun {name} () (_ BitVec {}))", name.1)
}

/// Whether what an operation gives is a `Bool` in SMT-LIB. On one bit the connectives are
/// both, and are written as those of `Bool` unless they stand between words.
fn is_truth(n: &Node) -> bool {
    n.op.compares() || n.width == 1 && n.op.is_bitwise()
}

/// The query that is being written. Its parts are in the engine, which has room for those
/// of one query.
struct Text {
    version: u64,
    len: usize,
}

impl Text {
    fn read<R>(&self, f: impl FnOnce(&Engine) -> R) -> Result<R, fmt::Error> {
        with_engine(|e| (e.cone.version == self.version).then(|| f(e))).ok_or(fmt::Error)
    }

    fn part(&self, i: usize) -> Result<(Id, Node, bool), fmt::Error> {
        self.read(|e| {
            let id = e.cone.get(i);
            (id, e.terms.node(id), e.known[id as usize] == 1)
        })
    }

    /// Write a term, by its name if it has one.
    fn write(&self, out: &mut impl Write, id: Id, place: Place) -> fmt::Result {
        let (n, named) = self.read(|e| (e.terms.node(id), e.known[id as usize] == 1))?;
        if !named {
            return self.inner(out, &n, place);
        }
        match (place, is_truth(&n)) {
            (Place::Word, true) => write!(out, "(ite t{id} (_ bv1 1) (_ bv0 1))"),
            (Place::Bool, false) => write!(out, "(= t{id} (_ bv1 1))"),
            _ => write!(out, "t{id}"),
        }
    }

    /// Write what a term is.
    fn inner(&self, out: &mut impl Write, n: &Node, place: Place) -> fmt::Result {
        match place {
            Place::Bool if n.op == Op::Const => write!(out, "{}", self.number(n)? == 1),
            Place::Bool if !is_truth(n) => {
                write!(out, "(= ")?;
                self.inner(out, n, Place::Word)?;
                write!(out, " (_ bv1 1))")
            }
            // `!(y < x)` is `x <= y`.
            Place::Bool if n.op == Op::Not => {
                let of = self.read(|e| (e.known[n.a as usize] == 0).then(|| e.terms.node(n.a)))?;
                match of {
                    Some(m) if matches!(m.op, Op::Ult | Op::Slt) => {
                        let name = if m.op == Op::Ult { "bvule" } else { "bvsle" };
                        self.call(out, name, [m.b, m.a], [Place::Word; 2])
                    }
                    _ => self.call(out, "not", [n.a], [Place::Bool]),
                }
            }
            Place::Bool if n.op.is_bitwise() => {
                let name = match n.op {
                    Op::And => "and",
                    Op::Or => "or",
                    _ => "xor",
                };
                self.call(out, name, [n.a, n.b], [Place::Bool; 2])
            }
            Place::Word if n.op.compares() => {
                write!(out, "(ite ")?;
                self.inner(out, n, Place::Bool)?;
                write!(out, " (_ bv1 1) (_ bv0 1))")
            }
            _ => self.word(out, n),
        }
    }

    /// What a constant is.
    fn number(&self, n: &Node) -> Result<u128, fmt::Error> {
        self.read(|e| e.terms.number_of(n))?.ok_or(fmt::Error)
    }

    fn word(&self, out: &mut impl Write, n: &Node) -> fmt::Result {
        let two = |out: &mut _, name| self.call(out, name, [n.a, n.b], [Place::Word; 2]);
        match n.op {
            Op::Poison => Err(fmt::Error),
            Op::Var => write!(out, "{}", Name(n.a, n.width)),
            Op::Const => write!(out, "(_ bv{} {})", self.number(n)?, n.width),
            Op::Not => self.call(out, "bvnot", [n.a], [Place::Word]),
            Op::And => two(out, "bvand"),
            Op::Or => two(out, "bvor"),
            Op::Xor => two(out, "bvxor"),
            Op::Add => two(out, "bvadd"),
            Op::Sub => two(out, "bvsub"),
            Op::Mul => two(out, "bvmul"),
            Op::UDiv => two(out, "bvudiv"),
            Op::URem => two(out, "bvurem"),
            Op::Shl => two(out, "bvshl"),
            Op::LShr => two(out, "bvlshr"),
            Op::AShr => two(out, "bvashr"),
            Op::Eq => two(out, "="),
            Op::Ult => two(out, "bvult"),
            Op::Slt => two(out, "bvslt"),
            Op::Ite => {
                self.call(out, "ite", [n.a, n.b, n.c], [Place::Bool, Place::Word, Place::Word])
            }
            Op::Resize | Op::Extend => {
                let from = self.read(|e| e.terms.width(n.a))?;
                match (n.op, from < n.width) {
                    (Op::Extend, true) => write!(out, "((_ sign_extend {})", n.width - from)?,
                    (_, true) => write!(out, "((_ zero_extend {})", n.width - from)?,
                    (_, false) => write!(out, "((_ extract {} 0)", n.width - 1)?,
                }
                write!(out, " ")?;
                self.write(out, n.a, Place::Word)?;
                write!(out, ")")
            }
        }
    }

    fn call<const N: usize>(
        &self,
        out: &mut impl Write,
        name: &str,
        of: [Id; N],
        places: [Place; N],
    ) -> fmt::Result {
        write!(out, "({name}")?;
        for (x, place) in of.into_iter().zip(places) {
            write!(out, " ")?;
            self.write(out, x, place)?;
        }
        write!(out, ")")
    }
}

/// The name of a variable in the text.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Name(u32, u8);

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "x{}_{}", self.0, self.1)
    }
}

/// The name of a variable: `x<index>_<width>`.
pub fn var_name(v: Var) -> Name {
    Name(smt::index(v), smt::bits(v))
}
