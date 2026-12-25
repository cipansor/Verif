//! What a contract clause is made of.

use crate::mir::parse::{BinOp, Int, Num, Real};

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Expr {
    Int(u128, Option<Int>),
    /// A floating point number as it is written, which its type rounds.
    Float(String, Option<Real>),
    Char(char),
    Bool(bool),
    Str(String),
    /// A name or a `::` path.
    Name(String),
    Field(Box<Expr>, String),
    Index(Box<Expr>, Box<Expr>),
    Deref(Box<Expr>),
    Method(Box<Expr>, String, Vec<Expr>),
    /// `Some(x)`, `Meters(x)`
    Call(String, Vec<Expr>),
    /// The value an expression had when the function was entered.
    Old(Box<Expr>),
    /// `steps()`: how many steps the function took by now.
    Steps,
    Not(Box<Expr>),
    Neg(Box<Expr>),
    Cast(Box<Expr>, Num),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Match(Box<Expr>, Vec<Arm>),
    Tuple(Vec<Expr>),
    Array(Vec<Expr>),
    /// `[x; n]`
    Repeat(Box<Expr>, Box<Expr>),
    /// `Point { x: 1, y }`
    Struct(String, Vec<(String, Expr)>),
    /// `a..b`, or `a..=b` when the last part is true.
    Range(Option<Box<Expr>>, Option<Box<Expr>>, bool),
    /// `|i| …`, which only a method can take.
    Closure(Vec<Pattern>, Box<Expr>),
}

/// `pattern if guard => body`
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Arm {
    pub(crate) pattern: Pattern,
    pub(crate) guard: Option<Expr>,
    pub(crate) body: Expr,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Pattern {
    /// `_`
    Any,
    /// `..`, inside another pattern.
    Rest,
    /// A variable, or a constant or a variant without a payload.
    Name(String),
    /// A literal.
    Value(Expr),
    /// `a..b`, `a..=b`, `a..`
    Range(Option<Expr>, Option<Expr>, bool),
    Tuple(Vec<Pattern>),
    /// `Some(p)`
    Variant(String, Vec<Pattern>),
    /// `Point { x: p, .. }`
    Struct(String, Vec<(String, Pattern)>),
    Either(Vec<Pattern>),
}

impl Pattern {
    /// Whether this name is one that a pattern gives, and not one that it asks about.
    /// Rust knows by looking the name up; its spelling is the convention rustc warns about.
    pub(crate) fn binds(name: &str) -> bool {
        !name.contains("::") && name.starts_with(|c: char| c == '_' || c.is_lowercase())
    }

    fn visit<'e>(&'e self, name: &mut impl FnMut(&'e str), value: &mut impl FnMut(&'e Expr)) {
        match self {
            Pattern::Any | Pattern::Rest => {}
            Pattern::Name(n) => name(n),
            Pattern::Value(e) => value(e),
            Pattern::Range(a, b, _) => a.iter().chain(b).for_each(value),
            Pattern::Tuple(ps) | Pattern::Variant(_, ps) | Pattern::Either(ps) => {
                ps.iter().for_each(|p| p.visit(name, value));
            }
            Pattern::Struct(_, fields) => fields.iter().for_each(|(_, p)| p.visit(name, value)),
        }
    }
}

impl Expr {
    fn children(&self) -> Vec<&Expr> {
        match self {
            Expr::Int(..) | Expr::Float(..) | Expr::Char(_) | Expr::Bool(_) => Vec::new(),
            Expr::Str(_) | Expr::Name(_) | Expr::Steps => Vec::new(),
            Expr::Field(e, _) | Expr::Deref(e) | Expr::Old(e) => vec![e],
            Expr::Not(e) | Expr::Neg(e) | Expr::Cast(e, _) | Expr::Closure(_, e) => vec![e],
            Expr::Index(a, b)
            | Expr::Binary(_, a, b)
            | Expr::And(a, b)
            | Expr::Or(a, b)
            | Expr::Repeat(a, b) => vec![a, b],
            Expr::Method(e, _, args) => std::iter::once(&**e).chain(args).collect(),
            Expr::Call(_, es) | Expr::Tuple(es) | Expr::Array(es) => es.iter().collect(),
            Expr::If(c, a, b) => vec![c, a, b],
            Expr::Match(e, arms) => {
                let arms = arms.iter().flat_map(|a| a.guard.iter().chain([&a.body]));
                std::iter::once(&**e).chain(arms).collect()
            }
            Expr::Struct(_, fields) => fields.iter().map(|(_, e)| e).collect(),
            Expr::Range(a, b, _) => a.iter().chain(b).map(|e| &**e).collect(),
        }
    }

    fn patterns(&self) -> Vec<&Pattern> {
        match self {
            Expr::Match(_, arms) => arms.iter().map(|a| &a.pattern).collect(),
            Expr::Closure(ps, _) => ps.iter().collect(),
            _ => Vec::new(),
        }
    }

    /// Call `f` on this expression and on every expression inside it.
    pub(crate) fn visit<'e>(&'e self, f: &mut impl FnMut(&'e Expr)) {
        f(self);
        for e in self.children() {
            e.visit(f);
        }
    }

    /// Whether it says anything of the number of steps.
    pub(crate) fn counts_steps(&self) -> bool {
        let mut any = false;
        self.visit(&mut |e| any |= matches!(e, Expr::Steps));
        any
    }

    /// The paths the expression calls.
    pub(crate) fn calls(&self) -> Vec<&str> {
        let mut out = Vec::new();
        self.visit(&mut |e| {
            match e {
                Expr::Call(n, _) => out.push(n.as_str()),
                // The crate can have a function of that name.
                Expr::Steps => out.push("steps"),
                _ => {}
            }
        });
        out
    }

    /// The methods the expression calls.
    pub(crate) fn methods(&self) -> Vec<&str> {
        let mut out = Vec::new();
        self.visit(&mut |e| {
            if let Expr::Method(_, m, _) = e {
                out.push(m.as_str());
            }
        });
        out
    }

    /// Every name that a pattern in the expression has.
    pub(crate) fn bound(&self) -> Vec<&str> {
        let mut out = Vec::new();
        self.visit(&mut |e| {
            e.patterns().iter().for_each(|p| p.visit(&mut |n| out.push(n), &mut |_| {}))
        });
        out
    }

    /// Every name the expression mentions, and every name a pattern in it does.
    pub(crate) fn names(&self) -> Vec<&str> {
        let mut out = Vec::new();
        self.visit(&mut |e| {
            if let Expr::Name(n) = e {
                out.push(n.as_str());
            }
            for p in e.patterns() {
                let mut values = Vec::new();
                p.visit(&mut |n| out.push(n), &mut |e| values.push(e));
                out.extend(values.into_iter().flat_map(Expr::names));
            }
        });
        out
    }
}
