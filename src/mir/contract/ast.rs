//! The syntax of a contract clause, with Rust's precedence.

use crate::mir::contract::lex::{Tok, tokens};
use crate::mir::parse::{BinOp, Int, Ty};

/// The most tokens a clause may have. `x + x + ...` nests without a parenthesis, so its
/// length is what bounds the depth of the tree.
const MAX_TOKENS: usize = 1024;

/// How deep a clause may nest. The parser recurses once a level.
const MAX_DEPTH: usize = 64;

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Expr {
    Int(u128, Option<Int>),
    Char(char),
    Bool(bool),
    /// A name or a `::` path.
    Name(String),
    Field(Box<Expr>, String),
    Index(Box<Expr>, Box<Expr>),
    Deref(Box<Expr>),
    Method(Box<Expr>, String, Vec<Expr>),
    /// The value an expression had when the function was entered.
    Old(Box<Expr>),
    Not(Box<Expr>),
    Neg(Box<Expr>),
    Cast(Box<Expr>, Int),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
}

impl Expr {
    fn children(&self) -> Vec<&Expr> {
        match self {
            Expr::Int(..) | Expr::Char(_) | Expr::Bool(_) | Expr::Name(_) => Vec::new(),
            Expr::Field(e, _) | Expr::Deref(e) | Expr::Old(e) => vec![e],
            Expr::Not(e) | Expr::Neg(e) | Expr::Cast(e, _) => vec![e],
            Expr::Index(a, b) | Expr::Binary(_, a, b) | Expr::And(a, b) | Expr::Or(a, b) => {
                vec![a, b]
            }
            Expr::Method(e, _, args) => std::iter::once(&**e).chain(args).collect(),
        }
    }

    /// Call `f` on this expression and on every expression inside it.
    pub(crate) fn visit<'e>(&'e self, f: &mut impl FnMut(&'e Expr)) {
        f(self);
        for e in self.children() {
            e.visit(f);
        }
    }

    /// Every name the expression mentions.
    pub(crate) fn names(&self) -> Vec<&str> {
        let mut out = Vec::new();
        self.visit(&mut |e| {
            if let Expr::Name(n) = e {
                out.push(n.as_str());
            }
        });
        out
    }
}

pub(crate) fn parse(text: &str) -> Result<Expr, String> {
    let toks = tokens(text)?;
    if toks.is_empty() {
        return Err("the clause is empty".into());
    }
    if toks.len() > MAX_TOKENS {
        return Err("the clause is too long".into());
    }
    let mut p = Parser { toks, at: 0, depth: 0 };
    let e = p.or()?;
    match p.peek() {
        None => Ok(e),
        Some(t) => Err(format!("unexpected `{t}`")),
    }
}

struct Parser {
    toks: Vec<Tok>,
    at: usize,
    depth: usize,
}

/// The binary levels between the comparisons and `as`, loosest first.
const LEVELS: [&[(&str, BinOp)]; 6] = [
    &[("|", BinOp::BitOr)],
    &[("^", BinOp::BitXor)],
    &[("&", BinOp::BitAnd)],
    &[("<<", BinOp::Shl), (">>", BinOp::Shr)],
    &[("+", BinOp::Add), ("-", BinOp::Sub)],
    &[("*", BinOp::Mul), ("/", BinOp::Div), ("%", BinOp::Rem)],
];

const COMPARISONS: [(&str, BinOp); 6] = [
    ("==", BinOp::Eq),
    ("!=", BinOp::Ne),
    ("<", BinOp::Lt),
    ("<=", BinOp::Le),
    (">", BinOp::Gt),
    (">=", BinOp::Ge),
];

impl Parser {
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.at)
    }

    fn eat(&mut self, op: &str) -> bool {
        let hit = matches!(self.peek(), Some(Tok::Op(o)) if *o == op);
        self.at += usize::from(hit);
        hit
    }

    fn expect(&mut self, op: &str) -> Result<(), String> {
        if self.eat(op) {
            return Ok(());
        }
        Err(match self.peek() {
            Some(t) => format!("expected `{op}`, found `{t}`"),
            None => format!("expected `{op}`, but the clause ends"),
        })
    }

    fn eat_one(&mut self, ops: &[(&str, BinOp)]) -> Option<BinOp> {
        ops.iter().find(|(o, _)| self.eat(o)).map(|(_, op)| *op)
    }

    fn or(&mut self) -> Result<Expr, String> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err("the clause nests too deeply".into());
        }
        let mut e = self.and()?;
        while self.eat("||") {
            e = Expr::Or(Box::new(e), Box::new(self.and()?));
        }
        self.depth -= 1;
        Ok(e)
    }

    fn and(&mut self) -> Result<Expr, String> {
        let mut e = self.comparison()?;
        while self.eat("&&") {
            e = Expr::And(Box::new(e), Box::new(self.comparison()?));
        }
        Ok(e)
    }

    fn comparison(&mut self) -> Result<Expr, String> {
        let a = self.binary(0)?;
        let Some(op) = self.eat_one(&COMPARISONS) else { return Ok(a) };
        let b = self.binary(0)?;
        if self.eat_one(&COMPARISONS).is_some() {
            return Err("comparison operators cannot be chained".into());
        }
        Ok(Expr::Binary(op, Box::new(a), Box::new(b)))
    }

    fn binary(&mut self, level: usize) -> Result<Expr, String> {
        let Some(ops) = LEVELS.get(level) else { return self.cast() };
        let mut e = self.binary(level + 1)?;
        while let Some(op) = self.eat_one(ops) {
            e = Expr::Binary(op, Box::new(e), Box::new(self.binary(level + 1)?));
        }
        Ok(e)
    }

    fn cast(&mut self) -> Result<Expr, String> {
        let mut e = self.unary()?;
        while matches!(self.peek(), Some(Tok::Name(n)) if n == "as") {
            self.at += 1;
            let Some(Tok::Name(ty)) = self.peek().cloned() else {
                return Err("expected a type after `as`".into());
            };
            self.at += 1;
            e = Expr::Cast(Box::new(e), int_type(&ty)?);
        }
        Ok(e)
    }

    fn unary(&mut self) -> Result<Expr, String> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err("the clause nests too deeply".into());
        }
        let e = if self.eat("!") {
            Expr::Not(Box::new(self.unary()?))
        } else if self.eat("-") {
            Expr::Neg(Box::new(self.unary()?))
        } else if self.eat("*") {
            Expr::Deref(Box::new(self.unary()?))
        } else {
            self.postfix()?
        };
        self.depth -= 1;
        Ok(e)
    }

    fn postfix(&mut self) -> Result<Expr, String> {
        let mut e = self.primary()?;
        loop {
            if self.eat("[") {
                let i = self.or()?;
                self.expect("]")?;
                e = Expr::Index(Box::new(e), Box::new(i));
            } else if self.eat(".") {
                e = match self.peek().cloned() {
                    Some(Tok::Num(k, None)) => {
                        self.at += 1;
                        Expr::Field(Box::new(e), k.to_string())
                    }
                    Some(Tok::Name(n)) if !n.contains("::") => {
                        self.at += 1;
                        if self.eat("(") {
                            Expr::Method(Box::new(e), n, self.arguments()?)
                        } else {
                            Expr::Field(Box::new(e), n)
                        }
                    }
                    _ => return Err("expected a field or a method after `.`".into()),
                };
            } else {
                return Ok(e);
            }
        }
    }

    fn arguments(&mut self) -> Result<Vec<Expr>, String> {
        let mut args = Vec::new();
        while !self.eat(")") {
            args.push(self.or()?);
            if !self.eat(",") {
                self.expect(")")?;
                break;
            }
        }
        Ok(args)
    }

    fn primary(&mut self) -> Result<Expr, String> {
        let Some(t) = self.peek().cloned() else {
            return Err("the clause ends where a value is expected".into());
        };
        self.at += 1;
        match t {
            Tok::Num(k, None) => Ok(Expr::Int(k, None)),
            Tok::Num(k, Some(s)) => Ok(Expr::Int(k, Some(int_type(&s)?))),
            Tok::Char(c) => Ok(Expr::Char(c)),
            Tok::Op("(") => {
                let e = self.or()?;
                self.expect(")")?;
                Ok(e)
            }
            Tok::Name(n) if n == "true" || n == "false" => Ok(Expr::Bool(n == "true")),
            Tok::Name(n) if n != "as" => {
                if !self.eat("(") {
                    return Ok(Expr::Name(n));
                }
                let mut args = self.arguments()?;
                match (n.as_str(), args.len()) {
                    ("old", 1) => Ok(Expr::Old(Box::new(args.remove(0)))),
                    ("old", _) => Err("`old` takes one value".into()),
                    _ => Err(format!("a contract cannot call `{n}`")),
                }
            }
            t => Err(format!("unexpected `{t}` where a value is expected")),
        }
    }
}

fn int_type(name: &str) -> Result<Int, String> {
    let ty = Ty::parse(name);
    if matches!(ty, Ty::U128 | Ty::I128) {
        return Err(format!("`{name}` is wider than the 64-bit engine can hold"));
    }
    Int::of(&ty).ok_or_else(|| format!("a contract cannot use the type `{name}` here"))
}
