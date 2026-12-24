//! From the text of a contract clause to its syntax, with Rust's precedence.

use crate::mir::contract::ast::{Arm, Expr, Pattern};
use crate::mir::contract::lex::{Tok, tokens};
use crate::mir::parse::{BinOp, Int, Num, Ty};

/// The most tokens a clause may have. `x + x + ...` nests without a parenthesis, so its
/// length is what bounds the depth of the tree.
const MAX_TOKENS: usize = 1024;

/// How deep a clause may nest. The parser recurses once a level.
const MAX_DEPTH: usize = 64;

pub(crate) fn parse(text: &str) -> Result<Expr, String> {
    let toks = tokens(text)?;
    if toks.is_empty() {
        return Err("the clause is empty".into());
    }
    if toks.len() > MAX_TOKENS {
        return Err("the clause is too long".into());
    }
    let mut p = Parser { toks, at: 0, depth: 0, no_struct: false };
    let e = p.expr()?;
    match p.peek() {
        None => Ok(e),
        Some(t) => Err(format!("unexpected `{t}`")),
    }
}

struct Parser {
    toks: Vec<Tok>,
    at: usize,
    depth: usize,
    /// True where `name {` starts a block and not a struct: before the braces of an `if` or
    /// a `match`.
    no_struct: bool,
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

    fn is(&self, op: &str) -> bool {
        self.is_at(0, op)
    }

    fn is_at(&self, ahead: usize, op: &str) -> bool {
        matches!(self.toks.get(self.at + ahead), Some(Tok::Op(o)) if *o == op)
    }

    fn eat(&mut self, op: &str) -> bool {
        let hit = self.is(op);
        self.at += usize::from(hit);
        hit
    }

    fn eat_word(&mut self, word: &str) -> bool {
        let hit = matches!(self.peek(), Some(Tok::Name(n)) if n == word);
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

    fn deeper<R>(
        &mut self,
        read: impl FnOnce(&mut Self) -> Result<R, String>,
    ) -> Result<R, String> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err("the clause nests too deeply".into());
        }
        let out = read(self)?;
        self.depth -= 1;
        Ok(out)
    }

    /// Read something in which `name {` is, or is not, a struct.
    fn with_struct<R>(
        &mut self,
        allowed: bool,
        read: impl FnOnce(&mut Self) -> Result<R, String>,
    ) -> Result<R, String> {
        let outer = std::mem::replace(&mut self.no_struct, !allowed);
        let out = read(self);
        self.no_struct = outer;
        out
    }

    /// Items between commas, up to the bracket that closes them.
    fn list<R>(
        &mut self,
        close: &str,
        mut one: impl FnMut(&mut Self) -> Result<R, String>,
    ) -> Result<Vec<R>, String> {
        self.with_struct(true, |p| {
            let mut out = Vec::new();
            while !p.eat(close) {
                out.push(one(p)?);
                if !p.eat(",") {
                    p.expect(close)?;
                    break;
                }
            }
            Ok(out)
        })
    }

    fn expr(&mut self) -> Result<Expr, String> {
        self.deeper(|p| {
            let from = if p.is("..") || p.is("..=") { None } else { Some(Box::new(p.or()?)) };
            let closed = p.is("..=");
            if !(p.eat("..") || p.eat("..=")) {
                return Ok(*from.expect("no range without a sign of one"));
            }
            let ends = match p.peek() {
                None => true,
                Some(Tok::Op(o)) => matches!(*o, ")" | "]" | "}" | "," | "{" | "=>" | ";"),
                _ => false,
            };
            let to = if ends && !closed { None } else { Some(Box::new(p.or()?)) };
            Ok(Expr::Range(from, to, closed))
        })
    }

    fn or(&mut self) -> Result<Expr, String> {
        let mut e = self.and()?;
        while self.eat("||") {
            e = Expr::Or(Box::new(e), Box::new(self.and()?));
        }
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
        while self.eat_word("as") {
            let Some(Tok::Name(ty)) = self.peek().cloned() else {
                return Err("expected a type after `as`".into());
            };
            self.at += 1;
            e = Expr::Cast(Box::new(e), number_type(&ty)?);
        }
        Ok(e)
    }

    fn unary(&mut self) -> Result<Expr, String> {
        self.deeper(|p| {
            Ok(if p.eat("!") {
                Expr::Not(Box::new(p.unary()?))
            } else if p.eat("-") {
                Expr::Neg(Box::new(p.unary()?))
            } else if p.eat("*") {
                Expr::Deref(Box::new(p.unary()?))
            } else if p.eat("&") || p.eat("&&") {
                // A reference stands for what it points at.
                p.eat_word("mut");
                p.unary()?
            } else {
                p.postfix()?
            })
        })
    }

    fn postfix(&mut self) -> Result<Expr, String> {
        let mut e = self.primary()?;
        loop {
            if self.eat("[") {
                let i = self.with_struct(true, Self::expr)?;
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
                        let ty = self.turbofish()?;
                        if self.eat("(") {
                            let mut args = self.list(")", Self::argument)?;
                            args.extend(ty.map(Expr::Name));
                            Expr::Method(Box::new(e), n, args)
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

    /// The type in `sum::<u32>()`, which becomes the last argument.
    fn turbofish(&mut self) -> Result<Option<String>, String> {
        if !(self.is(":") && self.is_at(1, ":") && self.is_at(2, "<")) {
            return Ok(None);
        }
        self.at += 3;
        let Some(Tok::Name(ty)) = self.peek().cloned() else {
            return Err("expected a type after `::<`".into());
        };
        self.at += 1;
        self.expect(">")?;
        Ok(Some(ty))
    }

    /// An argument of a method, which can be a closure.
    fn argument(&mut self) -> Result<Expr, String> {
        if self.eat("||") {
            return Ok(Expr::Closure(Vec::new(), Box::new(self.expr()?)));
        }
        if !self.eat("|") {
            return self.expr();
        }
        let params = self.list("|", |p| {
            let param = p.pattern()?;
            if p.eat(":") {
                p.skip_type()?;
            }
            Ok(param)
        })?;
        Ok(Expr::Closure(params, Box::new(self.expr()?)))
    }

    /// The type of a closure's parameter is what the method gives it.
    fn skip_type(&mut self) -> Result<(), String> {
        while self.eat("&") {}
        match self.peek() {
            Some(Tok::Name(_)) => {
                self.at += 1;
                Ok(())
            }
            _ => Err("expected a type after `:`".into()),
        }
    }

    fn primary(&mut self) -> Result<Expr, String> {
        let Some(t) = self.peek().cloned() else {
            return Err("the clause ends where a value is expected".into());
        };
        self.at += 1;
        match t {
            Tok::Num(k, None) => Ok(Expr::Int(k, None)),
            Tok::Num(k, Some(s)) => match number_type(&s)? {
                Num::Int(int) => Ok(Expr::Int(k, Some(int))),
                Num::Real(_) => unreachable!("it is another token"),
            },
            Tok::Float(x, None) => Ok(Expr::Float(x, None)),
            Tok::Float(x, Some(s)) => match number_type(&s)? {
                Num::Real(real) => Ok(Expr::Float(x, Some(real))),
                Num::Int(_) => unreachable!("it is another token"),
            },
            Tok::Char(c) => Ok(Expr::Char(c)),
            Tok::Str(s) => Ok(Expr::Str(s)),
            Tok::Byte(b) => Ok(Expr::Int(b.into(), Some(Int::U8))),
            Tok::Bytes(all) => {
                let each = all.into_iter().map(|b| Expr::Int(b.into(), Some(Int::U8)));
                Ok(Expr::Array(each.collect()))
            }
            Tok::Op("(") => self.parenthesis(),
            Tok::Op("[") => self.array(),
            Tok::Op("{") => {
                let e = self.with_struct(true, Self::expr)?;
                self.expect("}")?;
                Ok(e)
            }
            Tok::Name(n) => match n.as_str() {
                "true" | "false" => Ok(Expr::Bool(n == "true")),
                "if" => self.conditional(),
                "match" => self.cases(),
                "matches" if self.is("!") && self.is_at(1, "(") => self.matches(),
                "as" | "else" | "let" => Err(format!("unexpected `{n}` where a value is expected")),
                _ => self.named(n),
            },
            t => Err(format!("unexpected `{t}` where a value is expected")),
        }
    }

    fn named(&mut self, n: String) -> Result<Expr, String> {
        if self.eat("(") {
            let mut args = self.list(")", Self::expr)?;
            return match (n.as_str(), args.len()) {
                ("old", 1) => Ok(Expr::Old(Box::new(args.remove(0)))),
                ("old", _) => Err("`old` takes one value".into()),
                ("steps", 0) => Ok(Expr::Steps),
                _ => Ok(Expr::Call(n, args)),
            };
        }
        if self.no_struct || !self.eat("{") {
            return Ok(Expr::Name(n));
        }
        let fields = self.list("}", |p| {
            let field = p.field_name()?;
            let value = match p.eat(":") {
                true => p.expr()?,
                false => Expr::Name(field.clone()),
            };
            Ok((field, value))
        })?;
        Ok(Expr::Struct(n, fields))
    }

    fn field_name(&mut self) -> Result<String, String> {
        let name = match self.peek() {
            Some(Tok::Name(n)) if !n.contains("::") => n.clone(),
            Some(Tok::Num(k, None)) => k.to_string(),
            _ => return Err("expected the name of a field".into()),
        };
        self.at += 1;
        Ok(name)
    }

    fn parenthesis(&mut self) -> Result<Expr, String> {
        if self.eat(")") {
            return Ok(Expr::Tuple(Vec::new()));
        }
        let first = self.with_struct(true, Self::expr)?;
        if self.eat(")") {
            return Ok(first);
        }
        self.expect(",")?;
        let mut parts = vec![first];
        parts.extend(self.list(")", Self::expr)?);
        Ok(Expr::Tuple(parts))
    }

    fn array(&mut self) -> Result<Expr, String> {
        if self.eat("]") {
            return Ok(Expr::Array(Vec::new()));
        }
        let first = self.with_struct(true, Self::expr)?;
        if self.eat(";") {
            let n = self.with_struct(true, Self::expr)?;
            self.expect("]")?;
            return Ok(Expr::Repeat(Box::new(first), Box::new(n)));
        }
        let mut parts = vec![first];
        if self.eat(",") {
            parts.extend(self.list("]", Self::expr)?);
        } else {
            self.expect("]")?;
        }
        Ok(Expr::Array(parts))
    }

    fn block(&mut self) -> Result<Expr, String> {
        self.expect("{")?;
        let e = self.with_struct(true, Self::expr)?;
        self.expect("}")?;
        Ok(e)
    }

    /// `if a { b } else { c }`, after the `if`.
    fn conditional(&mut self) -> Result<Expr, String> {
        if self.eat_word("let") {
            return Err("a contract has no `if let`: write a `match`".into());
        }
        let c = self.with_struct(false, Self::expr)?;
        let a = self.block()?;
        if !self.eat_word("else") {
            return Err("an `if` in a contract needs an `else`".into());
        }
        let b = match self.eat_word("if") {
            true => self.deeper(Self::conditional)?,
            false => self.block()?,
        };
        Ok(Expr::If(Box::new(c), Box::new(a), Box::new(b)))
    }

    /// `match x { p => a, … }`, after the `match`.
    fn cases(&mut self) -> Result<Expr, String> {
        let of = self.with_struct(false, Self::expr)?;
        self.expect("{")?;
        let mut arms = Vec::new();
        while !self.eat("}") {
            let (pattern, guard) = self.with_struct(true, Self::guarded)?;
            self.expect("=>")?;
            let braces = self.is("{");
            let body = self.with_struct(true, Self::expr)?;
            arms.push(Arm { pattern, guard, body });
            if !self.eat(",") && !braces {
                self.expect("}")?;
                break;
            }
        }
        Ok(Expr::Match(Box::new(of), arms))
    }

    /// `matches!(x, p if c)`, after the first word.
    fn matches(&mut self) -> Result<Expr, String> {
        self.at += 2;
        let of = self.with_struct(true, Self::expr)?;
        self.expect(",")?;
        let (pattern, guard) = self.with_struct(true, Self::guarded)?;
        self.eat(",");
        self.expect(")")?;
        let hit = Arm { pattern, guard, body: Expr::Bool(true) };
        let miss = Arm { pattern: Pattern::Any, guard: None, body: Expr::Bool(false) };
        Ok(Expr::Match(Box::new(of), vec![hit, miss]))
    }

    fn guarded(&mut self) -> Result<(Pattern, Option<Expr>), String> {
        self.eat("|");
        let mut all = vec![self.pattern()?];
        while self.eat("|") {
            all.push(self.pattern()?);
        }
        let pattern = if all.len() == 1 { all.remove(0) } else { Pattern::Either(all) };
        let guard = if self.eat_word("if") { Some(self.expr()?) } else { None };
        Ok((pattern, guard))
    }

    /// A pattern without an `|` of its own outside parentheses.
    fn pattern(&mut self) -> Result<Pattern, String> {
        self.deeper(|p| {
            while p.eat("&") || p.eat("&&") {}
            if p.eat("..") {
                return Ok(Pattern::Rest);
            }
            if p.eat("(") {
                let mut parts = p.list(")", |p| Ok(p.guarded()?.0))?;
                return Ok(match (parts.len(), p.toks.get(p.at.wrapping_sub(2))) {
                    // `(p)` is `p`, and `(p,)` is a tuple.
                    (1, Some(t)) if *t != Tok::Op(",") => parts.remove(0),
                    _ => Pattern::Tuple(parts),
                });
            }
            let Some(Tok::Name(n)) = p.peek().cloned() else { return p.literal_pattern() };
            match n.as_str() {
                "_" => {
                    p.at += 1;
                    return Ok(Pattern::Any);
                }
                "true" | "false" => {
                    p.at += 1;
                    return Ok(Pattern::Value(Expr::Bool(n == "true")));
                }
                "ref" | "mut" => return Err(format!("a pattern in a contract has no `{n}`")),
                _ => {}
            }
            if p.is_at(1, "..") || p.is_at(1, "..=") {
                return p.literal_pattern();
            }
            p.at += 1;
            if p.eat("(") {
                return Ok(Pattern::Variant(n, p.list(")", |p| Ok(p.guarded()?.0))?));
            }
            if !p.eat("{") {
                return Ok(Pattern::Name(n));
            }
            let fields = p.list("}", |p| {
                if p.eat("..") {
                    return Ok((String::new(), Pattern::Rest));
                }
                let field = p.field_name()?;
                let inner = match p.eat(":") {
                    true => p.guarded()?.0,
                    false => Pattern::Name(field.clone()),
                };
                Ok((field, inner))
            })?;
            Ok(Pattern::Struct(n, fields))
        })
    }

    /// A literal or a range of them.
    fn literal_pattern(&mut self) -> Result<Pattern, String> {
        let from = self.cast()?;
        let closed = self.is("..=");
        if !(self.eat("..") || self.eat("..=")) {
            return Ok(Pattern::Value(from));
        }
        let ends = matches!(self.peek(), None | Some(Tok::Op("=>" | ")" | "," | "|" | "}")));
        let ends = ends || matches!(self.peek(), Some(Tok::Name(n)) if n == "if");
        let to = if ends && !closed { None } else { Some(self.cast()?) };
        Ok(Pattern::Range(Some(from), to, closed))
    }
}

fn number_type(name: &str) -> Result<Num, String> {
    Num::of(&Ty::parse(name)).ok_or_else(|| format!("a contract cannot use the type `{name}` here"))
}
