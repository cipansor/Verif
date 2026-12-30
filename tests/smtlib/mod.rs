//! Reads the part of SMT-LIB2 the exporter writes, and works out what it says.
//!
//! It is as strict as a solver: a `Bool` where a bit vector belongs, two widths that
//! differ, a bit that is not there and a number that does not fit are errors.

use std::collections::HashMap;

/// Text in parentheses, taken apart.
#[derive(Debug, Clone, PartialEq)]
enum S {
    Atom(String),
    List(Vec<S>),
}

impl S {
    fn atom(&self) -> &str {
        match self {
            S::Atom(a) => a,
            S::List(_) => panic!("{self:?} where a name belongs"),
        }
    }

    fn list(&self) -> &[S] {
        match self {
            S::List(l) => l,
            S::Atom(_) => panic!("{self:?} where a list belongs"),
        }
    }

    fn number(&self) -> u32 {
        self.atom().parse().unwrap_or_else(|_| panic!("{self:?} where a number belongs"))
    }
}

/// A value and its sort.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Value {
    Bool(bool),
    Bits(u128, u32),
}

use Value::{Bits, Bool};

pub struct Script {
    /// Name, width and, if it is defined, what it is.
    names: Vec<(String, Sort, Option<S>)>,
    asserts: Vec<S>,
}

#[derive(Debug, Clone, Copy, PartialEq)]
enum Sort {
    Bool,
    Bits(u32),
}

fn parse(text: &str) -> Vec<S> {
    let mut open: Vec<Vec<S>> = vec![Vec::new()];
    for line in text.lines() {
        let line = line.split(';').next().unwrap_or("");
        let spaced = line.replace('(', " ( ").replace(')', " ) ");
        for token in spaced.split_whitespace() {
            match token {
                "(" => open.push(Vec::new()),
                ")" => {
                    let done = S::List(open.pop().expect("a list"));
                    open.last_mut().expect("too many closing parentheses").push(done);
                }
                atom => open.last_mut().unwrap().push(S::Atom(atom.into())),
            }
        }
    }
    assert_eq!(open.len(), 1, "a parenthesis is not closed");
    open.pop().unwrap()
}

fn sort(s: &S) -> Sort {
    match s {
        S::Atom(a) if a == "Bool" => Sort::Bool,
        s => match s.list() {
            [u, bv, w] if u.atom() == "_" && bv.atom() == "BitVec" => Sort::Bits(w.number()),
            other => panic!("{other:?} is no sort"),
        },
    }
}

pub fn read(text: &str) -> Script {
    let mut script = Script { names: Vec::new(), asserts: Vec::new() };
    let mut asked = false;
    for command in parse(text) {
        let c = command.list();
        match (c[0].atom(), &c[1..]) {
            ("set-logic", [l]) => assert_eq!(l.atom(), "QF_BV"),
            ("set-option" | "get-model", _) => {}
            ("check-sat", []) => asked = true,
            ("declare-fun", [name, args, of]) => {
                assert!(args.list().is_empty());
                script.define(name.atom(), sort(of), None);
            }
            ("define-fun", [name, args, of, body]) => {
                assert!(args.list().is_empty());
                script.define(name.atom(), sort(of), Some(body.clone()));
            }
            ("assert", [p]) => script.asserts.push(p.clone()),
            (other, _) => panic!("{other} is no command"),
        }
    }
    assert!(asked, "nothing is asked");
    script
}

impl Script {
    fn define(&mut self, name: &str, of: Sort, body: Option<S>) {
        assert!(self.names.iter().all(|(n, _, _)| n != name), "{name} is there twice");
        self.names.push((name.into(), of, body));
    }

    /// Whether everything asserted is true for one input.
    pub fn holds(&self, input: &dyn Fn(&str) -> u128) -> bool {
        let mut known = HashMap::new();
        for (name, of, body) in &self.names {
            // Only what comes before it is known to a definition.
            let v = match (body, of) {
                (None, Sort::Bits(w)) => bits(input(name), *w),
                (None, Sort::Bool) => panic!("a Bool is declared"),
                (Some(body), _) => value(body, &known),
            };
            let is = match v {
                Bool(_) => Sort::Bool,
                Bits(_, w) => Sort::Bits(w),
            };
            assert_eq!(is, *of, "{name}");
            known.insert(name.as_str(), v);
        }
        self.asserts.iter().all(|p| match value(p, &known) {
            Bool(b) => b,
            v => panic!("{v:?} is asserted"),
        })
    }
}

fn bits(v: u128, w: u32) -> Value {
    assert!((1..=128).contains(&w), "a width of {w}");
    assert!(w == 128 || v >> w == 0, "{v} does not fit {w} bits");
    Bits(v, w)
}

fn value(s: &S, known: &HashMap<&str, Value>) -> Value {
    let list = match s {
        S::Atom(a) => {
            return match a.as_str() {
                "true" => Bool(true),
                "false" => Bool(false),
                name => *known.get(name).unwrap_or_else(|| panic!("{name} is not known")),
            };
        }
        S::List(l) => l,
    };
    // `(_ bv5 8)`
    if let [S::Atom(u), S::Atom(number), w] = &list[..] {
        if u == "_" {
            let v = number.strip_prefix("bv").expect("a number").parse().expect("a number");
            return bits(v, w.number());
        }
    }
    let of: Vec<Value> = list[1..].iter().map(|a| value(a, known)).collect();
    // `((_ extract 3 0) x)`
    if let S::List(head) = &list[0] {
        let [Bits(v, w)] = of[..] else { panic!("{s:?}") };
        let n = |i: usize| head[i].number();
        assert_eq!(head[0].atom(), "_");
        return match head[1].atom() {
            "extract" => {
                assert!(w > n(2) && n(2) >= n(3), "{s:?}");
                bits(low(v >> n(3), n(2) - n(3) + 1), n(2) - n(3) + 1)
            }
            "zero_extend" => bits(v, w + n(2)),
            "sign_extend" => bits(low(signed(v, w) as u128, w + n(2)), w + n(2)),
            other => panic!("{other}"),
        };
    }
    let op = list[0].atom();
    match (op, &of[..]) {
        ("not", [Bool(a)]) => Bool(!a),
        ("and", [Bool(a), Bool(b)]) => Bool(a & b),
        ("or", [Bool(a), Bool(b)]) => Bool(a | b),
        ("xor", [Bool(a), Bool(b)]) => Bool(a ^ b),
        ("=", [Bool(a), Bool(b)]) => Bool(a == b),
        ("ite", [Bool(p), Bool(a), Bool(b)]) => Bool(if *p { *a } else { *b }),
        ("ite", [Bool(p), Bits(a, v), Bits(b, w)]) if v == w => Bits(if *p { *a } else { *b }, *w),
        ("bvnot", [Bits(a, w)]) => Bits(low(!a, *w), *w),
        (op, &[Bits(a, v), Bits(b, w)]) if v == w => {
            let (i, j) = (signed(a, w), signed(b, w));
            let shift =
                |f: &dyn Fn(u32) -> u128, past| if b < u128::from(w) { f(b as u32) } else { past };
            let r = match op {
                "=" => return Bool(a == b),
                "bvult" => return Bool(a < b),
                "bvule" => return Bool(a <= b),
                "bvslt" => return Bool(i < j),
                "bvsle" => return Bool(i <= j),
                "bvand" => a & b,
                "bvor" => a | b,
                "bvxor" => a ^ b,
                "bvadd" => a.wrapping_add(b),
                "bvsub" => a.wrapping_sub(b),
                "bvmul" => a.wrapping_mul(b),
                "bvudiv" => a.checked_div(b).unwrap_or(u128::MAX),
                "bvurem" => a.checked_rem(b).unwrap_or(a),
                "bvshl" => shift(&|k| a << k, 0),
                "bvlshr" => shift(&|k| a >> k, 0),
                "bvashr" => shift(&|k| (i >> k) as u128, (i >> 127) as u128),
                other => panic!("{other} is no operator"),
            };
            Bits(low(r, w), w)
        }
        _ => panic!("{op} of {of:?}"),
    }
}

fn low(v: u128, w: u32) -> u128 {
    v & (u128::MAX >> (128 - w))
}

fn signed(v: u128, w: u32) -> i128 {
    (v << (128 - w)) as i128 >> (128 - w)
}

/// What the reader is for: it does not take what a solver would not.
#[test]
fn the_reader_is_as_strict_as_a_solver() {
    let refused = [
        "(bvult (_ bv1 1) (or true false))",
        "(not (_ bv1 1))",
        "(bvnot (= (_ bv1 8) (_ bv2 8)))",
        "(= (_ bv300 8) (_ bv0 8))",
        "(= ((_ extract 15 0) (_ bv1 8)) (_ bv1 16))",
        "(= (bvadd (_ bv1 8) (_ bv1 16)) (_ bv2 8))",
        "(= x (_ bv0 8))",
        "(_ bv1 1)",
    ];
    for p in refused {
        let text = format!("(assert {p})(check-sat)");
        let read = std::panic::catch_unwind(|| read(&text).holds(&|_| 0));
        assert!(read.is_err(), "{p}");
    }
    let taken = "(declare-fun x () (_ BitVec 8))
        (define-fun y () (_ BitVec 8) (bvadd x ((_ zero_extend 4) ((_ extract 3 0) x))))
        (define-fun p () Bool (bvsle (_ bv128 8) y))
        (assert (and p (not (= y ((_ sign_extend 4) (_ bv14 4))))))
        (check-sat)";
    let script = read(taken);
    assert!(script.holds(&|_| 0x11) && !script.holds(&|_| 0xf7));
}
