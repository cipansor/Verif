//! What a clause means, and which clauses are refused.
//!
//! The rules are Rust's, so rustc is the oracle: [`random_clauses_mean_what_rustc_says`]
//! asks it about expressions nobody chose. The tables name the cases by hand, and cover
//! what a contract adds to Rust.

use super::{Clause, Need, Scope, Truth, Words};
use crate::mir::exec::{Index, Layouts, Memory, Symbols, Value};
use crate::mir::parse::Ty;
use crate::mir::spec::Specs;
use crate::smt::{self, Pred};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::process::Command;

/// The names a clause can use here.
const NAMES: &[(&str, &str)] = &[
    ("x", "u8"),
    ("z", "u8"),
    ("y", "i8"),
    ("w", "u16"),
    ("v", "i16"),
    ("u", "u32"),
    ("n", "usize"),
    ("h", "u128"),
    ("j", "i128"),
    ("c", "char"),
    ("p", "bool"),
    ("a", "[u8; 4]"),
    ("s", "&[u8]"),
    ("t", "(u8, bool)"),
    ("o", "Option<u8>"),
    ("r", "Result<u8, i8>"),
    ("ret", "u8"),
];

/// What a clause says about one input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Says {
    True,
    False,
    /// Neither: it names the payload of a variant the value is not.
    Neither,
    /// It has no meaning: an index out of range, or a division by zero.
    Nothing,
    /// The term is deeper than the evaluator walks.
    TooDeep,
}

/// The value behind a reference to an input.
fn mem_value(cx: &Symbols<'_>, v: &Value) -> Value {
    match cx.force(v) {
        Value::Ref(at) => cx.force(&Memory::default().read_target(cx, &at)),
        v => v,
    }
}

/// Read a clause over [`NAMES`], and hand its meaning to `f`.
fn meaning<R>(
    text: &str,
    f: impl FnOnce(Truth, Vec<Need>, &Symbols<'_>) -> R,
) -> Result<R, String> {
    smt::with_fresh(|| {
        let specs = Specs::default();
        let cx = Symbols::new(Layouts::new(&specs.krate), 0);
        let mut names: BTreeMap<_, _> =
            NAMES.iter().map(|(n, ty)| (n.to_string(), cx.any(&Ty::parse(ty), n))).collect();
        let ret = names.remove("ret");
        let (words, unclear) = (Words::default(), BTreeMap::new());
        let mem = Memory::default();
        let scope = Scope {
            cx: &cx,
            names: &names,
            unclear: &unclear,
            words: &words,
            now: &mem,
            entry: Some((&names, &mem)),
            ret: ret.as_ref(),
            steps: None,
        };
        // An input can give these numbers whether or not the clause names them.
        for name in ["a", "s"] {
            let Value::Seq(seq) = mem_value(&cx, &names[name]) else { panic!("a sequence") };
            (0..4).for_each(|k| drop(cx.force(&cx.element(&seq, Index::At(k)))));
        }
        let clause = Clause::read(text)?;
        let (truth, needs) = scope.truth(&clause.expr).map_err(|e| clause.blame(e))?;
        Ok(f(truth, needs, &cx))
    })
}

/// Read a clause once, and ask it about inputs. An input is given by the names a witness
/// would use (`x`, `s.len()`, `a[1]`, and an enum's own name for its variant), and is
/// zero where it is not given.
fn read(text: &str, inputs: &[&[(&str, u128)]]) -> Result<Vec<Says>, String> {
    meaning(text, |truth, needs, cx| {
        let labels: BTreeMap<u32, String> = cx.names().into_iter().collect();
        let facts = smt::all(&cx.take_facts());
        // An element at an index that depends on the input has no number of its own.
        let is_fixed = |label: &str| {
            let mut indices = label.split('[').skip(1);
            indices.all(|i| i.starts_with(|c: char| c.is_ascii_digit()))
        };
        let ask = |input: &&[(&str, u128)]| {
            let of = |label: &str| input.iter().find(|(n, _)| *n == label).map_or(0, |(_, v)| *v);
            let env = |i: u32| labels.get(&i).filter(|l| is_fixed(l)).map(|l| of(l));
            // A clause about a whole slice is a question to the engine, with the input as
            // what is given.
            let given = labels.iter().filter(|(_, l)| is_fixed(l)).fold(facts, |all, (i, l)| {
                let v = smt::var_named(*i, smt::var_width(*i));
                smt::and(all, smt::eq_const(v, of(l)))
            });
            let certain = |p: Pred| {
                cx.assume(given);
                let certain = cx.certain(p);
                cx.take_facts();
                certain
            };
            let first = |answers: &[(Pred, Says)]| {
                let known = answers.iter().find(|(p, _)| smt::evaluate_pred(*p, env) == Some(true));
                known.or_else(|| answers.iter().find(|(p, _)| certain(*p))).map(|(_, s)| *s)
            };
            for need in &needs {
                let met = [(need.cond, Says::True), (smt::not(need.cond), Says::Nothing)];
                match first(&met) {
                    Some(Says::True) => {}
                    other => return other.unwrap_or(Says::TooDeep),
                }
            }
            let neither = smt::not(smt::or(truth.yes, truth.no));
            let answers =
                [(truth.yes, Says::True), (truth.no, Says::False), (neither, Says::Neither)];
            assert!(!certain(smt::and(truth.yes, truth.no)), "`{text}` is both true and false");
            first(&answers).unwrap_or(Says::TooDeep)
        };
        inputs.iter().map(ask).collect()
    })
}

/// Clauses that are true of every input that gives them a meaning.
fn always(clauses: &[&str]) {
    for text in clauses {
        let certain = meaning(text, |truth, needs, cx| {
            let given: Vec<_> = needs.iter().map(|n| n.cond).collect();
            cx.certain(smt::implies(smt::all(&given), truth.yes))
        });
        assert_eq!(certain, Ok(true), "`{text}`");
    }
}

fn says(text: &str, input: &[(&str, u128)]) -> Says {
    read(text, &[input]).unwrap_or_else(|e| panic!("{e}"))[0]
}

/// Clauses rustc rejects, or whose answer would depend on something they do not say.
fn refused(clauses: &[&str]) {
    for text in clauses {
        if let Ok(s) = read(text, &[&[]]) {
            panic!("`{text}` must be refused, but is {:?} at zero", s[0]);
        }
    }
}

fn reads(clauses: &[&str]) {
    for text in clauses {
        read(text, &[&[]]).unwrap_or_else(|e| panic!("{e}"));
    }
}

fn holds(clauses: &[&str]) {
    for text in clauses {
        assert_eq!(says(text, &[]), Says::True, "`{text}`");
    }
}

#[test]
fn precedence_is_rust_s() {
    let x1 = &[("x", 1), ("z", 3)];
    for (text, want) in [
        ("x & 1 + 1 == 0", Says::True),
        ("x + 1 << 1 == 4", Says::True),
        ("x | 1 ^ 1 == 1", Says::True),
        ("8 / 4 / 2 == 1", Says::True),
        ("z - 1 - 1 == 1", Says::True),
        ("x == 1 || x == 2 && x == 3", Says::True),
        ("-7 % 3 == -1", Says::True),
        ("!x == 254", Says::True),
        ("!x as u16 == 254", Says::True),
        ("!(x == 1)", Says::False),
        ("-y as u8 == 0", Says::True),
    ] {
        assert_eq!(says(text, x1), want, "`{text}`");
    }
    refused(&["x == 1 == p", "0 < x < 3", "x = 1", "x == ", "(x == 1", "x == 1)", ""]);
}

#[test]
fn literals() {
    holds(&[
        "0xFF == 255",
        "0b1010 == 10",
        "0o17 == 15",
        "0xFF_FF == 65535",
        "1_000 == 1000",
        "0xFFu8 == 255",
        "100_ == 100",
        "'0' as u32 == 48",
        "'\\n' as u32 == 10",
        "'\\'' as u32 == 39",
        "'\\x41' == 'A'",
        "'\\u{1F600}' as u32 == 0x1F600",
        "'\u{130}' as u32 == 0x130",
        "c == '\\0'",
        "b'a' == 97",
        "b'\\'' == 39 && b'\"' == 34",
        "b'\\xff' == 255",
        "b' ' as char == ' '",
        "b\"\\x00\\xfe\\n\" == [0, 254, 10]",
        "b\"ab\".len() == 2",
    ]);
    refused(&[
        "b'' == x",
        "b''' == x",
        "b'ab' == x",
        "b'\\u{61}' == x",
        "b'\\x4' == x",
        "b'\u{e9}' == x",
        "b\"\\u{61}\" == [97]",
        "b'a' == u",
        "b'a' == 'a'",
        "b\"ab == x",
        "x == 0b12",
        "x == 0o9",
        "x == 0xg",
        "x == 0xFFg",
        "x == 0XFF",
        "18446744073709551616 == u",
        "'ab' == c",
        "'\\q' == c",
        "'a == c",
        "'' == c",
        "'\\u{110000}' == c",
        "x == '0'",
        // Two past `u128::MAX`.
        "340282366920938463463374607431768211457 == h",
    ]);
}

#[test]
fn a_literal_has_the_type_it_meets_and_must_fit_it() {
    reads(&[
        "x <= 255",
        "y <= 127",
        "y >= -128",
        "y == -128i8",
        "v == -32768i16",
        "127 <= i8::MAX",
        "v == 255",
        "(x as i16) == 255",
        "x <= 100 + 44",
        "x as u16 <= 200 + 100",
        "y == !127",
        "v == !128",
        "x == !128 && y == 127",
        "y <= -1",
        "y + -1 <= 0",
        "y ^ -1 == 0",
        "x <= 2 * 3 % 4",
        "y == 100 / 2",
        "y == -100 / 2",
        "-1 <= 0",
        "-1i8 <= 0i8",
        "x == 128 && y == i8::MIN",
        "y == -128i8 && y == i8::MIN",
        "u <= 4294967295",
        "h <= 340282366920938463463374607431768211455",
        "h <= 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff",
        "j <= 170141183460469231731687303715884105727",
        "j >= -170141183460469231731687303715884105728",
        "j == i128::MIN && h == u128::MAX",
        "x as u128 == 0",
    ]);
    refused(&[
        "u <= 4294967296",
        "n <= 18446744073709551616",
        "h <= 340282366920938463463374607431768211456",
        "j <= 170141183460469231731687303715884105728",
        "j >= -170141183460469231731687303715884105729",
        "h == -1",
        "h <= u128::MAX + 1",
        "j == i128::MIN - 1",
        "j == -i128::MIN",
        "h <= 1 << 128",
        "h == u64::MAX",
        "x <= 256",
        "y <= 128",
        "y >= -129",
        "y == 128i8",
        "y == -(-128)",
        "v == 32768i16",
        "128 <= i8::MAX",
        "x <= 200 + 100",
        "x >= 0 - 1",
        "x <= 200 * 2",
        "y <= i8::MAX + 1",
        "y <= 127 + 1",
        "y == i8::MIN / -1",
        "y == i8::MIN % -1",
        "y == 128 - 63",
        "y == (2 & 128)",
        "y == (200 & 63)",
        "y <= (!128)",
        "y == !(!1 - 200)",
        // `-` needs a signed type.
        "x == -1",
        "x + -1 >= 0",
        "-x >= 0",
        "x == -0",
        "-1 == 0u8",
        // Division by a written zero.
        "x / 0 == 0",
        "x % (1 - 1) == 0",
    ]);
    // `!0` is an `i32` when nothing says otherwise.
    holds(&["!0 == -1", "!0 != 255", "(!0 >> 1) == -1", "!4 == -5"]);
}

#[test]
fn no_two_integer_types_meet() {
    let ints = ["x", "y", "w", "v", "u", "n", "h", "j"];
    for a in ints {
        for b in ints.iter().filter(|b| **b != a) {
            for op in ["==", "!=", "<", "<=", ">", ">="] {
                refused(&[&format!("{a} {op} {b}")]);
            }
            for op in ["+", "-", "*", "/", "%", "&", "|", "^"] {
                refused(&[&format!("({a} {op} {b}) == 0")]);
            }
            // A shift's amount has a type of its own.
            reads(&[&format!("({a} << {b}) == 0")]);
        }
    }
    refused(&[
        "1i8 == 1i16",
        "-1i8 < (x as i16)",
        "(x as i16) < i8::MIN",
        "(1u8 & 1) == y",
        "(-1i8 & 1) == x",
        "p == 1",
        "c == 65",
        "x == p",
        "x",
        "!x",
    ]);
}

#[test]
fn a_shift_is_refused_at_the_width_of_its_operand() {
    reads(&[
        "(x >> 7) == 0",
        "(1 << 4) == x",
        "(x >> 1 + 1) == 0",
        "(w << 15) == 0",
        "!0 >> 0 == -1",
    ]);
    refused(&[
        "(x >> 8) == 0",
        "(255 >> 8) <= x",
        "(x << -1) == 0",
        // The amount is an `i32` of its own, 256 rather than the 0 it is at eight bits.
        "x >> (2 << 7) == 0",
    ]);
}

#[test]
fn a_cast_extends_by_its_source() {
    let m1 = &[("y", 0xff), ("x", 0xff), ("v", 300)];
    for text in [
        "y as i16 == -1",
        "y as u16 == 65535",
        "x as i16 == 255",
        "x as i8 == -1",
        "v as u8 == 44",
        "y as u8 as u16 == 255",
        "y as u16 as i32 == 65535",
        "128i16 as i32 == 128",
        "-1 as i32 == -1",
        "p as u8 == 0",
        "x as char as u32 == 255",
        "(3 << 7) as u32 == 384",
    ] {
        assert_eq!(says(text, m1), Says::True, "`{text}`");
    }
    refused(&["x as bool", "w as char == c", "x as Foo == 1"]);
}

#[test]
fn a_clause_that_overflows_is_neither_true_nor_false() {
    let top = &[("x", 255), ("z", 1), ("y", 0x80)];
    for text in ["x + z == 0", "z - x == 2", "x * x == 1", "y - 1 == 127", "-y == y", "-y != y"] {
        assert_eq!(says(text, top), Says::Neither, "`{text}`");
        assert_eq!(says(&format!("!({text})"), top), Says::Neither, "`{text}`");
        // Unless it makes no difference.
        assert_eq!(says(&format!("{text} || z == 1"), top), Says::True, "`{text}`");
        assert_eq!(says(&format!("z == 1 && z != 1 && {text}"), top), Says::False, "`{text}`");
    }
    for text in [
        "x + 0 == 255",
        "x as u16 + z as u16 == 256",
        "x.wrapping_add(z) == 0",
        "y.wrapping_neg() == y",
        "200u8.wrapping_add(100u8) == 44",
        "z.wrapping_neg() == 255",
    ] {
        assert_eq!(says(text, top), Says::True, "`{text}`");
    }
    // An operand is still range-checked, and the receiver still needs a type.
    refused(&["x.wrapping_add(300) == 0", "1.wrapping_add(2) == 3", "x.wrapping_add(y) == 0"]);
}

/// What a clause names has to exist: an element in range, a divisor that is not zero.
#[test]
fn a_clause_owes_what_its_operands_need() {
    let at = |n, x| [("n", n), ("x", x), ("s.len()", 2), ("a[3]", 9), ("z", 7)];
    assert_ne!(says("a[n] == 9", &at(3, 0)), Says::Nothing);
    assert_eq!(says("a[n] == 9", &at(4, 0)), Says::Nothing);
    assert_ne!(says("s[n] == 0", &at(1, 0)), Says::Nothing);
    assert_eq!(says("s[n] == 0", &at(2, 0)), Says::Nothing);
    // One element, however its index is written.
    always(&["n != 3 || a[n] == a[3]", "n != 1 || s[n] == s[1]", "n >= s.len() || s[n] == s[n]"]);
    assert_eq!(says("z / x == 7", &at(0, 1)), Says::True);
    assert_eq!(says("z / x == 7", &at(0, 0)), Says::Nothing);
    // A guard that Rust would stop at is a guard here.
    assert_eq!(says("x != 0 && z / x == 7", &at(0, 0)), Says::False);
    assert_eq!(says("n >= s.len() || s[n] == 0", &at(5, 0)), Says::True);
    assert_eq!(says("a[4] == 0", &[]), Says::Nothing);
    refused(&["a[x] == 0", "a[-1] == 0"]);
}

#[test]
fn parts_and_methods() {
    let at = &[("s.len()", 2), ("s[1]", 5), ("t.0", 3), ("t.1", 1), ("ret", 3)];
    for text in [
        "s.len() == 2",
        "!s.is_empty()",
        "s[1] == 5",
        "a.len() == 4",
        "t.0 == 3 && t.1",
        "ret == t.0",
        "result == t.0",
        "old(x) == x",
        "o.is_none()",
        "r.is_ok()",
    ] {
        assert_eq!(says(text, at), Says::True, "`{text}`");
    }
    refused(&[
        "t.2 == 0",
        "x.0 == 0",
        "*x == x",
        "s.lo == 0",
        "nope == 0",
        "x.len() == 0",
        "x.is_some()",
        "f(x) == 0",
        "old() == 0",
        "o == 0",
    ]);
}

/// An atom about a payload is true or false only where the value has that payload, and
/// neither is its negation.
#[test]
fn a_payload_is_compared_only_where_it_exists() {
    let ok = |v| [("r", 0), ("r.Ok", v)];
    let err = |v| [("r", 1), ("r.Err", v)];
    for (text, at_ok_9, at_err_9) in [
        ("r.Ok == 9", Says::True, Says::Neither),
        ("!(r.Ok == 9)", Says::False, Says::Neither),
        ("r.Ok != 9", Says::False, Says::Neither),
        ("!(r.Ok == 9 && r.Err == 9)", Says::Neither, Says::Neither),
        ("r.Ok == 9 || r.Err == 9", Says::True, Says::True),
        ("r.is_err() || r.Ok == 9", Says::True, Says::True),
        ("r.is_ok() && r.Ok == 9", Says::True, Says::False),
        ("r.is_ok()", Says::True, Says::False),
        ("!r.is_ok()", Says::False, Says::True),
        ("(r.is_ok()) == true", Says::True, Says::False),
    ] {
        assert_eq!(says(text, &ok(9)), at_ok_9, "`{text}` of Ok(9)");
        assert_eq!(says(text, &err(9)), at_err_9, "`{text}` of Err(9)");
    }
    refused(&["r.Some == 1", "o.Ok == 1", "o.None == 1", "r.Ok == r.Err"]);
}

#[test]
fn nesting_is_bounded_and_not_by_the_stack() {
    let deep = |n: usize| format!("{}x{} == 0", "(".repeat(n), ")".repeat(n));
    reads(&[&deep(20)]);
    refused(&[&deep(5_000), &format!("{}p", "!".repeat(5_000)), &"x + ".repeat(20_000)]);
}

/// A source of numbers that is the same on every run.
struct Dice {
    seed: u64,
    /// Whether to use more of the language than numbers.
    wide: bool,
}

impl Dice {
    fn roll(&mut self, n: usize) -> usize {
        self.seed = self.seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.seed >> 33) % n as u64) as usize
    }

    fn pick<'t>(&mut self, of: &[&'t str]) -> &'t str {
        of[self.roll(of.len())]
    }

    /// An expression that is most often of the wanted type.
    fn int(&mut self, want: &str, depth: usize) -> String {
        const INTS: [&str; 7] = ["u8", "i8", "u16", "i16", "u32", "u128", "i128"];
        let ty = if self.roll(25) == 0 { self.pick(&INTS) } else { want };
        if depth == 0 || self.roll(5) == 0 {
            let name = match ty {
                "u8" => self.pick(&["x", "z", "t.0", "a[1]"]),
                "i8" => "y",
                "u16" => "w",
                "i16" => "v",
                "u32" => "u",
                "u128" => "h",
                _ => "j",
            };
            return match self.roll(8) {
                0..=3 => name.into(),
                4 => format!("{ty}::{}", self.pick(&["MIN", "MAX"])),
                5 => format!("{}{ty}", self.pick(&["0", "1", "5", "100", "128", "200"])),
                _ => self
                    .pick(&[
                        "0",
                        "1",
                        "2",
                        "3",
                        "7",
                        "8",
                        "63",
                        "100",
                        "127",
                        "128",
                        "200",
                        "255",
                        "300",
                        "18446744073709551616",
                    ])
                    .into(),
            };
        }
        let a = self.int(ty, depth - 1);
        match self.roll(if self.wide { 21 } else { 14 }) {
            14 => {
                let m = self.pick(&["min", "max", "saturating_add", "saturating_sub"]);
                format!("{a}.{m}({})", self.int(ty, depth - 1))
            }
            15 => format!(
                "(if {} {{ {a} }} else {{ {} }})",
                self.truth(depth - 1),
                self.int(ty, depth - 1)
            ),
            16 => format!(
                "(match x {{ 0 => {a}, 1..=7 | 200 => {}, k if k == z => {}, _ => {a} }})",
                self.int(ty, depth - 1),
                self.int(ty, depth - 1)
            ),
            17 => format!(
                "(match t {{ (0, _) => {a}, (_, true) => {}, _ => {a} }})",
                self.int(ty, depth - 1)
            ),
            18 => {
                let m = self.pick(&["count_ones", "leading_zeros", "trailing_zeros"]);
                format!("({a}.{m}() as {ty})")
            }
            19 if ty == "u8" => self
                .pick(&[
                    "a.iter().sum::<u8>()",
                    "a.iter().copied().max().unwrap()",
                    "o.unwrap_or(9)",
                    "o.map_or(3, |v| v / 2)",
                    "(a.iter().filter(|e| **e > x).count() as u8)",
                    "a[1..].first().copied().unwrap_or(x)",
                    "(match o { Some(v) if v > 3 => v, Some(_) => x, None => z })",
                    "y.unsigned_abs()",
                    "x.abs_diff(z)",
                    "(s.len() as u8)",
                    "s.first().copied().unwrap_or(1)",
                    "s.last().map_or(0, |v| *v)",
                    "s.get(n).copied().unwrap_or(z)",
                    "s.iter().copied().max().unwrap_or(5)",
                    "s.iter().min().copied().unwrap_or(5)",
                    "(s.iter().position(|v| *v == x).unwrap_or(9) as u8)",
                ])
                .into(),
            19 | 20 => format!("({a} & 7).pow(2)"),
            0 => format!("(-{a})"),
            1 | 2 => format!("(!{a})"),
            3 | 4 => {
                let from = self.pick(&INTS);
                format!("({} as {ty})", self.int(from, depth - 1))
            }
            5 | 6 => {
                let n = if self.roll(4) == 0 { "8" } else { self.pick(&["0", "1", "3", "7"]) };
                let op = self.pick(&["<<", ">>"]);
                match self.roll(3) {
                    0 => {
                        // One that can be too large is something the contract owes.
                        let (ty, n) = (self.pick(&INTS), self.pick(&["0", "1", "3", "7"]));
                        format!("({a} {op} ({} & {n}))", self.int(ty, depth - 1))
                    }
                    _ => format!("({a} {op} {n})"),
                }
            }
            7 => {
                let op = self.pick(&["add", "sub", "mul"]);
                format!("{a}.wrapping_{op}({})", self.int(ty, depth - 1))
            }
            _ => {
                let op = self.pick(&["+", "-", "*", "/", "%", "&", "|", "^"]);
                format!("({a} {op} {})", self.int(ty, depth - 1))
            }
        }
    }

    /// Something about the whole of an array or a slice, or about an enum or a tuple.
    fn whole(&mut self, depth: usize) -> String {
        let s = self.pick(&["a", "s", "s", "s"]);
        let op = self.pick(&["==", "!=", "<", "<=", ">", ">="]);
        let v = self.int("u8", depth.min(1));
        let all = self.pick(&["all", "any"]);
        match self.roll(17) {
            0 => format!("{s}.iter().{all}(|e| *e {op} {v})"),
            1 => format!("(0..{s}.len()).{all}(|i| {s}[i] {op} {v} || i == n)"),
            2 => format!("{s}.contains(&{v})"),
            3 => format!("{s}.is_sorted()"),
            4 => format!("{s}.windows(2).{all}(|w| w[0] {op} w[1])"),
            5 => format!("{s}.iter().enumerate().{all}(|(i, e)| i < 2 || *e {op} {v})"),
            6 => format!("{s}.iter().zip(a.iter()).{all}(|(l, r)| l {op} r)"),
            7 => format!("(0..{s}.len()).{all}(|i| (0..i).all(|j| {s}[j] {op} {s}[i]))"),
            8 => format!("{s}.iter().skip(1).{all}(|e| *e {op} {v})"),
            9 => format!("{s}.iter().take(n).rev().{all}(|&e| e {op} {v})"),
            10 => format!("{s}.iter().filter(|e| **e > {v}).{all}(|e| *e {op} x)"),
            11 => self
                .pick(&[
                    "s == [1, 2]",
                    "s[..1] == a[..1]",
                    "a[..2] == a[2..]",
                    "s.starts_with(&a[..1])",
                    "s.ends_with(&[1])",
                    "s.first() == a.first()",
                    "s.iter().copied().max() == Some(3)",
                    "s.iter().position(|v| *v == 1) == Some(1)",
                    "s == a",
                    "s[n..].iter().all(|v| *v > 0)",
                    "s.iter().map(|v| v / 2).all(|v| v < 3)",
                ])
                .into(),
            12 => format!("o == Some({v})"),
            13 => format!("o.is_some_and(|v| v {op} {v})"),
            14 => format!("t == ({v}, p)"),
            15 => format!("x.checked_add(z) == Some({v})"),
            _ => format!("matches!(o, Some(3..=9) | None) || matches!(t, (1, _)) == (x {op} {v})"),
        }
    }

    fn truth(&mut self, depth: usize) -> String {
        if self.wide && self.roll(3) == 0 {
            return self.whole(depth);
        }
        match self.roll(if depth == 0 { 6 } else { 10 }) {
            0 => self.pick(&["p", "t.1", "true", "x == 3", "c == 'a'"]).into(),
            6 => format!("!({})", self.truth(depth - 1)),
            7 | 8 => {
                let op = self.pick(&["&&", "||"]);
                format!("({} {op} {})", self.truth(depth - 1), self.truth(depth - 1))
            }
            9 => format!("p == ({})", self.truth(depth - 1)),
            _ => {
                let ty = self.pick(&["u8", "i8", "u16", "i16", "u32", "u128", "i128"]);
                let op = self.pick(&["==", "!=", "<", "<=", ">", ">="]);
                format!("{} {op} {}", self.int(ty, depth.min(2)), self.int(ty, depth.min(2)))
            }
        }
    }
}

/// One input to the clauses. Rust and the reader both get it.
struct Input {
    /// Those of [`LABELS`].
    plain: [u128; 13],
    a: [u128; 4],
    s: Vec<u128>,
    o: Option<u128>,
}

const LABELS: [&str; 13] = ["x", "z", "y", "w", "v", "u", "c", "p", "t.0", "t.1", "n", "h", "j"];

impl Input {
    fn new(dice: &mut Dice) -> Input {
        const EDGES: [u128; 9] = [0, 1, 2, 3, 7, 0x7f, 0x80, 0xff, 0x8000];
        let mut edge = || EDGES[dice.roll(9)];
        let plain = LABELS.map(|l| match l {
            "w" | "v" | "u" => edge(),
            "p" | "t.1" | "n" => edge() % 2,
            // Every other one is far from zero.
            "h" | "j" => match edge() {
                k if k % 2 == 0 => k,
                k => !(k << 120 | k >> 1),
            },
            _ => edge() & 0xff,
        });
        let a = [0; 4].map(|_| edge() & 0xff);
        let s = (0..edge() % 5).map(|_| edge() & 3).collect();
        let o = (edge() != 1).then(|| edge() & 0xff);
        Input { plain, a, s, o }
    }

    fn rust(&self) -> String {
        let [x, z, y, w, v, u, c, p, t0, t1, n, h, j] = self.plain;
        let (a, s, o) = (self.a, &self.s, self.o);
        format!(
            "({x}, {z}, {y}u8 as i8, {w}, {v}u16 as i16, {u}, {c}u8 as char, {}, ({t0}, {}), {n}, \
             {h}, {j}u128 as i128, {a:?}, &{s:?}, {o:?})",
            p == 1,
            t1 == 1
        )
    }

    fn named(&self) -> Vec<(String, u128)> {
        let mut out: Vec<(String, u128)> =
            LABELS.iter().zip(self.plain).map(|(l, v)| (l.to_string(), v)).collect();
        out.extend(self.a.iter().enumerate().map(|(i, v)| (format!("a[{i}]"), *v)));
        out.push(("s.len()".into(), self.s.len() as u128));
        out.extend(self.s.iter().enumerate().map(|(i, v)| (format!("s[{i}]"), *v)));
        out.push(("o".into(), u128::from(self.o.is_some())));
        out.extend(self.o.map(|v| ("o.Some".to_string(), v)));
        out
    }
}

/// Clauses against the compiler: what it rejects is refused here, and what both accept has
/// one value on every input tried. Where Rust would panic the clause is neither true nor
/// false, or owes something the input does not meet.
///
/// Returns how many clauses were compared, and why each of the others was refused.
fn compare_with_rustc(name: &str, clauses: &[String], inputs: &[Input]) -> (usize, Vec<String>) {
    let rustc = std::env::var("VERIF_RUSTC").unwrap_or_else(|_| "rustc".into());
    if Command::new(&rustc).arg("-V").output().is_err() {
        eprintln!("skipped: no `{rustc}` to compare with");
        return (usize::MAX, Vec::new());
    }
    const PARAMS: &str = "x: u8, z: u8, y: i8, w: u16, v: i16, u: u32, c: char, p: bool, \
                          t: (u8, bool), n: usize, h: u128, j: i128, \
                          a: [u8; 4], s: &'static [u8], o: Option<u8>";
    let types: Vec<&str> = PARAMS.split(", ").collect();
    let types = types.join(", ").replace("t: ", "");
    let types: Vec<String> =
        types.split(", ").map(|p| p.split(": ").last().unwrap().to_string()).collect();
    let types = types.join(", ");
    // One function per line, so an error's line names its clause.
    let program = |keep: &BTreeSet<usize>| {
        let mut src = String::new();
        for (i, text) in clauses.iter().enumerate() {
            if keep.contains(&i) {
                write!(src, "fn f{i}({PARAMS}) -> bool {{ {text} }}").unwrap();
            }
            src.push('\n');
        }
        let table = |name: &str, ty: &str, rows: Vec<String>| {
            format!("static {name}: [{ty}; {}] = [{}];\n", rows.len(), rows.join(", "))
        };
        let clauses = keep.iter().map(|i| format!("f{i}")).collect();
        src += &table("CLAUSES", &format!("fn({types}) -> bool"), clauses);
        src += &table("INPUTS", &format!("({types})"), inputs.iter().map(Input::rust).collect());
        src += "fn main() {
            std::panic::set_hook(Box::new(|_| ()));
            for f in CLAUSES {
                for (x, z, y, w, v, u, c, p, t, n, h, j, a, s, o) in INPUTS {
                    let r = std::panic::catch_unwind(|| f(x, z, y, w, v, u, c, p, t, n, h, j, a, s, o));
                    print!(\"{}\", match r { Ok(true) => 't', Ok(false) => 'f', Err(_) => 'p' });
                }
            }
        }";
        src
    };
    let dir = std::env::temp_dir().join(format!("verif-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (src, exe) = (dir.join("c.rs"), dir.join("c"));
    let mut keep: BTreeSet<usize> = (0..clauses.len()).collect();
    // Type errors stop rustc before it looks for overflowing constants, so a second round
    // finds those.
    let build = |checks: &str| {
        Command::new(&rustc)
            .args(["--edition", "2021", "-Awarnings", "-Cdebuginfo=0", "--error-format=short"])
            .arg(format!("-Coverflow-checks={checks}"))
            .arg("-o")
            .args([&exe, &src])
            .output()
            .unwrap()
    };
    let run = || String::from_utf8(Command::new(&exe).output().unwrap().stdout).unwrap();
    let checked = loop {
        std::fs::write(&src, program(&keep)).unwrap();
        let out = build("on");
        if out.status.success() {
            break run();
        }
        let errors = String::from_utf8_lossy(&out.stderr);
        let before = keep.len();
        for line in errors.lines().filter(|l| l.contains(": error")) {
            let at = line.split("c.rs:").nth(1).and_then(|r| r.split(':').next());
            if let Some(n) = at.and_then(|n| n.parse::<usize>().ok()) {
                keep.remove(&(n - 1));
            }
        }
        assert!(keep.len() < before, "rustc failed for no clause's sake:\n{errors}");
    };
    // Once more with what does not fit its type cut off instead of a panic.
    assert!(build("off").status.success());
    let wrapped = run();
    std::fs::remove_dir_all(&dir).unwrap();
    let mut rust = checked.chars().zip(wrapped.chars());
    let named: Vec<Vec<(String, u128)>> = inputs.iter().map(Input::named).collect();
    let named: Vec<Vec<(&str, u128)>> =
        named.iter().map(|i| i.iter().map(|(n, v)| (&n[..], *v)).collect()).collect();
    let named: Vec<&[(&str, u128)]> = named.iter().map(Vec::as_slice).collect();
    let (mut wrong, mut both, mut lost) = (Vec::new(), 0, Vec::new());
    let (mut answers, mut unclear) = (0, 0);
    for (i, text) in clauses.iter().enumerate() {
        let theirs: Vec<(char, char)> = match keep.contains(&i) {
            true => rust.by_ref().take(inputs.len()).collect(),
            false => Vec::new(),
        };
        match read(text, &named) {
            Ok(_) if theirs.is_empty() => {
                wrong.push(format!("rustc rejects `{text}`, which is read"));
            }
            Err(e) if !theirs.is_empty() => lost.push(e),
            Err(_) => {}
            Ok(ours) => {
                both += 1;
                for (k, (ours, theirs)) in ours.iter().zip(&theirs).enumerate() {
                    answers += 1;
                    unclear += usize::from(*ours == Says::TooDeep);
                    let same = match (ours, theirs) {
                        (Says::TooDeep, _) => true,
                        (Says::True, ('t', _)) | (Says::False, ('f', _)) => true,
                        // Rust stops at the first overflow, and a clause whose answer is the
                        // same whatever it would have given has that answer.
                        (Says::True, ('p', 't')) | (Says::False, ('p', 'f')) => true,
                        (Says::Neither | Says::Nothing, ('p', _)) => true,
                        _ => false,
                    };
                    if !same {
                        let at = named[k];
                        wrong.push(format!(
                            "`{text}` is {ours:?} and rustc says {theirs:?} at {at:?}"
                        ));
                        break;
                    }
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{} disagreements:\n{}", wrong.len(), wrong.join("\n"));
    assert!(unclear * 50 < answers, "{unclear} of {answers} answers are not known");
    (both, lost)
}

fn random_clauses(
    wide: bool,
    seed: u64,
    clauses: usize,
    inputs: usize,
) -> (Vec<String>, Vec<Input>) {
    let mut dice = Dice { seed, wide };
    let mut clauses: Vec<String> = (0..clauses).map(|_| dice.truth(2)).collect();
    clauses.sort();
    clauses.dedup();
    let inputs = (0..inputs).map(|_| Input::new(&mut dice)).collect();
    (clauses, inputs)
}

#[test]
fn random_clauses_mean_what_rustc_says() {
    let (clauses, inputs) = random_clauses(false, 2026, 1500, 24);
    let (both, lost) = compare_with_rustc("numbers", &clauses, &inputs);
    // Refusing everything would pass too.
    assert!(both > 500, "only {both} of {} clauses were compared", clauses.len());
    assert!(lost.len() * 20 < both, "{} lost:\n{}", lost.len(), lost.join("\n"));
}

/// The same with `if`, `match`, methods, closures and quantifiers.
#[test]
fn random_clauses_about_more_than_numbers_mean_what_rustc_says() {
    let run = |seed: u64| {
        let (clauses, inputs) = random_clauses(true, seed, 350, 6);
        let (both, lost) = compare_with_rustc(&format!("wide-{seed}"), &clauses, &inputs);
        assert!(both > 100, "only {both} of {} clauses were compared", clauses.len());
        assert!(lost.len() * 10 < both, "{} lost:\n{}", lost.len(), lost.join("\n"));
    };
    std::thread::scope(|s| (1..=3).for_each(|seed| drop(s.spawn(move || run(seed)))));
}
