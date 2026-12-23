//! What a clause means, and which clauses are refused.
//!
//! The rules are Rust's, so rustc is the oracle: [`random_clauses_mean_what_rustc_says`]
//! asks it about expressions nobody chose. The tables name the cases by hand, and cover
//! what a contract adds to Rust.

use super::{Clause, Need, Scope, Truth};
use crate::mir::exec::{Layouts, Memory, Symbols};
use crate::mir::parse::Ty;
use crate::mir::spec::Specs;
use crate::smt;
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
        let (consts, unclear) = (BTreeMap::new(), BTreeMap::new());
        let mem = Memory::default();
        let scope = Scope {
            cx: &cx,
            names: &names,
            unclear: &unclear,
            consts: &consts,
            now: &mem,
            entry: Some((&names, &mem)),
            ret: ret.as_ref(),
        };
        let clause = Clause::read(text)?;
        let (truth, needs) = scope.truth(&clause.expr).map_err(|e| clause.blame(e))?;
        Ok(f(truth, needs, &cx))
    })
}

/// Read a clause once, and ask it about inputs. An input is given by the names a witness
/// would use (`x`, `s.len()`, `a[1]`, and an enum's own name for its variant), and is
/// zero where it is not given.
fn read(text: &str, inputs: &[&[(&str, u64)]]) -> Result<Vec<Says>, String> {
    meaning(text, |truth, needs, cx| {
        let labels: BTreeMap<u32, String> = cx.names().into_iter().collect();
        let ask = |input: &&[(&str, u64)]| {
            let env = |i: u32| {
                let label = labels.get(&i)?;
                Some(input.iter().find(|(n, _)| n == label).map_or(0, |(_, v)| *v))
            };
            let holds = |p| smt::evaluate_pred(p, env);
            let Some(owed) = needs.iter().map(|n| holds(n.cond)).collect::<Option<Vec<_>>>() else {
                return Says::TooDeep;
            };
            match (holds(truth.yes), holds(truth.no)) {
                _ if owed.contains(&false) => Says::Nothing,
                (Some(true), Some(false)) => Says::True,
                (Some(false), Some(true)) => Says::False,
                (Some(false), Some(false)) => Says::Neither,
                (Some(true), Some(true)) => panic!("`{text}` is both true and false"),
                _ => Says::TooDeep,
            }
        };
        inputs.iter().map(ask).collect()
    })
}

/// Clauses that are true of every input that gives them a meaning.
fn always(clauses: &[&str]) {
    for text in clauses {
        let verdict = meaning(text, |truth, needs, cx| {
            let given = needs.iter().map(|n| n.cond).chain(cx.take_facts());
            smt::prove_implies(given.fold(smt::truth(true), smt::and), truth.yes)
        });
        assert_eq!(verdict, Ok(smt::Verdict::Valid), "`{text}`");
    }
}

fn says(text: &str, input: &[(&str, u64)]) -> Says {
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
    ]);
    refused(&[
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
        // Wider than the engine, however small the value.
        "0u128 == 0u128",
        "x as u128 == 0",
        "1i128 == 1",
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
    ]);
    refused(&[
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
    let ints = ["x", "y", "w", "v", "u", "n"];
    for a in ints {
        for b in ints.iter().filter(|b| **b != a) {
            for op in ["==", "!=", "<", "<=", ">", ">="] {
                refused(&[&format!("{a} {op} {b}")]);
            }
            for op in ["+", "-", "*", "/", "%", "&", "|", "^"] {
                refused(&[&format!("({a} {op} {b}) == 0")]);
            }
            // A shift's amount has a type of its own.
            refused(&[&format!("({a} << {b}) == 0")]);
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
        "(x >> z) == 0",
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
fn arithmetic_on_inputs_wraps() {
    let top = &[("x", 255), ("z", 1), ("y", 0x80)];
    for text in [
        "x + z == 0",
        "x.wrapping_add(z) == 0",
        "z - x == 2",
        "x * x == 1",
        "y - 1 == 127",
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
    refused(&["a[4] == 0", "a[x] == 0", "a[-1] == 0"]);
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
        "o.unwrap() == 0",
        "s == s",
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
struct Dice(u64);

impl Dice {
    fn roll(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 33) % n as u64) as usize
    }

    fn pick<'t>(&mut self, of: &[&'t str]) -> &'t str {
        of[self.roll(of.len())]
    }

    /// An expression that is most often of the wanted type.
    fn int(&mut self, want: &str, depth: usize) -> String {
        const INTS: [&str; 5] = ["u8", "i8", "u16", "i16", "u32"];
        let ty = if self.roll(25) == 0 { self.pick(&INTS) } else { want };
        if depth == 0 || self.roll(5) == 0 {
            let name = match ty {
                "u8" => self.pick(&["x", "z", "t.0", "a[1]"]),
                "i8" => "y",
                "u16" => "w",
                "i16" => "v",
                _ => "u",
            };
            return match self.roll(8) {
                0..=3 => name.into(),
                4 => format!("{ty}::{}", self.pick(&["MIN", "MAX"])),
                5 => format!("{}{ty}", self.pick(&["0", "1", "5", "100", "128", "200"])),
                _ => self
                    .pick(&[
                        "0", "1", "2", "3", "7", "8", "63", "100", "127", "128", "200", "255",
                        "300",
                    ])
                    .into(),
            };
        }
        let a = self.int(ty, depth - 1);
        match self.roll(14) {
            0 => format!("(-{a})"),
            1 | 2 => format!("(!{a})"),
            3 | 4 => {
                let from = self.pick(&INTS);
                format!("({} as {ty})", self.int(from, depth - 1))
            }
            5 | 6 => {
                let n = if self.roll(4) == 0 { "8" } else { self.pick(&["0", "1", "3", "7"]) };
                format!("({a} {} {n})", self.pick(&["<<", ">>"]))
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

    fn truth(&mut self, depth: usize) -> String {
        match self.roll(if depth == 0 { 6 } else { 10 }) {
            0 => self.pick(&["p", "t.1", "true", "x == 3", "c == 'a'"]).into(),
            6 => format!("!({})", self.truth(depth - 1)),
            7 | 8 => {
                let op = self.pick(&["&&", "||"]);
                format!("({} {op} {})", self.truth(depth - 1), self.truth(depth - 1))
            }
            9 => format!("p == ({})", self.truth(depth - 1)),
            _ => {
                let ty = self.pick(&["u8", "i8", "u16", "i16", "u32"]);
                let op = self.pick(&["==", "!=", "<", "<=", ">", ">="]);
                format!("{} {op} {}", self.int(ty, depth.min(2)), self.int(ty, depth.min(2)))
            }
        }
    }
}

/// Clauses nobody chose, against the compiler: what it rejects is refused here, and what
/// both accept has one value on every input tried. Where Rust would panic, the clause owes
/// something the input does not meet.
#[test]
fn random_clauses_mean_what_rustc_says() {
    let rustc = std::env::var("VERIF_RUSTC").unwrap_or_else(|_| "rustc".into());
    if Command::new(&rustc).arg("-V").output().is_err() {
        eprintln!("skipped: no `{rustc}` to compare with");
        return;
    }
    let mut dice = Dice(2026);
    let mut clauses: Vec<String> = (0..1500).map(|_| dice.truth(2)).collect();
    clauses.sort();
    clauses.dedup();
    const EDGES: [u64; 9] = [0, 1, 2, 3, 7, 0x7f, 0x80, 0xff, 0x8000];
    let samples: Vec<Vec<u64>> =
        (0..24).map(|_| (0..12).map(|_| EDGES[dice.roll(9)]).collect()).collect();

    const CLAUSE: &str = "fn(u8, u8, i8, u16, i16, u32, char, bool, [u8; 4], (u8, bool)) -> bool";
    // One function per line, so an error's line names its clause.
    let program = |keep: &BTreeSet<usize>| {
        let mut src = String::new();
        for (i, text) in clauses.iter().enumerate() {
            if keep.contains(&i) {
                write!(
                    src,
                    "fn f{i}(x: u8, z: u8, y: i8, w: u16, v: i16, u: u32, c: char, p: bool, \
                     a: [u8; 4], t: (u8, bool)) -> bool {{ {text} }}"
                )
                .unwrap();
            }
            src.push('\n');
        }
        let table = |name: &str, ty: &str, rows: Vec<String>| {
            format!("static {name}: [{ty}; {}] = [{}];\n", rows.len(), rows.join(", "))
        };
        let input = |s: &Vec<u64>| {
            format!(
                "({}, {}, {}u8 as i8, {}, {}u16 as i16, {}, {}u8 as char, {}, [{}, {}, 0, 0], ({}, {}))",
                s[0] as u8,
                s[1] as u8,
                s[2] as u8,
                s[3],
                s[4],
                s[5],
                s[6] as u8,
                s[7] % 2 == 1,
                s[8] as u8,
                s[9] as u8,
                s[10] as u8,
                s[11] % 2 == 1,
            )
        };
        src += "type In = (u8, u8, i8, u16, i16, u32, char, bool, [u8; 4], (u8, bool));\n";
        src += &table("CLAUSES", CLAUSE, keep.iter().map(|i| format!("f{i}")).collect());
        src += &table("INPUTS", "In", samples.iter().map(input).collect());
        src += "fn main() {
            std::panic::set_hook(Box::new(|_| ()));
            for f in CLAUSES {
                for (x, z, y, w, v, u, c, p, a, t) in INPUTS {
                    let r = std::panic::catch_unwind(|| f(x, z, y, w, v, u, c, p, a, t));
                    print!(\"{}\", match r { Ok(true) => 't', Ok(false) => 'f', Err(_) => 'p' });
                }
            }
        }";
        src
    };
    let dir = std::env::temp_dir().join(format!("verif-clauses-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (src, exe) = (dir.join("c.rs"), dir.join("c"));
    let mut keep: BTreeSet<usize> = (0..clauses.len()).collect();
    // Type errors stop rustc before it looks for overflowing constants, so a second round
    // finds those.
    let run = loop {
        std::fs::write(&src, program(&keep)).unwrap();
        let out = Command::new(&rustc)
            .args(["--edition", "2021", "-Awarnings", "-Coverflow-checks=off", "-Cdebuginfo=0"])
            .args(["--error-format=short", "-o"])
            .args([&exe, &src])
            .output()
            .unwrap();
        if out.status.success() {
            break Command::new(&exe).output().unwrap();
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
    std::fs::remove_dir_all(&dir).unwrap();
    let stdout = String::from_utf8(run.stdout).unwrap();
    let mut rust = stdout.chars();
    let inputs: Vec<Vec<(&str, u64)>> = samples
        .iter()
        .map(|s| {
            let labels = ["x", "z", "y", "w", "v", "u", "c", "p", "a[0]", "a[1]", "t.0", "t.1"];
            let mask = |l: &str, v: u64| match l {
                "w" | "v" | "u" => v,
                "p" | "t.1" => v % 2,
                _ => v & 0xff,
            };
            labels.iter().zip(s).map(|(l, v)| (*l, mask(l, *v))).collect()
        })
        .collect();
    let inputs: Vec<&[(&str, u64)]> = inputs.iter().map(Vec::as_slice).collect();
    let (mut wrong, mut both, mut lost) = (Vec::new(), 0, Vec::new());
    for (i, text) in clauses.iter().enumerate() {
        match (read(text, &inputs), keep.contains(&i)) {
            (Ok(_), false) => wrong.push(format!("rustc rejects `{text}`, which is read")),
            (Err(_), false) => {}
            (Err(e), true) => {
                rust.by_ref().take(inputs.len()).for_each(drop);
                lost.push(e);
            }
            (Ok(ours), true) => {
                both += 1;
                for (k, ours) in ours.iter().enumerate() {
                    let theirs = match rust.next().unwrap() {
                        't' => Says::True,
                        'f' => Says::False,
                        _ => Says::Nothing,
                    };
                    if *ours != theirs && *ours != Says::TooDeep {
                        wrong.push(format!(
                            "`{text}` is {ours:?} and rustc says {theirs:?} at {:?}",
                            inputs[k]
                        ));
                        rust.by_ref().take(inputs.len() - k - 1).for_each(drop);
                        break;
                    }
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{} disagreements:\n{}", wrong.len(), wrong.join("\n"));
    // Refusing everything would pass too.
    assert!(both > 500, "only {both} of {} clauses were compared", clauses.len());
    assert!(lost.len() * 20 < both, "{} lost:\n{}", lost.len(), lost.join("\n"));
}
