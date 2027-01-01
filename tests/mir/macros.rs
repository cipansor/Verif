//! What the crate's own macros make: their functions have contracts, bodies and types like
//! any other, and which body is whose has to be right.
//!
//! The expander is compared with the compiler's on macros that nobody chose. Each has rules
//! made at random, and is called with tokens that one of them takes. What it says in a contract
//! has to be, token for token, what `rustc` expands the same rule to.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{
    Dice, Files, SPEC, none_is_proved, pick, probe_opts, rustc, sweep, told_apart, verdict,
    verify_all_src, verify_src,
};
use std::fmt::Write;
use std::process::Command;
use verif::mir::spec;
use verif::mir::verify::FnOutcome;

#[test]
fn a_contract_in_a_macro_is_one_for_every_function_it_makes() {
    told_apart(
        "pub trait Tr { const K: usize; fn one() -> Self; fn id(self) -> Self;
             fn k(self) -> usize where Self: Sized { Self::K } }
         macro_rules! implement {
             ($($(#[$doc:meta])* $t:ident),* $(,)?) => { $(
                 impl Tr for $t {
                     const K: usize = <$t>::MAX as usize;
                     /// ensures: ret == 1
                     fn one() -> Self { 1 }
                     /// ensures: ret == self
                     fn id(self) -> $t { self }
                 }
             )* };
         }
         implement!(u8, #[doc = \"x\"] u16, /** y */ u64,);
         mod inner { use super::Tr; implement!(u32); pub mod deep { use super::Tr; implement!(i8); } }
         spec! { ensures: ret == 255 } pub fn of_u8() -> usize { <u8 as Tr>::K }
         spec! { ensures: ret == 65535 } pub fn of_u16() -> usize { 7u16.k() }
         spec! { ensures: ret == 4294967295 } pub fn of_u32() -> usize { u32::k(7) }
         spec! { ensures: ret == 127 } pub fn of_i8() -> usize { <i8 as Tr>::k(7) }
         spec! { ensures: ret == 127 } pub fn of_u8_cannot_prove_this() -> usize { 7u8.k() }
         spec! { ensures: ret == 255 } pub fn of_i8_cannot_prove_this() -> usize { 7i8.k() }",
    );
}

#[test]
fn what_a_macro_is_given_is_in_the_contract_too() {
    told_apart(
        "macro_rules! capped {
             ($n:ident, $t:ty, $max:expr) => {
                 #[derive(Clone, Copy, PartialEq)]
                 pub struct $n { a: $t }
                 impl $n {
                     spec! { requires: a <= $max, ensures: ret.a == a }
                     pub fn new(a: $t) -> Self { assert!(a <= $max); $n { a } }
                     spec! { ensures: ret == $max * 2 }
                     pub fn twice() -> $t { $max * 2 }
                     spec! { ensures: ret == $max * 2 + 1 }
                     pub fn twice_cannot_prove_this() -> $t { $max * 2 }
                     spec! { requires: i < 3, ensures: ret == $max + i as $t }
                     pub const fn at(i: usize) -> $t { let t = &[$max, $max + 1, $max + 2]; t[i] }
                 }
             };
         }
         capped!(A, u8, 100);
         capped!(B, u16, 1000 + 1);
         spec! { ensures: ret == 7 }
         fn both() -> u16 { let (a, b) = (A::new(3), B::new(4)); a.a as u16 + b.clone().a }
         spec! { ensures: ret == 8 }
         fn both_cannot_prove_this() -> u16 { let (a, b) = (A::new(3), B::new(4)); a.a as u16 + b.a }",
    );
}

#[test]
fn a_loop_in_a_macro_has_its_invariant_each_time() {
    told_apart(
        "macro_rules! up {
             ($($name:ident $t:ty, $by:literal;)*) => { $(
                 /// ensures: ret == n
                 pub fn $name(n: $t) -> $t {
                     let mut i: $t = 0;
                     /// invariant: i <= n
                     /// variant: n - i
                     while i < n { i += $by; }
                     i
                 }
             )* };
         }
         up! { up8 u8, 1; up64 u64, 1; up8_cannot_prove_this u8, 2; up64_cannot_prove_this u64, 2; }",
    );
}

/// `1 2 3` are three expressions, since no expression goes on with a number.
/// One in a body is where the macro is, and there again for each call. A variable that the macro
/// is given can have the name of one of its own, and then the contract does not say which.
#[test]
fn a_loop_that_a_macro_makes_in_a_body_has_its_invariant() {
    let up = r#"
macro_rules! up { ($i:ident, $n:expr) => { {
    spec! { invariant: $i <= $n }
    while $i < $n { $i += 1; }
} } }
"#;
    told_apart(&format!(
        "{up}{}",
        r#"
/// ensures: ret == 200
pub fn twice() -> u8 { let mut i = 0; up!(i, 100); up!(i, 200); i }
/// ensures: ret == 100
pub fn twice_cannot_prove_this() -> u8 { let mut i = 0; up!(i, 100); up!(i, 200); i }
pub struct S;
impl S {
    /// ensures: ret == n
    pub fn of(&self, n: u8) -> u8 {
        let mut k = 0;
        spec! { invariant: k <= n }
        while k < n { up!(k, n); }
        k
    }
}
"#
    ));
    none_is_proved(&format!(
        "{up}{}",
        r#"
macro_rules! own { ($i:ident) => { {
    let mut i = 0u8;
    spec! { invariant: $i <= 5 }
    while $i < 5 { $i += 1; i += 2; }
    i
} } }
/// ensures: ret == 1
pub fn stolen() -> u8 { let mut i = 3; own!(i) + i }
/// ensures: ret == n
pub fn closed(n: u8) -> u8 { let f = |n: u8| { let mut j = 0; up!(j, n); j + 1 }; f(n) }
"#
    ));
}

#[test]
fn numbers_behind_each_other_are_an_expression_each() {
    told_apart(
        "pub trait Made: Sized { fn made<T: AsRef<[u8]>>(t: T) -> Self; }
         macro_rules! made { ($($n:expr)+) => { $( impl Made for [u8; $n] {
             spec! { ensures: ret[0] == $n }
             fn made<T: AsRef<[u8]>>(t: T) -> Self { let _ = t.as_ref().len(); [$n; $n] }
         } )+ } }
         made! { 1 2 3 }
         macro_rules! each { ($($e:expr)+ ; $n:ident) => { /// ensures: ret == 2
             fn $n() -> usize { [$($e),+].len() } } }
         each!(-1 2; two); each!(1 -2; one_cannot_prove_this);
         macro_rules! wrong { ($($n:expr)+) => { $( mod m { /// ensures: ret == 1
             pub fn f_cannot_prove_this() -> u8 { $n } } )+ } }
         wrong! { 2 }",
    );
}

/// Which macro a name is depends on where it is said.
/// `rustc` takes the tokens up to where an expression ends, and then the next rule if this one goes
/// on with something else.
#[test]
fn an_expression_ends_where_it_does_for_the_compiler() {
    told_apart(
        r#"macro_rules! pick {
             ($e:expr => $f:ident) => { /// ensures: ret == 1 || ret == 3
                 pub fn $f() -> u8 { 1 } };
             ($($t:tt)*) => { last! { $($t)* } };
         }
         macro_rules! last {
             ($a:tt => $f:ident) => { /// ensures: ret == 2
                 pub fn $f() -> u8 { 3 } };
             ($a:tt $($b:tt)*) => { last! { $($b)* } };
         }
         pick! { 1 + 2 * 3 => a }
         pick! { [1, 2][0] => b }
         pick! { S { x: 1 }.x => c }
         pick! { f(1)? + g::<u8>(2) => d }
         pick! { x as u8 + 1 => e }
         pick! { &raw const x => f }
         pick! { S::<u8> { x: 1 } => g }
         pick! { a.b.c[1..2] => h }
         pick! { [a] { 3 } => block_cannot_prove_this }
         pick! { a b => names_cannot_prove_this }
         pick! { a : b => colon_cannot_prove_this }
         pick! { S { x: 1 } 2 => literal_cannot_prove_this }
         pick! { a.b { } => field_cannot_prove_this }
         pick! { f(1) g => call_cannot_prove_this }
         pick! { f(1)? { } => question_cannot_prove_this }
         pick! { x as u8 { } => cast_cannot_prove_this }
         pick! { f::<u8> g => arguments_cannot_prove_this }
         pick! { raw x => raw_cannot_prove_this }
         pick! { a # b => sign_cannot_prove_this }"#,
    );
}

/// A body has the items too that a macro makes among its statements, or as its value.
#[test]
fn a_macro_makes_items_in_a_body() {
    told_apart(
        r#"
macro_rules! with { ($name:ident, $fnty:ty, $x:expr) => {{
    /// ensures: ret == n / 2
    fn $name(n: u8) -> u8 { n / 2 }
    struct Own(u8);
    impl Own { fn get(&self) -> u8 { self.0 } }
    impl From<u8> for Own { fn from(n: u8) -> Own { Own(n | 1) } }
    let f: $fnty = $name;
    Own::from(f($x)).get()
}} }
macro_rules! says { ($($t:tt)*) => { $($t)* } }
mod own { #[derive(Clone, Copy)] pub struct Own(pub u8); }
/// ensures: ret == x / 2 | 1
pub fn last(x: u8) -> u8 { with!(half, fn(u8) -> u8, x) }
/// ensures: ret == x / 2
pub fn last_cannot_prove_this(x: u8) -> u8 { with!(half, for<'a> fn(u8) -> u8, x) }
/// ensures: ret == (x / 2 | 1)
pub fn inside(x: u8) -> u8 {
    let y = with!(half, fn(u8) -> u8, x);
    y
}
/// ensures: ret == x as u16 + 1
pub fn within(x: u8) -> u16 {
    says! { fn more(x: u8) -> u16 { x as u16 + 1 } }
    more(x)
}
/// ensures: ret == x as u16
pub fn within_cannot_prove_this(x: u8) -> u16 {
    says! { fn more(x: u8) -> u16 { x as u16 + 1 } }
    more(x)
}
"#,
    );
    // A contract that a macro has for a function in a body is checked with it.
    let src = &format!(
        "{SPEC}{}",
        r#"
macro_rules! with { ($by:literal) => { spec! { ensures: ret == n / $by } fn part(n: u8) -> u8 { n / 2 } } }
pub fn right(x: u8) -> u8 { with! { 2 } part(x) }
pub fn wrong_cannot_prove_this(x: u8) -> u8 { with! { 3 } part(x) }
"#
    );
    let Some(outcomes) = verify_all_src(src) else { return };
    assert!(pick(&outcomes, "right::part").is_verified(), "{outcomes:?}");
    let wrong = pick(&outcomes, "wrong_cannot_prove_this::part");
    assert!(matches!(wrong, FnOutcome::Failed { .. }), "{wrong}");
}

/// The type of a function ends where it does for the compiler.
#[test]
fn a_macro_can_be_given_the_type_of_a_function() {
    told_apart(
        r#"
macro_rules! of { ($name:ident $t:ty, $r:expr) => {
    spec! { ensures: ret == $r } pub fn $name(f: $t, x: u8) -> u8 { let _ = f; x } }; }
of! { a fn(u8), x }
of! { a_cannot_prove_this fn(u8), x ^ 1 }
of! { b fn(u8) -> u8, x }
of! { c unsafe extern "C" fn(u8) -> *const u8, x }
of! { d for<'a> fn(&'a u8, n: u8) -> Option<&'a u8>, x }
of! { d_cannot_prove_this for<'a> fn(&'a u8, n: u8) -> Option<&'a u8>, x ^ 1 }
of! { e unsafe fn() -> fn(u8) -> (u8, u8), x }
of! { f extern fn(), x }
"#,
    );
}

#[test]
fn a_macro_is_the_last_of_its_name_in_scope() {
    told_apart(
        "macro_rules! f { ($n:ident) => { /// ensures: ret == 1
             pub fn $n() -> u8 { 1 } } }
         f!(a);
         mod m { f!(b); macro_rules! f { ($n:ident) => { /// ensures: ret == 2
             pub fn $n() -> u8 { 1 } } } f!(c_cannot_prove_this); }
         f!(d);
         #[macro_use] mod n { macro_rules! f { ($n:ident) => { /// ensures: ret == 3
             pub fn $n() -> u8 { 3 } } } }
         f!(e);
         macro_rules! outer { ($d:tt $name:ident $v:literal) => { macro_rules! $name {
             ($d($d f:ident)*) => { $d( spec! { ensures: ret == $v } fn $d f() -> u8 { $v } )* } } } }
         outer!($ nine 9);
         nine!(g h);
         macro_rules! add {
             (@ $n:ident; $($all:tt)*) => { /// ensures: ret == 10
                 fn $n() -> u8 { $($all)* } };
             ($n:ident; $($all:tt)*, $x:literal $($rest:tt)*) => { compile_error!(\"\"); };
             ($n:ident $x:literal $(, $rest:literal)*) => { add!(@ $n; $x $(+ $rest)*); };
         }
         add!(ten 1, 2, 3, 4);
         add!(eleven_cannot_prove_this 1, 2, 3, 5);",
    );
}

/// What was matched as a type is no longer its tokens, and a name still is.
#[test]
fn a_macro_that_is_handed_on_what_another_matched_takes_the_right_rule() {
    told_apart(
        "macro_rules! which {
             ($n:ident u8) => { /// ensures: ret == 1
                 fn $n() -> u8 { 1 } };
             ($n:ident 7) => { /// ensures: ret == 2
                 fn $n() -> u8 { 2 } };
             ($n:ident $t:ty) => { /// ensures: ret == 3
                 fn $n() -> u8 { 3 } };
             ($n:ident $e:expr) => { /// ensures: ret == 4
                 fn $n() -> u8 { 4 } };
         }
         macro_rules! by_type { ($n:ident $t:ty) => { which!($n $t); } }
         macro_rules! by_name { ($n:ident $t:ident) => { which!($n $t); } }
         macro_rules! by_token { ($n:ident $t:tt) => { which!($n $t); } }
         by_type!(a u8); by_name!(b u8); by_token!(c u8); by_token!(d 7);
         spec! { ensures: ret == 3 } fn of_a() -> u8 { a() }
         spec! { ensures: ret == 1 } fn of_b() -> u8 { b() }
         spec! { ensures: ret == 1 } fn of_c() -> u8 { c() }
         spec! { ensures: ret == 2 } fn of_d() -> u8 { d() }
         spec! { ensures: ret == 1 } fn of_a_cannot_prove_this() -> u8 { a() }",
    );
}

/// The items that a macro is handed are where they were written.
#[test]
fn an_item_that_goes_through_a_macro_is_itself() {
    told_apart(
        "macro_rules! items { ($($i:item)*) => { $( #[allow(unused)] $i )* } }
         items! {
             /// ensures: ret == a
             pub fn same(a: u8) -> u8 { a }
             pub struct P(u8);
             impl P {
                 /// ensures: ret == self.0
                 pub fn get(&self) -> u8 { self.0 }
                 /// ensures: ret == self.0 && ret == 1
                 pub fn get_cannot_prove_this(&self) -> u8 { self.0 }
             }
             const C: u8 = 3;
             /// ensures: ret == 3
             fn c() -> u8 { C }
         }",
    );
}

/// The items that the crate `cfg-if` has for this build are the crate's like any other, and those
/// of a macro of the same name that does something else are not known.
#[test]
fn the_items_of_cfg_if_are_those_of_the_build() {
    if rustc().is_none() {
        return;
    }
    // The second has the items of the arms that do not hold.
    let of = |yes: &str, no: &str| {
        format!(
            "#[macro_export] macro_rules! cfg_if {{
                 (@all $($t:tt)*) => {{ $($t)* }};
                 (if #[cfg($c:meta)] {{ $($y:tt)* }} else if $($more:tt)*) => {{
                     #[cfg({yes})] $crate::cfg_if! {{ @all $($y)* }}
                     #[cfg({no})] $crate::cfg_if! {{ if $($more)* }}
                 }};
                 (if #[cfg($c:meta)] {{ $($y:tt)* }} else {{ $($n:tt)* }}) => {{
                     #[cfg({yes})] $crate::cfg_if! {{ @all $($y)* }}
                     #[cfg({no})] $crate::cfg_if! {{ @all $($n)* }}
                 }};
             }}"
        )
    };
    let same = format!(
        "{SPEC} use cfg_if::cfg_if;
         trait Tr {{ fn n(&self) -> u8; }}
         cfg_if! {{
             if #[cfg(target_pointer_width = \"16\")] {{
                 impl Tr for u8 {{ fn n(&self) -> u8 {{ 16 }} }}
                 spec! {{ ensures: ret == 16 }} pub fn width() -> u8 {{ 16 }}
             }} else if #[cfg(not(target_pointer_width = \"16\"))] {{
                 mod wide {{
                     #[derive(Clone, Copy)] pub enum Of {{ One = 1, Two = 2 }}
                     impl crate::Tr for Of {{ fn n(&self) -> u8 {{ *self as u8 }} }}
                     spec! {{ ensures: ret <= 2 }}
                     pub fn number(o: Of) -> u8 {{ o as u8 }}
                     spec! {{ ensures: ret == 1 }}
                     pub fn number_cannot_prove_this(o: Of) -> u8 {{ o as u8 }}
                 }}
                 pub use wide::Of;
             }} else {{
                 impl Tr for u8 {{ fn n(&self) -> u8 {{ 3 }} }}
             }}
         }}
         spec! {{ ensures: ret <= 2 }}
         fn all<T: Tr>(t: &T) -> u8 {{ t.n() }}
         spec! {{ ensures: ret == 2 }}
         fn all_cannot_prove_this<T: Tr>(t: &T) -> u8 {{ t.n() }}
         pub fn used() -> u8 {{ all(&Of::One) + all_cannot_prove_this(&Of::One) }}"
    );
    let other = format!(
        "{SPEC} use turned::cfg_if;
         trait Tr {{ fn n(&self) -> u8; }}
         impl Tr for u8 {{ fn n(&self) -> u8 {{ 1 }} }}
         cfg_if! {{
             if #[cfg(target_pointer_width = \"16\")] {{
                 impl Tr for u16 {{ fn n(&self) -> u8 {{ 2 }} }}
             }} else {{}}
         }}
         spec! {{ ensures: ret == 1 }}
         fn all<T: Tr>(t: &T) -> u8 {{ t.n() }}
         pub fn used() -> u8 {{ all(&7u8) }}"
    );
    let files = Files::new(&[
        ("cfg_if.rs", &of("$c", "not($c)")),
        ("turned.rs", &of("not($c)", "$c")),
        ("same.rs", &same),
        ("other.rs", &other),
        ("known.rs", &other.replace("turned::", "cfg_if::")),
    ]);
    let known = files.with_library("cfg_if", "rlib");
    let report = files.verify("same.rs", &known);
    assert_eq!(report.outcomes.len(), 4, "{report}");
    assert!(report.missing.is_empty() && report.left_out.len() == 1, "{report}");
    for (name, o) in &report.outcomes {
        let want = if name.ends_with("_cannot_prove_this") { "failed" } else { "verified" };
        assert_eq!(verdict(o), want, "{name}: {o}");
    }
    let turned = files.with_library("turned", "rlib");
    for (file, opts, want) in
        [("known.rs", &known, "verified"), ("other.rs", &turned, "incomplete")]
    {
        let report = files.verify(file, opts);
        assert_eq!(report.outcomes.len(), 1, "{report}");
        assert_eq!(verdict(&report.outcomes[0].1), want, "{file}: {report}");
    }
}

/// A contract that no function is found for is said to be unchecked.
#[test]
fn what_is_not_expanded_is_reported() {
    if rustc().is_none() {
        return;
    }
    let source = "macro_rules! f { ($p:pat => $n:ident) => { /// ensures: ret == 1
             fn $n() -> u8 { 2 } } }
         pub fn outer() -> u8 { f!(_ => inner); inner() }";
    let files = Files::new(&[("f.rs", &format!("{SPEC}{source}"))]);
    let report = files.verify("f.rs", &probe_opts());
    assert!(!report.is_clean(), "{report}");
    assert!(report.to_string().contains("a contract inside the macro `f!`"), "{report}");
}

/// Tokens of a rule that stand for themselves. A `:` would be a clause's.
const PLAIN: [&str; 14] =
    ["a", "b", "+", "=>", "==", ";", ",", "..", "|", "<", "&&", "=", "7", "'a"];

/// Each kind of fragment, and what can be given for one.
const KINDS: [(&str, &[&str]); 9] = [
    ("ident", &["x", "yy", "self", "r#in"]),
    ("tt", &["x", "(p q)", "[1, 2]", "+", "<<=", "{ }", "=>", "'b", "..="]),
    ("literal", &["1", "-2", "'c'", "0x1f", "true"]),
    ("lifetime", &["'a", "'long"]),
    (
        "ty",
        &["u8", "&'a [u8; 4]", "Vec<Option<u8>>", "(u8, u16)", "<T as Tr<u8, u8>>::Out", "a::B"],
    ),
    (
        "expr",
        &[
            "1",
            "x + 1",
            "f::<A, B>(1, 2)",
            "(1, 2)",
            "a.b(c)[d] < 3",
            "x as u8 + 1",
            "-y",
            "[1; 2]",
        ],
    ),
    ("path", &["a::b", "Vec::<u8>", "x"]),
    ("vis", &["", "pub", "pub(crate)", "pub(in a::b)"]),
    ("block", &["{ x; y }", "{}"]),
];

enum Part {
    Plain(&'static str),
    Var(usize, usize),
    Group(&'static str, Vec<Part>),
    Repeat(Vec<Part>, &'static str, &'static str),
}

struct Maker {
    dice: Dice,
    vars: usize,
    /// Nothing but these, in groups and repetitions. With two words there are many ways to match
    /// a rule, and mostly one of them takes everything.
    words: Option<&'static [&'static str]>,
}

impl Maker {
    /// The left side of a rule.
    fn parts(&mut self, depth: usize) -> Vec<Part> {
        let mut out = Vec::new();
        for _ in 0..1 + self.dice.roll(3) {
            let what = match self.words {
                Some(_) if depth < 2 => [0, 0, 0, 5, 6, 6][self.dice.roll(6)],
                Some(_) => 0,
                None => self.dice.roll(if depth < 2 { 8 } else { 5 }),
            };
            match what {
                0 | 1 => out.push(Part::Plain(self.dice.pick(self.words.unwrap_or(&PLAIN)))),
                2..=4 => {
                    let kind = self.dice.roll(KINDS.len());
                    self.vars += 1;
                    out.push(Part::Var(self.vars, kind));
                    if matches!(KINDS[kind].0, "ty" | "expr" | "path" | "vis") {
                        out.push(Part::Plain(self.dice.pick(&[",", ",", "=>"])));
                    }
                }
                5 => {
                    let open = self.dice.pick(&["(", "[", "{"]);
                    out.push(Part::Group(open, self.parts(depth + 1)));
                }
                _ => {
                    let inner = self.parts(depth + 1);
                    let separator = self.dice.pick(&["", "", ",", ";", "=>", "&&", "|"]);
                    let op = self.dice.pick(&["*", "*", "+", "?"]);
                    out.push(Part::Repeat(inner, if op == "?" { "" } else { separator }, op));
                }
            }
        }
        out
    }

    /// Something that the left side of a rule takes.
    fn input(&mut self, of: &[Part]) -> String {
        let mut out = String::new();
        for p in of {
            match p {
                Part::Plain(t) => write!(out, "{t} ").unwrap(),
                Part::Var(_, kind) => write!(out, "{} ", self.dice.pick(KINDS[*kind].1)).unwrap(),
                Part::Group(open, inner) => {
                    write!(out, "{open} {} {} ", self.input(inner), closing(open)).unwrap();
                }
                Part::Repeat(inner, separator, op) => {
                    let n = match *op {
                        "?" => self.dice.roll(2),
                        "+" => 1 + self.dice.roll(3),
                        _ => self.dice.roll(4),
                    };
                    let each: Vec<String> = (0..n).map(|_| self.input(inner)).collect();
                    out += &each.join(&format!("{separator} "));
                }
            }
        }
        out
    }

    /// A right side that uses what the left one binds.
    fn output(&mut self, of: &[Part]) -> String {
        let mut out = String::new();
        for p in of {
            if self.dice.roll(3) == 0 {
                write!(out, "{} ", self.dice.pick(&["a", "+", "1", "..=", "'a", "<", "=", "b"]))
                    .unwrap();
            }
            match p {
                Part::Plain(_) => {}
                Part::Var(n, _) => {
                    let twice = if self.dice.roll(4) == 0 { format!(" $v{n}") } else { "".into() };
                    write!(out, "$v{n}{twice} ").unwrap();
                }
                Part::Group(_, inner) if self.dice.roll(2) == 0 => out += &self.output(inner),
                Part::Group(open, inner) => {
                    write!(out, "{open}{}{}", self.output(inner), closing(open)).unwrap();
                }
                Part::Repeat(inner, ..) if bound(inner) == 0 => {}
                Part::Repeat(inner, _, op) => {
                    let separator =
                        if *op == "?" { "" } else { self.dice.pick(&["", ",", "+", "=="]) };
                    write!(out, "$( {} ){separator}{op} ", self.output(inner)).unwrap();
                }
            }
        }
        out
    }
}

fn bound(of: &[Part]) -> usize {
    let one = |p: &Part| match p {
        Part::Plain(_) => 0,
        Part::Var(..) => 1,
        Part::Group(_, inner) | Part::Repeat(inner, ..) => bound(inner),
    };
    of.iter().map(one).sum()
}

fn closing(open: &str) -> &'static str {
    match open {
        "(" => ")",
        "[" => "]",
        _ => "}",
    }
}

fn left(of: &[Part]) -> String {
    let one = |p: &Part| match p {
        Part::Plain(t) => t.to_string(),
        Part::Var(n, kind) => format!("$v{n}:{}", KINDS[*kind].0),
        Part::Group(open, inner) => format!("{open} {} {}", left(inner), closing(open)),
        Part::Repeat(inner, separator, op) => format!("$( {} ){separator}{op}", left(inner)),
    };
    of.iter().map(one).collect::<Vec<_>>().join(" ")
}

/// A text without its spaces, and without the brackets around the expressions in it: `rustc`
/// has them, and does not print them.
fn bare(text: &str) -> String {
    text.chars().filter(|c| !c.is_whitespace() && !matches!(c, '(' | ')')).collect()
}

#[test]
fn random_macros_expand_to_what_rustc_says() {
    expands_like_rustc(None);
}

/// Where a repetition ends, and what one of its turns takes, can depend on what comes much later.
#[test]
fn random_macros_of_two_words_expand_to_what_rustc_says() {
    expands_like_rustc(Some(&["a", "b"]));
}

fn expands_like_rustc(words: Option<&'static [&'static str]>) {
    let Some(rustc) = rustc() else { return };
    let (seed, cases, dice) = sweep(120);
    let cases = cases as usize;
    let mut make = Maker { dice, vars: 0, words };
    let programs: Vec<String> = (0..cases)
        .map(|_| {
            let mut rules: Vec<Vec<Part>> =
                (0..1 + make.dice.roll(3)).map(|_| make.parts(0)).collect();
            let chosen = make.dice.roll(rules.len());
            if words.is_some() {
                // For what none of the others takes.
                make.vars += 1;
                let all = Part::Var(make.vars, 1);
                rules.push(vec![Part::Repeat(vec![all], "", "*")]);
            }
            let mut text = format!("{SPEC}macro_rules! m {{\n");
            for (n, r) in rules.iter().enumerate() {
                let out = format!("{n} {}", make.output(r));
                writeln!(
                    text,
                    "    ({}) => {{ spec! {{ ensures: [ {out} ] }} fn f() {{}}\n        \
                     const F: &str = stringify!([ {out} ]); }};",
                    left(r)
                )
                .unwrap();
            }
            let input = make.input(&rules[chosen]);
            text = text.replace("($($c:ident : $b:expr),* $(,)?)", "($($t:tt)*)");
            write!(text, "}}\nm! {{ {input} }}\n").unwrap();
            text
        })
        .collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let run = || {
        let (mut compiled, mut read, mut wrong) = (0, 0, Vec::new());
        loop {
            let n = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let Some(text) = programs.get(n) else { return (compiled, read, wrong) };
            let files = Files::new(&[("m.rs", text)]);
            let out = Command::new(&rustc)
                .env("RUSTC_BOOTSTRAP", "1")
                .args(["--edition", "2021", "--crate-type", "lib", "-Zunpretty=expanded"])
                .arg(files.path("m.rs"))
                .output()
                .unwrap();
            // Most that are made up mean two things, which the compiler refuses.
            if !out.status.success() {
                continue;
            }
            let printed = String::from_utf8(out.stdout).unwrap();
            let from = printed.find("const F: &str").expect("it is there");
            let want = printed[from..].split('"').nth(1).expect("it is a string");
            compiled += 1;
            let specs = spec::extract(text);
            let Some((_, c)) = specs.contracts().next() else { continue };
            read += 1;
            let have = c.ensures.first().map_or("", String::as_str);
            if bare(have) != bare(&want.replace("\\n", "").replace('\\', "")) {
                wrong.push(format!("{text}\nrustc: {want}\nhere:  {have}"));
            }
        }
    };
    let all: Vec<_> = std::thread::scope(|s| {
        let threads: Vec<_> = (0..4).map(|_| s.spawn(run)).collect();
        threads.into_iter().map(|t| t.join().unwrap()).collect()
    });
    let compiled: usize = all.iter().map(|a| a.0).sum();
    let read: usize = all.iter().map(|a| a.1).sum();
    let wrong: Vec<String> = all.into_iter().flat_map(|a| a.2).collect();
    assert!(wrong.is_empty(), "seed {seed}: {} of {read}\n{}", wrong.len(), wrong.join("\n\n"));
    eprintln!("seed {seed}: {read} of {compiled} expanded, of {cases} made");
    assert!(compiled * 5 > cases && read * 4 > compiled * 3, "{read} of {compiled} of {cases}");
}

/// rustc names the type of a closure by where it is written, which for those of a macro is one
/// place for all of them. The numbers differ, so to take one for another is to be wrong.
/// The same for a type, for a token, and for a turn of a repetition that takes nothing. What a
/// turn took can be needed behind the repetition, and then the turn took less.
#[test]
fn a_rule_is_taken_when_it_is_for_the_compiler() {
    told_apart(
        r#"macro_rules! ty {
             ($f:ident $t:ty) => { /// ensures: ret == 1 || ret == 3
                 pub fn $f() -> u8 { 1 } };
             ($f:ident $($t:tt)*) => { /// ensures: ret == 2
                 pub fn $f() -> u8 { 3 } };
         }
         macro_rules! turns {
             ($f:ident $($($a:literal)*);*) => { /// ensures: ret == 2
                 pub fn $f() -> u8 { 3 } };
             ($f:ident $($t:tt)*) => { /// ensures: ret == 3
                 pub fn $f() -> u8 { 1 } };
         }
         macro_rules! one {
             ($f:ident $a:tt) => { /// ensures: ret == 2
                 pub fn $f() -> u8 { 3 } };
             ($f:ident $a:tt $b:tt) => { /// ensures: ret == 3
                 pub fn $f() -> u8 { 1 } };
         }
         macro_rules! name {
             ($f:ident $a:ident $($t:tt)*) => { /// ensures: ret == 2
                 pub fn $f() -> u8 { 3 } };
             ($f:ident $($t:tt)*) => { /// ensures: ret == 3
                 pub fn $f() -> u8 { 1 } };
         }
         macro_rules! hand { ($f:ident) => { name! { $f $crate::x } } }
         macro_rules! less {
             ($( a $(b)? )* b c $f:ident) => { /// ensures: ret == 2
                 pub fn $f() -> u8 { 2 } };
             ($( [ $( a $(b)* ),+ ] )+ [ a b b ] $f:ident) => { /// ensures: ret == 4
                 pub fn $f() -> u8 { 3 } };
             ($($t:tt)*) => { last! { $($t)* } };
         }
         macro_rules! last {
             ($f:ident) => { /// ensures: ret == 1 || ret == 2 || ret == 3
                 pub fn $f() -> u8 { 1 } };
             ($a:tt $($b:tt)+) => { last! { $($b)+ } };
         }
         less! { a b c its_own }
         less! { a b a b b c after_two }
         less! { a a c neither }
         less! { [a b, a] [a b b] [a b b] group_cannot_prove_this }
         ty! { a Foo(u8) }
         ty! { b a::b<u8>::C }
         ty! { true_cannot_prove_this true }
         ty! { return_cannot_prove_this return }
         turns! { between_cannot_prove_this ; 1 }
         turns! { two_of_nothing_cannot_prove_this 1 ; ; 2 }
         one! { arrow_cannot_prove_this <- }
         hand! { crate_cannot_prove_this }"#,
    );
}

/// What an operand can be, what can be between two, and what can be behind one.
const OPERANDS: [&str; 45] = [
    "x",
    "x",
    "1",
    "2.0",
    "-1",
    "true",
    "self",
    "a::b",
    "::a::b",
    "(1, 2)",
    "[1]",
    "{ 1 }",
    "f(1)",
    "S { x: 1 }",
    "a::S { }",
    "f::<u8>(1)",
    "<u8>::MAX",
    "m!(1)",
    "m! { }",
    "'a'",
    "\"s\"",
    "&x",
    "&mut x",
    "&&x",
    "*x",
    "!x",
    "&raw const x",
    "raw",
    "r#if",
    "if a { } else { }",
    "if a { }",
    "match x { }",
    "unsafe { 1 }",
    "loop { }",
    "x as u8",
    "x as &'a [u8]",
    "x as Vec<u8>",
    "_",
    "return",
    "Fn(u8) -> u8",
    "Vec<u8>",
    "&'a u8",
    "fn(u8) -> u8",
    "for<'a> unsafe extern \"C\" fn(&'a u8)",
    "for<'a> Tr<'a>",
];
const BETWEEN: [&str; 34] = [
    "+", "+", "-", "*", "/", "&&", "||", "|", "&", "==", "!=", "<", "<=", ">", ">=", "<<", ">>",
    "..", "..", "..=", "=", "+=", "<<=", "<-", "->", "::", ":", "!", ".", "as", "in", "else", "#",
    "@",
];
const BEHIND: [&str; 12] =
    ["?", ".x", ".0", ".f()", ".f::<u8>()", "[0]", "(1)", "{ }", "{ x: 1 }", ".await", "::X", "!"];

/// Rules for one kind of fragment, given tokens that may hold one and something else besides.
#[test]
fn random_fragments_end_where_they_do_for_rustc() {
    let Some(rustc) = rustc() else { return };
    let (seed, cases, mut dice) = sweep(400);
    let kinds = ["expr", "expr", "expr", "ty", "path", "literal", "ident", "tt", "block", "vis"];
    let mut text = format!(
        "{SPEC}macro_rules! hand {{ ($m:ident $n:tt $e:expr) => {{ $m! {{ $n $e }} }}; \
         ($($t:tt)*) => {{ }}; }}\n"
    );
    for k in &kinds[2..] {
        writeln!(text, "macro_rules! of_{k} {{").unwrap();
        for (n, then) in ["", ", $($t:tt)*", "=> $($t:tt)*"].iter().enumerate() {
            if n < 2 || *k != "vis" {
                writeln!(text, "    ($n:tt $x:{k} {then}) => {{ rule! {{ $n {n} }} }};").unwrap();
            }
        }
        text += "    ($n:tt $($t:tt)*) => { rule! { $n 3 } };\n}\n";
    }
    text += "macro_rules! rule { ($n:tt $r:tt) => { spec! { ensures: [ $n, $r ] } fn f() {}
        const F: &str = stringify!($n $r); }; }\n";
    let mut calls: Vec<Option<String>> = (0..cases)
        .map(|n| {
            let mut soup = String::new();
            if dice.roll(12) == 0 {
                soup += dice.pick(&["..", "..=", "-", "#[a]", "pub", "const"]);
            }
            for part in 0..1 + dice.roll(3) {
                if part > 0 && dice.roll(5) > 0 {
                    write!(soup, " {}", dice.pick(&BETWEEN)).unwrap();
                }
                write!(soup, " {}", dice.pick(&OPERANDS)).unwrap();
                while dice.roll(5) == 0 {
                    soup += dice.pick(&BEHIND);
                }
            }
            soup += dice.pick(&["", "", "", ", 1", " => 1", " x", " .."]);
            let of = dice.pick(&kinds);
            Some(match dice.roll(6) {
                // An error in what is handed on is said to be where that is done.
                0 if matches!(of, "expr" | "ty" | "tt" | "ident") => {
                    format!("mod m{n} {{ hand! {{ of_{of} {n} {soup} }} }}")
                }
                _ => format!("mod m{n} {{ of_{of}! {{ {n} {soup} }} }}"),
            })
        })
        .collect();
    let lines = text.lines().count();
    // What does not parse is an error, in which case none of it is printed. Those are left out.
    let (source, printed) = loop {
        let mut source = text.clone();
        for c in &calls {
            writeln!(source, "{}", c.as_deref().unwrap_or("")).unwrap();
        }
        let files = Files::new(&[("m.rs", &source)]);
        let out = Command::new(&rustc)
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["--edition", "2021", "--crate-type", "lib", "-Zunpretty=expanded"])
            .args(["--error-format", "short", "-Zmacro-backtrace"])
            .arg(files.path("m.rs"))
            .output()
            .unwrap();
        if out.status.success() {
            break (source, String::from_utf8(out.stdout).unwrap());
        }
        let said = String::from_utf8_lossy(&out.stderr).into_owned();
        let mut left_out = 0;
        for at in said.split("m.rs:").skip(1).filter_map(|s| s.split(':').next()) {
            let line: usize = at.parse().unwrap();
            if let Some(c) = line.checked_sub(lines + 1).and_then(|n| calls.get_mut(n)) {
                left_out += usize::from(c.take().is_some());
            }
        }
        assert!(left_out > 0, "seed {seed}: {}", said.lines().take(9).collect::<String>());
    };
    let want: std::collections::BTreeMap<&str, &str> = printed
        .split("const F: &str = \"")
        .skip(1)
        .filter_map(|s| s.split('"').next().and_then(|s| s.split_once(' ')))
        .collect();
    let specs = spec::extract(&source);
    let (mut read, mut wrong) = (0, Vec::new());
    for (_, c) in specs.contracts() {
        let have = c.ensures.first().map_or("", String::as_str);
        let words: Vec<&str> = have
            .trim_matches(['[', ']', ' '])
            .split([' ', ','])
            .filter(|w| !w.is_empty())
            .collect();
        let [n, rule] = words[..] else { panic!("{have}") };
        read += 1;
        if want.get(n) != Some(&rule) {
            let call = calls[n.parse::<usize>().unwrap()].as_deref().unwrap_or("");
            wrong.push(format!("{call}\n  rustc: {:?}, here: {rule}", want.get(n)));
        }
    }
    assert!(wrong.is_empty(), "seed {seed}: {} of {read}\n{}", wrong.len(), wrong.join("\n"));
    eprintln!("seed {seed}: {read} read of {} that compile, of {cases}", want.len());
    assert!(want.len() * 5 > cases as usize && read * 3 > want.len() * 2, "{read}");
}

#[test]
fn closures_that_a_macro_writes_are_told_apart() {
    let src = r#"
#[derive(Clone, Copy)] pub struct A<T>(T, T);
#[derive(Clone, Copy)] pub struct B<T>(T, T);
macro_rules! imp { ($($t:ident $f:ident $g:ident $h:ident $k:expr, $w:expr;)*) => { $(
impl<T: Copy> $t<T> {
  fn map<U>(self, f: impl Fn(T) -> U) -> $t<U> { $t(f(self.0), f(self.1)) } }
impl $t<u8> {
  spec! { ensures: ret.0 == self.0 / $k && ret.1 == self.1 / $k }
  pub fn part(self) -> Self { self.map(|x| x / $k) }
  spec! { ensures: ret.0 == self.0 / $w }
  pub fn part_cannot_prove_this(self) -> Self { self.map(|x| x / $k) }
  spec! { ensures: ret == self.0 / $k }
  pub const fn fixed(self) -> u8 { let _ = &|x: u8| x / $k; self.0 / $k }
}
spec! { ensures: ret == a.wrapping_add($k) }
pub fn $f(a: u8) -> u8 { let f = |x: u8| { let g = |y: u8| y.wrapping_add($k); g(x) }; f(a) }
spec! { ensures: ret == a.wrapping_add($w) }
pub fn $g(a: u8) -> u8 { let f = |x: u8| { let g = |y: u8| y.wrapping_add($k); g(x) }; f(a) }
spec! { ensures: ret as u32 == x.iter().filter(|v| **v == $k).count() as u32 }
pub fn $h(x: [u8; 4]) -> usize { x.iter().filter(|v| **v == $k).count() }
)* } }
imp! { A fa fa_cannot_prove_this ha 1, 2; B fb fb_cannot_prove_this hb 2, 1; }
"#;
    told_apart(&format!("{SPEC}{src}"));
}

/// The dump does not say which is which of two that one function makes at one place.
#[test]
fn two_closures_of_one_function_at_one_place_are_not() {
    let src = r#"
macro_rules! two { ($($k:expr),*) => { [$({ let f = |x: u8| x / $k; f(8) }),*] } }
/// ensures: ret[0] == 8 && ret[1] == 4
pub fn both() -> [u8; 2] { two!(1, 2) }
"#;
    let Some(o) = verify_src("both", src) else { return };
    assert!(o.to_string().contains("which of the closures at one place"), "{o}");
}
