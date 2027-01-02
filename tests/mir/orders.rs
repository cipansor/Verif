//! What it means that two values are equal, or that one comes before the other: for the types of
//! the library, for those that `#[derive]` makes it for, and for those that say it themselves.

use crate::random::{self, Program};
use crate::support::{none_is_proved, told_apart};
use std::fmt::Write;

/// The types that values are made of here.
#[derive(Clone)]
enum Kind {
    /// The name of one that has no parameter.
    Plain(&'static str),
    Option(Box<Kind>),
    Result(Box<Kind>, Box<Kind>),
    Pair(Box<Kind>, Box<Kind>),
    Array(Box<Kind>),
    Vec(Box<Kind>),
    Boxed(Box<Kind>),
    Pack(Box<Kind>),
    Reverse(Box<Kind>),
}

impl Kind {
    fn name(&self) -> String {
        match self {
            Kind::Plain(n) => n.to_string(),
            Kind::Option(t) => format!("Option<{}>", t.name()),
            Kind::Result(t, u) => format!("Result<{}, {}>", t.name(), u.name()),
            Kind::Pair(t, u) => format!("({}, {})", t.name(), u.name()),
            Kind::Array(t) => format!("[{}; 2]", t.name()),
            Kind::Vec(t) => format!("Vec<{}>", t.name()),
            Kind::Boxed(t) => format!("Box<{}>", t.name()),
            Kind::Pack(t) => format!("Pack<{}>", t.name()),
            Kind::Reverse(t) => format!("std::cmp::Reverse<{}>", t.name()),
        }
    }

    fn holds(&self, name: &str) -> bool {
        match self {
            Kind::Plain(n) => *n == name,
            Kind::Result(t, u) | Kind::Pair(t, u) => t.holds(name) || u.holds(name),
            Kind::Option(t)
            | Kind::Array(t)
            | Kind::Vec(t)
            | Kind::Boxed(t)
            | Kind::Pack(t)
            | Kind::Reverse(t) => t.holds(name),
        }
    }
}

struct Writer {
    seed: u64,
}

impl Writer {
    fn roll(&mut self, n: usize) -> usize {
        self.seed = self.seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.seed >> 33) % n as u64) as usize
    }

    fn pick<'t>(&mut self, of: &[&'t str]) -> &'t str {
        of[self.roll(of.len())]
    }

    fn kind(&mut self, depth: usize) -> Kind {
        let plain = ["u8", "i8", "bool", "char", "Rank", "Rank", "Sign", "Loose", "Down", "()"];
        let of = |w: &mut Self| Box::new(w.kind(depth - 1));
        match self.roll(if depth == 0 { 1 } else { 11 }) {
            0 | 1 => Kind::Plain(self.pick(&plain)),
            2 | 3 => Kind::Option(of(self)),
            4 => Kind::Result(of(self), of(self)),
            5 | 6 => Kind::Pair(of(self), of(self)),
            7 => Kind::Array(of(self)),
            8 => Kind::Vec(of(self)),
            9 => Kind::Pack(of(self)),
            _ if self.roll(3) == 0 => Kind::Reverse(of(self)),
            _ => Kind::Boxed(of(self)),
        }
    }

    /// A number that is small, so that two of them are often the same.
    fn byte(&mut self) -> String {
        let k = self.roll(4);
        match self.roll(6) {
            0 => "a".into(),
            1 => "b".into(),
            2 => format!("(a ^ {k})"),
            3 => format!("(b & {k})"),
            4 => format!("{k}"),
            _ => format!("(a & b | {k})"),
        }
    }

    fn value(&mut self, of: &Kind) -> String {
        match of {
            Kind::Plain("u8") => self.byte(),
            Kind::Plain("i8") => format!("({} as i8 - 2)", self.byte()),
            Kind::Plain("bool") => format!("({} > 1)", self.byte()),
            Kind::Plain("char") => format!("(({}) as char)", self.byte().replace("(", "(97 + ")),
            Kind::Plain("()") => "()".into(),
            Kind::Plain("Loose") => format!("Loose({}, {})", self.byte(), self.byte()),
            Kind::Plain("Down") => format!("Down({})", self.byte()),
            Kind::Plain("Sign") => {
                let all = ["Sign::Plus", "Sign::Minus", "Sign::Zero"];
                let (x, y) = (self.pick(&all), self.pick(&all));
                format!("(if {} > 1 {{ {x} }} else {{ {y} }})", self.byte())
            }
            Kind::Plain(_) => {
                let one = |w: &mut Self| match w.roll(3) {
                    0 => format!("Rank::High({})", w.byte()),
                    1 => "Rank::Low".into(),
                    _ => format!("Rank::Mid {{ x: {} as i8 - 2, y: {} }}", w.byte(), w.byte()),
                };
                let (x, y) = (one(self), one(self));
                format!("(if {} > 1 {{ {x} }} else {{ {y} }})", self.byte())
            }
            Kind::Option(t) => match self.roll(3) {
                0 => "None".into(),
                1 => format!("Some({})", self.value(t)),
                _ => format!(
                    "(if {} > 0 {{ Some({}) }} else {{ None }})",
                    self.byte(),
                    self.value(t)
                ),
            },
            Kind::Result(t, u) => {
                let (t, u) = (self.value(t), self.value(u));
                match self.roll(4) {
                    0 => format!("Ok({t})"),
                    1 => format!("Err({u})"),
                    _ => format!("(if {} > 1 {{ Ok({t}) }} else {{ Err({u}) }})", self.byte()),
                }
            }
            Kind::Pair(t, u) => format!("({}, {})", self.value(t), self.value(u)),
            Kind::Array(t) => format!("[{}, {}]", self.value(t), self.value(t)),
            Kind::Vec(t) => {
                let all: Vec<String> = (0..self.roll(3)).map(|_| self.value(t)).collect();
                format!("vec![{}]", all.join(", "))
            }
            Kind::Boxed(t) => format!("Box::new({})", self.value(t)),
            Kind::Pack(t) => {
                format!("Pack {{ t: {}, n: {} as i8 - 1 }}", self.value(t), self.byte())
            }
            Kind::Reverse(t) => format!("std::cmp::Reverse({})", self.value(t)),
        }
    }

    /// An answer about `x`, `y` and `z` of a type, as a number.
    fn question(&mut self, of: &Kind) -> String {
        // What orders itself need not have an order, so no more than one question is answered.
        let many = match (of.holds("Loose"), of.holds("Down")) {
            (true, _) => 6,
            (_, true) => 10,
            _ => 15,
        };
        match self.roll(many) {
            0 | 1 => "(x == y) as u8".into(),
            2 => "(x != y) as u8".into(),
            3 => "[&x, &y].contains(&&z) as u8".into(),
            4 => "(Some(&x) == [&y, &z].last().copied()) as u8".into(),
            5 => "((&x, &y) == (&y, &z)) as u8".into(),
            6 => format!("(x {} y) as u8", self.pick(&["<", "<=", ">", ">="])),
            7 => "x.cmp(&y) as i8 as u8".into(),
            8 => "x.partial_cmp(&y).map_or(9, |o| o as i8 as u8)".into(),
            9 => "((&x, 1u8) < (&y, 0u8)) as u8".into(),
            10 => format!("(std::cmp::{}(&x, &y) == &z) as u8", self.pick(&["max", "min"])),
            11 => {
                let m = self.pick(&["max", "min"]);
                format!("([&x, &y, &z].iter().{m}() == Some(&&x)) as u8")
            }
            12 => "{ let mut s = [&x, &y, &z]; s.sort(); (s[0] == &x) as u8 | ((s[2] == &y) as u8) << 1 }"
                .into(),
            13 => "[&x, &y, &z].is_sorted() as u8".into(),
            _ => "(if x <= y { [&x, &y] } else { [&y, &x] }).binary_search(&&z).is_ok() as u8".into(),
        }
    }

    fn program(seed: u64) -> Program {
        let mut w = Writer { seed: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) };
        (0..5).for_each(|_| _ = w.roll(2));
        let mut out = "    let mut h = 0u8;\n".to_string();
        for _ in 0..2 {
            let of = w.kind(2);
            let name = of.name();
            out += "    {\n";
            for v in ["x", "y", "z"] {
                let _ = writeln!(out, "        let {v}: {name} = {};", w.value(&of));
            }
            for _ in 0..2 {
                let _ = writeln!(out, "        h = h.rotate_left(2) ^ {};", w.question(&of));
            }
            out += "    }\n";
        }
        out += "    h\n";
        Program { text: out, loops: 0, outside: false }
    }
}

#[test]
fn random_comparisons_say_what_rust_says() {
    random::sweep("orders", 150, Writer::program);
}

/// `==` is the code that a type has for it, and what `#[derive]` makes compares the parts.
#[test]
fn an_equality_is_the_one_of_the_type() {
    let types = "
         #[derive(Clone)]
         pub struct Name(u8, u8);
         impl PartialEq for Name { fn eq(&self, o: &Name) -> bool { self.0 | 32 == o.0 | 32 } }
         impl PartialEq<u8> for Name { fn eq(&self, o: &u8) -> bool { self.0 == *o } }
         #[derive(PartialEq)]
         pub struct Entry { name: Name, n: u8 }
         #[derive(Clone, Copy)]
         pub enum Any { A, B(u8) }
         impl PartialEq for Any { fn eq(&self, _: &Any) -> bool { true } }
    ";
    told_apart(&format!(
        "{types}
         spec! {{ ensures: ret == (*a == *b) }}
         pub fn a(a: &Name, b: &Name) -> bool {{ a.0 | 32 == b.0 | 32 }}
         spec! {{ ensures: ret == (*a == *b) }}
         pub fn a_cannot_prove_this(a: &Name, b: &Name) -> bool {{ a.0 == b.0 }}
         spec! {{ ensures: ret == (a.name == b.name && a.n == b.n) }}
         pub fn b(a: &Entry, b: &Entry) -> bool {{ a == b }}
         spec! {{ ensures: ret == (a.name.0 == b.name.0 && a.n == b.n) }}
         pub fn b_cannot_prove_this(a: &Entry, b: &Entry) -> bool {{ a == b }}
         spec! {{ ensures: ret == xs.iter().any(|x| x.0 | 32 == b.0 | 32) }}
         pub fn c(xs: &[Name], b: &Name) -> bool {{ xs.contains(b) }}
         spec! {{ ensures: ret == xs.iter().any(|x| x.0 == b.0) }}
         pub fn c_cannot_prove_this(xs: &[Name], b: &Name) -> bool {{ xs.contains(b) }}
         spec! {{ ensures: ret == matches!(*a, Any::A) }}
         pub fn d(a: &Any) -> bool {{ matches!(a, Any::A) }}
         spec! {{ ensures: ret == (*a == Any::A) }}
         pub fn d_cannot_prove_this(a: &Any) -> bool {{ matches!(a, Any::A) }}
         spec! {{ ensures: ret == (a.as_ref().map(|a| a.0) == b.as_ref().map(|b| b.0)) }}
         pub fn e_cannot_prove_this(a: &Option<Name>, b: &Option<Name>) -> bool {{ a == b }}
    "
    ));
    // `!=` need not be the opposite, one can panic, and one can do something else as well.
    none_is_proved(
        "
         pub struct A(u8);
         impl PartialEq for A { fn eq(&self, _: &A) -> bool { true } fn ne(&self, _: &A) -> bool { true } }
         pub struct B(u8);
         impl PartialEq for B { fn eq(&self, o: &B) -> bool { self.0 + o.0 > 3 } }
         pub static SEEN: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);
         pub struct C(u8);
         impl PartialEq for C {
             fn eq(&self, _: &C) -> bool { SEEN.store(1, std::sync::atomic::Ordering::Relaxed); true }
         }
         spec! { ensures: ret == !(*a == *b) }
         pub fn a_cannot_prove_this(a: &A, b: &A) -> bool { a.0 != a.0 }
         spec! { ensures: !ret }
         pub fn b_cannot_prove_this(a: &[A; 1], b: &[A; 1]) -> bool { a != b }
         spec! { ensures: true }
         pub fn c_cannot_prove_this(a: &Option<B>, b: &Option<B>) -> bool { a == b }
         spec! { ensures: ret == (*a == *b) }
         pub fn d_cannot_prove_this(a: &Option<B>, b: &Option<B>) -> bool { true }
         spec! { ensures: ret == 0 }
         pub fn e_cannot_prove_this(a: &[C; 1], b: &[C; 1]) -> u8 {
             SEEN.store(0, std::sync::atomic::Ordering::Relaxed);
             let _ = a == b;
             SEEN.load(std::sync::atomic::Ordering::Relaxed)
         }
    ",
    );
}

/// What `#[derive]` orders is ordered by its parts, and an enum by its discriminants first.
#[test]
fn an_order_is_the_one_of_the_type() {
    let types = "
         use std::cmp::Ordering;
         #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
         pub enum Level { High = 3, Low = 1, Mid = 2 }
         #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
         pub struct Job { level: Level, at: u32 }
         #[derive(Clone, Copy, PartialEq, Eq)]
         pub struct Last(u8);
         impl PartialOrd for Last { fn partial_cmp(&self, o: &Last) -> Option<Ordering> { Some(self.cmp(o)) } }
         impl Ord for Last { fn cmp(&self, o: &Last) -> Ordering { o.0.cmp(&self.0) } }
    ";
    told_apart(&format!(
        "{types}
         spec! {{ ensures: ret == (a.level as u8 > b.level as u8) }}
         pub fn a(a: Job, b: Job) -> bool {{ (a.level, 0u8) > (b.level, 0u8) }}
         spec! {{ ensures: ret == matches!((a.level, b.level), (Level::Mid | Level::Low, Level::High)) }}
         pub fn a_cannot_prove_this(a: Job, b: Job) -> bool {{ Some(a.level) < Some(b.level) }}
         spec! {{ ensures: ret >= a && ret >= b && (ret == a || ret == b) }}
         pub fn b(a: Job, b: Job) -> Job {{ std::cmp::max(a, b) }}
         spec! {{ ensures: ret.at >= a.at && ret.at >= b.at }}
         pub fn b_cannot_prove_this(a: Job, b: Job) -> Job {{ std::cmp::max(a, b) }}
         spec! {{ ensures: (0..3).all(|i| ret[0] <= ret[i]) && ret.contains(&xs[1]) }}
         pub fn c(xs: [Job; 3]) -> [Job; 3] {{ let mut xs = xs; xs.sort(); xs }}
         spec! {{ ensures: (0..3).all(|i| ret[0] >= ret[i]) }}
         pub fn c_cannot_prove_this(xs: [Job; 3]) -> [Job; 3] {{ let mut xs = xs; xs.sort(); xs }}
         spec! {{ ensures: ret == (a.0 > b.0) }}
         pub fn d(a: Last, b: Last) -> bool {{ Some(a) < Some(b) }}
         spec! {{ ensures: ret == (a.0 < b.0) }}
         pub fn d_cannot_prove_this(a: Last, b: Last) -> bool {{ Some(a) < Some(b) }}
         spec! {{ ensures: ret == a.cmp(&b).is_lt() && ret == (a < b) }}
         pub fn e(a: (Last, u8), b: (Last, u8)) -> bool {{ a < b }}
    "
    ));
    // Whoever writes an order can make it anything, so nothing is taken from one that has two
    // answers, and nothing that needs an order is taken from one at all.
    none_is_proved(
        "
         use std::cmp::Ordering;
         #[derive(Clone, Copy, PartialEq, Eq)]
         pub struct A(u8);
         impl PartialOrd for A { fn partial_cmp(&self, o: &A) -> Option<Ordering> { self.0.partial_cmp(&o.0) } }
         impl Ord for A { fn cmp(&self, o: &A) -> Ordering { o.0.cmp(&self.0) } }
         #[derive(Clone, Copy, PartialEq, Eq)]
         pub struct B(u8);
         impl PartialOrd for B {
             fn partial_cmp(&self, o: &B) -> Option<Ordering> { Some(self.cmp(o)) }
             fn lt(&self, _: &B) -> bool { true }
         }
         impl Ord for B { fn cmp(&self, o: &B) -> Ordering { self.0.cmp(&o.0) } }
         #[derive(Clone, Copy, PartialEq, Eq, Debug)]
         pub struct C(u8);
         impl PartialOrd for C { fn partial_cmp(&self, o: &C) -> Option<Ordering> { Some(self.cmp(o)) } }
         impl Ord for C { fn cmp(&self, _: &C) -> Ordering { Ordering::Less } }
         spec! { ensures: ret == (a.0 < b.0) }
         pub fn a_cannot_prove_this(a: A, b: A) -> bool { Some(a) < Some(b) }
         spec! { ensures: ret == (a.0 > b.0) }
         pub fn b_cannot_prove_this(a: A, b: A) -> bool { (a, 1) < (b, 1) }
         spec! { ensures: ret == (a.0 < b.0) }
         pub fn c_cannot_prove_this(a: [B; 1], b: [B; 1]) -> bool { a < b }
         spec! { ensures: ret[0] == a }
         pub fn d_cannot_prove_this(a: C, b: C) -> [C; 2] { let mut x = [a, b]; x.sort(); x }
         spec! { ensures: ret == Some(b) }
         pub fn e_cannot_prove_this(a: C, b: C) -> Option<C> { [a, b].iter().copied().max() }
    ",
    );
}

/// A value of a type that holds itself has no end, and the verifier ran out of stack.
#[test]
fn what_holds_itself_is_compared_as_far_as_it_is_known() {
    told_apart(
        "
         #[derive(PartialEq, PartialOrd)]
         pub enum Tree { Leaf, Node(Box<Tree>, u32, Box<Tree>) }
         fn one(n: u32) -> Tree { Tree::Node(Box::new(Tree::Leaf), n, Box::new(Tree::Leaf)) }
         spec! { ensures: ret == (a == b) }
         pub fn a(a: u32, b: u32) -> bool { Some(one(a)) == Some(one(b)) }
         spec! { ensures: ret == (a <= b) }
         pub fn a_cannot_prove_this(a: u32, b: u32) -> bool { Some(one(a)) < Some(one(b)) }
         spec! { ensures: *t == old(*t) }
         pub fn b(t: &mut Tree) { if let Tree::Node(_, n, _) = t { *n = *n | 0; } }
         spec! { ensures: *t == old(*t) }
         pub fn b_cannot_prove_this(t: &mut Tree) { if let Tree::Node(_, n, _) = t { *n = *n | 1; } }
    ",
    );
    none_is_proved(
        "
         #[derive(Clone, PartialEq, PartialOrd)]
         pub struct List { n: u32, next: Option<Box<List>>, all: Vec<List> }
         spec! { ensures: ret == (*a == *b) }
         pub fn a_cannot_prove_this(a: &List, b: &List) -> bool { a.n == b.n }
         spec! { ensures: ret == (a.n == b.n) }
         pub fn b_cannot_prove_this(a: &Option<List>, b: &Option<List>) -> bool { a == b }
         spec! { ensures: ret }
         pub fn c_cannot_prove_this(a: &Option<List>, b: &Option<List>) -> bool { a <= b }
    ",
    );
}

/// The steps of `==` and `<` are those of each value of the crate's types that they compare.
#[test]
fn a_comparison_takes_as_long_as_its_parts() {
    told_apart(
        "
         #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
         pub enum Kind { A, B(u8) }
         spec! { steps: 4 }
         pub fn a(a: &Option<Kind>, b: &Option<Kind>) -> bool { a == b }
         spec! { steps: 3 * a.len() + 3 }
         pub fn b(a: &[Kind], b: &[Kind]) -> bool { a == b }
         spec! { steps: 1 }
         pub fn b_cannot_prove_this(a: &[Kind], b: &[Kind]) -> bool { a == b }
    ",
    );
    none_is_proved(
        "
         pub struct Slow(Vec<u8>);
         impl PartialEq for Slow {
             fn eq(&self, o: &Slow) -> bool { (0..self.0.len()).all(|i| o.0.get(i) == self.0.get(i)) }
         }
         spec! { steps: 100 }
         pub fn a_cannot_prove_this(a: &Option<Slow>, b: &Option<Slow>) -> bool { a == b }
    ",
    );
}

/// A crate can have a `Clone` or a `PartialEq` for a `Box<T>` or a `&T` where `T` has none. That
/// was run for one that stands alone, and not for one that is a part of something.
#[test]
fn an_impl_for_a_pointer_is_that_of_a_part_too() {
    none_is_proved(
        "
         use core::cmp::Ordering;
         use core::fmt::{Debug, Formatter, Result};
         use core::hash::{Hash, Hasher};
         pub struct L(pub u8);
         impl Clone for Box<L> { fn clone(&self) -> Self { Box::new(L(self.0 / 2)) } }
         impl Debug for Box<L> { fn fmt(&self, _: &mut Formatter<'_>) -> Result { panic!() } }
         impl Hash for Box<L> { fn hash<S: Hasher>(&self, _: &mut S) { panic!() } }
         impl PartialEq for Box<L> { fn eq(&self, _: &Self) -> bool { false } }
         impl PartialOrd for Box<L> {
             fn partial_cmp(&self, _: &Self) -> Option<Ordering> { Some(Ordering::Less) }
         }
         spec! { requires: a.is_some(), ensures: ret == a.as_ref().unwrap().0 }
         pub fn a_cannot_prove_this(a: &Option<Box<L>>) -> u8 {
             match a.clone() { Some(b) => b.0, None => 0 }
         }
         spec! { ensures: ret[0].0 == a[0].0 }
         pub fn b_cannot_prove_this(a: &[Box<L>; 1]) -> [Box<L>; 1] { a.clone() }
         spec! { ensures: ret == a.0.0 }
         pub fn c_cannot_prove_this(a: &(Box<L>, u8)) -> u8 { a.clone().0.0 }
         #[derive(Clone)]
         pub struct Has { all: Vec<Box<L>> }
         spec! { requires: a.all.len() == 1, ensures: ret == a.all[0].0 }
         pub fn d_cannot_prove_this(a: &Has) -> u8 { a.clone().all[0].0 }
         pub fn e_cannot_prove_this(a: &Option<Box<L>>) -> String { format!(\"{a:?}\") }
         pub fn f_cannot_prove_this<S: Hasher>(a: &Option<Box<L>>, s: &mut S) { a.hash(s) }
         spec! { ensures: ret }
         pub fn g_cannot_prove_this() -> bool { Some(Box::new(L(3))) == Some(Box::new(L(3))) }
         spec! { ensures: ret }
         pub fn h_cannot_prove_this() -> bool { vec![Box::new(L(3))] == vec![Box::new(L(3))] }
         spec! { ensures: !ret }
         pub fn i_cannot_prove_this() -> bool { Some(Box::new(L(3))) < Some(Box::new(L(3))) }
         spec! { ensures: ret == (*a == *b) }
         pub fn j_cannot_prove_this(a: &[Box<L>; 1], b: &[Box<L>; 1]) -> bool { a[0].0 == b[0].0 }
         pub struct R(pub u8);
         impl PartialEq for &R { fn eq(&self, _: &Self) -> bool { false } }
         impl Debug for &R { fn fmt(&self, _: &mut Formatter<'_>) -> Result { panic!() } }
         spec! { ensures: ret }
         pub fn k_cannot_prove_this(a: &R) -> bool { Some(a) == Some(a) }
         pub fn l_cannot_prove_this(a: &[&R]) -> String { format!(\"{a:?}\") }
         pub struct W<T>(pub u8, pub T);
         pub type Two<T> = Box<Box<W<T>>>;
         use core::clone::Clone as Same;
         impl<T: Copy> Same for Two<T> {
             fn clone(&self) -> Self { Box::new(Box::new(W(self.0 / 2, self.1))) }
         }
         spec! { ensures: ret[0].0 == a[0].0 }
         pub fn m_cannot_prove_this(a: &[Box<Box<W<u8>>>; 1]) -> [Two<u8>; 1] { a.clone() }
    ",
    );
}

/// The type that is compared is not all that says how: a `Box<T>` can be compared with a `T` in
/// another way than two `T`s.
#[test]
fn two_types_are_not_compared_as_two_of_one() {
    none_is_proved(
        "
         use core::marker::PhantomData;
         #[derive(PartialEq, Debug)]
         pub struct A(pub u8);
         impl PartialEq<A> for Box<A> { fn eq(&self, _: &A) -> bool { false } }
         impl PartialEq<Box<A>> for A { fn eq(&self, _: &Box<A>) -> bool { false } }
         impl PartialEq<A> for &A { fn eq(&self, _: &A) -> bool { false } }
         spec! { ensures: ret }
         pub fn a_cannot_prove_this() -> bool { [Box::new(A(1))] == [A(1)] }
         spec! { ensures: ret }
         pub fn b_cannot_prove_this() -> bool { vec![A(1)] == vec![Box::new(A(1))] }
         spec! { ensures: ret }
         pub fn c_cannot_prove_this(a: &A) -> bool { [a] == [A(a.0)] }
         spec! { ensures: ret == (a == b) }
         pub fn d_cannot_prove_this(a: &[Box<A>; 1], b: &[A; 1]) -> bool { a[0].0 == b[0].0 }
         pub fn e_cannot_prove_this() { assert_eq!([Box::new(A(1))], [A(1)]); }
         #[derive(PartialEq)]
         pub struct W<T>(pub u8, pub PhantomData<T>);
         impl PartialEq<W<u16>> for W<u8> { fn eq(&self, _: &W<u16>) -> bool { false } }
         spec! { requires: a[0].0 == b[0].0, ensures: ret }
         pub fn f_cannot_prove_this(a: &[W<u8>; 1], b: &[W<u16>; 1]) -> bool { a == b }
         spec! { ensures: ret == (a == b) }
         pub fn g_cannot_prove_this(a: &W<u8>, b: &W<u16>) -> bool { a.0 == b.0 }
         pub struct Own(pub u8);
         impl PartialEq for Own { fn eq(&self, o: &Self) -> bool { self.0 == o.0 } }
         impl PartialEq<Own> for &Own { fn eq(&self, _: &Own) -> bool { false } }
         spec! { ensures: ret }
         pub fn h_cannot_prove_this(a: &Own) -> bool { [a] == [Own(a.0)] }
    ",
    );
    told_apart(
        "
         pub struct Plain(pub u8);
         impl PartialEq for Plain { fn eq(&self, o: &Self) -> bool { self.0 == o.0 } }
         impl PartialEq<u8> for Plain { fn eq(&self, o: &u8) -> bool { self.0 == *o } }
         impl PartialEq<Plain> for u8 { fn eq(&self, o: &Plain) -> bool { *self == o.0 } }
         spec! { ensures: ret }
         pub fn a(a: u8) -> bool { [Plain(a)] == [Plain(a)] && Plain(a) == a && a == Plain(a) }
         spec! { ensures: ret }
         pub fn a_cannot_prove_this(a: u8, b: u8) -> bool { [Plain(a)] == [Plain(b)] }
    ",
    );
}
