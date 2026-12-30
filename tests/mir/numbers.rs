//! Numbers of every width, and the 128-bit ones that are two machine words.

use crate::random::{self, Program};
use crate::support::told_apart;
use std::fmt::Write;

/// What the quotients of one number have to do with each other, and with it.
#[test]
fn quotients_by_constants_belong_together() {
    told_apart(
        r#"
spec! { ensures: ret.0 * 3600 + ret.1 * 60 + ret.2 == s && ret.1 < 60 && ret.2 < 60 }
pub fn clock(s: u32) -> (u32, u32, u32) { (s / 3600, s / 60 % 60, s % 60) }

spec! { ensures: ret.0 * 3600 + ret.1 * 60 + ret.2 == s && ret.1 < 59 }
pub fn clock_cannot_prove_this(s: u32) -> (u32, u32, u32) { (s / 3600, s / 60 % 60, s % 60) }

spec! { ensures: ret.0 * 86400 + ret.1 * 3600 + ret.2 * 60 + ret.3 == s }
pub fn days(s: u64) -> (u64, u64, u64, u64) {
    (s / 86400, s / 3600 % 24, s / 60 % 60, s % 60)
}

spec! { ensures: ret.0 * 86400 + ret.1 * 3600 + ret.2 * 60 + ret.3 == s }
pub fn days_cannot_prove_this(s: u64) -> (u64, u64, u64, u64) {
    (s / 86400, s / 3600 % 24, s / 60 % 60, s % 61)
}

spec! { ensures: ret == x / 10 / 10 }
pub fn hundreds(x: u64) -> u64 { x / 100 }

spec! { ensures: ret == x / 10 / 9 }
pub fn hundreds_cannot_prove_this(x: u64) -> u64 { x / 100 }

spec! {
    requires: a <= 100000 && b <= 100000 && c <= 100000,
    ensures: ret * 3 <= a + b + c && a + b + c < ret * 3 + 3,
}
pub fn mean(a: u32, b: u32, c: u32) -> u32 { (a + b + c) / 3 }

spec! {
    requires: a <= 100000 && b <= 100000 && c <= 100000,
    ensures: ret * 3 <= a + b + c && a + b + c < ret * 3 + 3,
}
pub fn mean_cannot_prove_this(a: u32, b: u32, c: u32) -> u32 { a / 3 + b / 3 + c / 3 }

spec! { requires: x <= 4000000000, ensures: ret % 512 == 0 && ret >= x && ret - x < 512 }
pub fn round_up(x: u32) -> u32 { (x + 511) / 512 * 512 }

spec! { requires: x <= 4000000000, ensures: ret % 512 == 0 && ret >= x && ret - x < 512 }
pub fn round_up_cannot_prove_this(x: u32) -> u32 { (x + 512) / 512 * 512 }

spec! { requires: -40 <= c && c <= 125, ensures: -40 <= ret && ret <= 257 }
pub fn fahrenheit(c: i32) -> i32 { c * 9 / 5 + 32 }

spec! { requires: -40 <= c && c <= 125, ensures: -40 < ret && ret <= 257 }
pub fn fahrenheit_cannot_prove_this(c: i32) -> i32 { c * 9 / 5 + 32 }
"#,
    );
}

/// The upper half of a product as it is made without a wider type.
#[test]
fn a_product_is_the_sum_of_products_of_halves() {
    let high = |low: &str| {
        format!(
            "(a: u64, b: u64) -> u64 {{
    let (a1, a0) = (a >> 32, a & 0xffff_ffff);
    let (b1, b0) = (b >> 32, b & 0xffff_ffff);
    let mid = a1 * b0 + (a0 * b0 >> 32);
    let low = a0 * b1 + {low};
    a1 * b1 + (mid >> 32) + (low >> 32)
}}"
        )
    };
    let contract = "spec! {
    requires: a < 1 << 63 && b < 1 << 63,
    ensures: ret as u128 == a as u128 * b as u128 >> 64,
}
pub fn high";
    let (right, wrong) = (high("(mid & 0xffff_ffff)"), high("0"));
    told_apart(&format!("{contract}{right}\n{contract}_cannot_prove_this{wrong}\n"));
}

#[test]
fn a_product_of_two_words_is_whole_in_128_bits() {
    told_apart(
        r#"
spec! { requires: true, ensures: ret as u128 == a as u128 * b as u128 >> 64 }
pub fn high(a: u64, b: u64) -> u64 { (a as u128 * b as u128 >> 64) as u64 }

spec! { requires: true, ensures: ret as u128 == a as u128 * b as u128 >> 63 }
pub fn high_cannot_prove_this(a: u64, b: u64) -> u64 { (a as u128 * b as u128 >> 64) as u64 }

spec! { requires: true, ensures: ret.1 as u128 * (1 << 64) + ret.0 as u128 == a as u128 + b as u128 }
pub fn carry(a: u64, b: u64) -> (u64, u64) {
    let sum = a as u128 + b as u128;
    (sum as u64, (sum >> 64) as u64)
}

spec! { requires: true, ensures: ret.1 == 0 }
pub fn carry_cannot_prove_this(a: u64, b: u64) -> (u64, u64) {
    let sum = a as u128 + b as u128;
    (sum as u64, (sum >> 64) as u64)
}

spec! { requires: m > 0 && a < m && b < m, ensures: ret as u128 == (a as u128 + b as u128) % m as u128 }
pub fn add_mod(a: u64, b: u64, m: u64) -> u64 {
    let (sum, m) = (a as u128 + b as u128, m as u128);
    (if sum >= m { sum - m } else { sum }) as u64
}

spec! { requires: m > 0, ensures: ret < m && ret as u128 == a as u128 * b as u128 % m as u128 }
pub fn mul_mod(a: u64, b: u64, m: u64) -> u64 { (a as u128 * b as u128 % m as u128) as u64 }

spec! { requires: m > 0, ensures: ret < m / 2 }
pub fn mul_mod_cannot_prove_this(a: u64, b: u64, m: u64) -> u64 {
    (a as u128 * b as u128 % m as u128) as u64
}
"#,
    );
}

#[test]
fn what_does_not_fit_128_bits_panics() {
    told_apart(
        r#"
spec! { requires: a <= u128::MAX - b, ensures: ret == a + b }
pub fn add(a: u128, b: u128) -> u128 { a + b }

spec! { requires: a < u128::MAX && b < 1 << 127, ensures: true }
pub fn add_cannot_prove_this(a: u128, b: u128) -> u128 { a + b }

spec! { requires: a > i128::MIN, ensures: ret >= 0 && (ret == a || ret == -a) }
pub fn magnitude(a: i128) -> i128 { if a < 0 { -a } else { a } }

spec! { requires: true, ensures: ret >= 0 }
pub fn magnitude_cannot_prove_this(a: i128) -> i128 { if a < 0 { -a } else { a } }

spec! { requires: a <= u128::MAX / 3, ensures: ret >= a && ret - a == 2 * a }
pub fn thrice(a: u128) -> u128 { a * 3 }

spec! { requires: a <= u128::MAX / 3 + 1, ensures: true }
pub fn thrice_cannot_prove_this(a: u128) -> u128 { a * 3 }

spec! { requires: b != 0 && (a > i128::MIN || b != -1), ensures: true }
pub fn quotient(a: i128, b: i128) -> i128 { a / b }

spec! { requires: b != 0, ensures: true }
pub fn quotient_cannot_prove_this(a: i128, b: i128) -> i128 { a / b }

spec! { requires: n < 128, ensures: ret.count_ones() == 1 && ret.trailing_zeros() == n }
pub fn bit(n: u32) -> u128 { 1 << n }

spec! { requires: n < 129, ensures: true }
pub fn bit_cannot_prove_this(n: u32) -> u128 { 1 << n }

spec! { requires: true, ensures: ret.is_none() == (a > u128::MAX - b) }
pub fn checked(a: u128, b: u128) -> Option<u128> { a.checked_add(b) }

spec! { requires: true, ensures: ret.is_some() }
pub fn checked_cannot_prove_this(a: i128, b: i128) -> Option<i128> { a.checked_sub(b) }
"#,
    );
}

/// An operator of a reference is a call, with no `assert` in front of it.
#[test]
fn a_shift_of_what_is_behind_a_reference() {
    told_apart(
        r#"
/// ensures: ret == x >> 4
pub fn high(x: &u8) -> u8 { x >> 4 }
/// requires: n < 32
/// ensures: ret == x << n
pub fn by_a_smaller_number(x: &u32, n: &u8) -> u32 { x << n }
/// requires: n >= 0 && n < 64
/// ensures: ret == x >> n
pub fn with_a_sign(x: &i64, n: &i32) -> i64 { x >> n }
/// requires: n < 8
/// ensures: *x == old(*x) << n
pub fn assigned(x: &mut u8, n: &u64) { *x <<= n; }
/// requires: n >= 0
/// ensures: true
pub fn as_wide_as_can_be(x: &u128, n: &i8) -> u128 { x << n }

/// ensures: ret == x >> 3
pub fn high_cannot_prove_this(x: &u8) -> u8 { x >> 4 }
/// requires: n <= 32
/// ensures: true
pub fn by_a_smaller_number_cannot_prove_this(x: &u32, n: &u8) -> u32 { x << n }
/// requires: n < 64
/// ensures: true
pub fn with_a_sign_cannot_prove_this(x: &i64, n: &i32) -> i64 { x >> n }
/// requires: n < 9
/// ensures: true
pub fn assigned_cannot_prove_this(x: &mut u8, n: &u64) { *x <<= n; }
/// ensures: true
pub fn as_wide_as_can_be_cannot_prove_this(x: &u128, n: &i8) -> u128 { x << n }
"#,
    );
}

/// The numbers of the arms are printed whole, and not as many bits of them as a word has.
#[test]
fn a_match_on_a_wide_number_looks_at_all_of_it() {
    told_apart(
        r#"
spec! { requires: true, ensures: ret == (if x == 0 { 1 } else if x == u128::MAX { 2 } else if x == 1 << 64 { 3 } else { 0 }) }
pub fn arms(x: u128) -> u8 { match x { 0 => 1, u128::MAX => 2, 0x1_0000_0000_0000_0000 => 3, _ => 0 } }

spec! { requires: x != 0, ensures: ret != 3 }
pub fn arms_cannot_prove_this(x: u128) -> u8 {
    match x { 0 => 1, u128::MAX => 2, 0x1_0000_0000_0000_0000 => 3, _ => 0 }
}

spec! { requires: true, ensures: ret == (match x { -1 => 1, i128::MIN => 2, _ => 0 }) }
pub fn signed_arms(x: i128) -> u8 { match x { -1 => 1, i128::MIN => 2, _ => 0 } }

spec! { requires: x as i64 == -1, ensures: ret == 1 }
pub fn signed_arms_cannot_prove_this(x: i128) -> u8 { match x { -1 => 1, i128::MIN => 2, _ => 0 } }

spec! { requires: true, ensures: ret == (x >= 1 << 100 && x <= i128::MAX as u128) }
pub fn within(x: u128) -> bool { matches!(x, 0x10_0000_0000_0000_0000_0000_0000..=0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff) }

spec! { requires: true, ensures: ret == (x >= 1 << 100) }
pub fn within_cannot_prove_this(x: u128) -> bool {
    matches!(x, 0x10_0000_0000_0000_0000_0000_0000..=0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff)
}
"#,
    );
}

#[test]
fn a_conversion_to_and_from_128_bits_is_rusts() {
    told_apart(
        r#"
spec! { requires: true, ensures: ret == x as i128 && (ret < 0) == (x < 0) }
pub fn wider(x: i64) -> i128 { i128::from(x) }

spec! { requires: true, ensures: ret == x as u64 as i128 }
pub fn wider_cannot_prove_this(x: i64) -> i128 { x.into() }

spec! { requires: true, ensures: ret.is_ok() == (x <= u64::MAX as u128) }
pub fn narrower(x: u128) -> Result<u64, ()> { u64::try_from(x).map_err(|_| ()) }

spec! { requires: x < 1 << 65, ensures: ret.is_ok() }
pub fn narrower_cannot_prove_this(x: u128) -> Result<u64, ()> { u64::try_from(x).map_err(|_| ()) }

spec! { requires: true, ensures: ret == (x >= 0) }
pub fn unsigned(x: i128) -> bool { u128::try_from(x).is_ok() }

spec! { requires: true, ensures: ret == x }
pub fn bytes(x: u128) -> u128 { u128::from_be_bytes(x.to_be_bytes()) }

spec! { requires: true, ensures: ret == x }
pub fn bytes_cannot_prove_this(x: u128) -> u128 { u128::from_be_bytes(x.to_le_bytes()) }

spec! { requires: true, ensures: ret[0] as u128 == x & 0xff && ret[15] as u128 == x >> 120 }
pub fn in_order(x: u128) -> [u8; 16] { x.to_le_bytes() }

spec! { requires: true, ensures: ret.0 == (x >> 64) as u64 && ret.1 == x as u64 }
pub fn halves(x: u128) -> (u64, u64) { ((x >> 64) as u64, x as u64) }
"#,
    );
}

#[test]
fn a_sum_of_words_is_followed_in_128_bits() {
    told_apart(
        r#"
spec! { requires: xs.len() <= 100, invariant: sum <= u64::MAX as u128 * i as u128 && i <= xs.len(), ensures: ret <= 100 * u64::MAX as u128 }
pub fn total(xs: &[u64]) -> u128 {
    let (mut sum, mut i) = (0u128, 0);
    while i < xs.len() {
        sum += xs[i] as u128;
        i += 1;
    }
    sum
}

spec! { requires: xs.len() <= 100, invariant: i <= xs.len(), ensures: true }
pub fn total_cannot_prove_this(xs: &[u128]) -> u128 {
    let (mut sum, mut i) = (0u128, 0);
    while i < xs.len() {
        sum += xs[i];
        i += 1;
    }
    sum
}

spec! { requires: xs.len() <= 1000, ensures: ret <= 1000 * u64::MAX as u128 }
pub fn mapped(xs: &[u64]) -> u128 { xs.iter().map(|x| *x as u128).sum() }

spec! { requires: xs.len() <= 1000, ensures: ret <= u64::MAX as u128 }
pub fn mapped_cannot_prove_this(xs: &[u64]) -> u128 { xs.iter().map(|x| *x as u128).sum() }

spec! { requires: xs.len() <= 1000, ensures: ret >= 1000 * i64::MIN as i128 && ret <= 1000 * i64::MAX as i128 + 1000 }
pub fn signed(xs: &[i64]) -> i128 { xs.iter().map(|x| *x as i128).sum() }

spec! { requires: xs.len() <= 1000, ensures: ret >= i64::MIN as i128 }
pub fn signed_cannot_prove_this(xs: &[i64]) -> i128 { xs.iter().map(|x| *x as i128).sum() }
"#,
    );
}

/// A range of 128-bit numbers can have more in it than a `usize` can count.
#[test]
fn a_range_of_wide_numbers_is_counted_or_refused() {
    told_apart(
        r#"
spec! { requires: from <= 1 << 100, ensures: ret == 3 * from + 3 }
pub fn three(from: u128) -> u128 {
    let mut sum = 0;
    let mut i = from;
    while i < from + 3 {
        sum += i;
        i += 1;
    }
    sum
}

spec! { requires: from <= 1 << 100, ensures: ret != 3 * (1 << 90) + 3 }
pub fn three_cannot_prove_this(from: u128) -> u128 {
    let mut sum = 0;
    let mut i = from;
    while i < from + 3 {
        sum += i;
        i += 1;
    }
    sum
}
"#,
    );
    crate::support::none_is_proved(
        r#"
spec! { requires: true, ensures: ret == 0 }
pub fn many(n: u128) -> usize { (0..n).filter(|k| *k == 1 << 70).count() }

spec! { requires: n > 1 << 64, ensures: ret == n as usize }
pub fn low_bits(n: u128) -> usize { (0..n).filter(|_| true).count() }

spec! { requires: true, ensures: (0..n).all(|k| k <= u64::MAX as u128) }
pub fn all(n: u128) -> u128 { n }
"#,
    );
}

const INTS: [&str; 11] =
    ["u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64", "u128", "i128", "usize"];

fn width(ty: &str) -> u32 {
    ty[1..].parse().unwrap_or(64)
}

struct Writer {
    seed: u64,
    vars: Vec<(String, &'static str)>,
    out: String,
}

impl Writer {
    fn roll(&mut self, n: usize) -> usize {
        self.seed = self.seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.seed >> 33) % n as u64) as usize
    }

    fn pick<'t>(&mut self, of: &[&'t str]) -> &'t str {
        of[self.roll(of.len())]
    }

    /// One of the types. The wide ones come more often than the others.
    fn ty(&mut self) -> &'static str {
        match self.roll(3) {
            0 => ["u128", "i128"][self.roll(2)],
            _ => INTS[self.roll(INTS.len())],
        }
    }

    fn literal(&mut self, ty: &str) -> String {
        let w = width(ty);
        match self.roll(6) {
            0 => format!("{ty}::MAX"),
            1 => format!("{ty}::MIN"),
            2 => format!(
                "({}{} << {})",
                self.roll(4),
                "u8 as ".to_string() + ty,
                self.roll(w as usize)
            ),
            3 => {
                let mut bits = 0u128;
                (0..4).for_each(|_| bits = bits << 32 | self.roll(1 << 31) as u128);
                format!("{:#x}{ty}", bits >> (129 - w))
            }
            _ => format!("{}{ty}", self.pick(&["0", "1", "2", "3", "5", "10", "100", "127"])),
        }
    }

    /// A variable of the type, or one of another as this type.
    fn leaf(&mut self, ty: &str) -> String {
        let k = self.roll(self.vars.len());
        let same = self.vars.iter().skip(k).chain(&self.vars).find(|v| v.1 == ty).cloned();
        match (self.roll(5), same) {
            (0, _) => self.literal(ty),
            (1..4, Some((name, _))) => name,
            _ => format!("({} as {ty})", self.vars[k].0),
        }
    }

    fn number(&mut self, ty: &str, depth: usize) -> String {
        if depth == 0 {
            return self.leaf(ty);
        }
        let (a, b) = (self.number(ty, depth - 1), self.number(ty, depth - 1));
        let w = width(ty);
        match self.roll(21) {
            0..=2 => {
                let op = self.pick(&["add", "sub", "mul"]);
                format!("{a}.wrapping_{op}({b})")
            }
            3 => format!("({a} {} {b})", self.pick(&["&", "|", "^"])),
            4 => format!("(!{a})"),
            5 => {
                // Seldom one that panics.
                let op = self.pick(&["+", "-", "*"]);
                format!("({a} / 4 {op} {b} / 16)")
            }
            6 => format!("({a} {} ({} % {w}))", self.pick(&["<<", ">>"]), self.leaf("u32")),
            7 => format!("({a} {} {})", self.pick(&["<<", ">>"]), self.roll(w as usize)),
            8 => format!("{a}.checked_div({b}).unwrap_or({})", self.leaf(ty)),
            9 => format!("({a} {} {})", self.pick(&["/", "%"]), self.pick(&["3", "7", "10", "64"])),
            10 | 11 => {
                let other = self.ty();
                format!("({} as {ty})", self.number(other, depth - 1))
            }
            12 => {
                let m =
                    self.pick(&["count_ones", "leading_zeros", "trailing_zeros", "count_zeros"]);
                format!("({a}.{m}() as {ty})")
            }
            13 => format!("{a}.{}()", self.pick(&["swap_bytes", "reverse_bits"])),
            14 => format!("{a}.rotate_{}({})", self.pick(&["left", "right"]), self.roll(140)),
            15 => {
                let m = self.pick(&[
                    "saturating_add",
                    "saturating_sub",
                    "saturating_mul",
                    "min",
                    "max",
                ]);
                format!("{a}.{m}({b})")
            }
            16 => {
                let op = self.pick(&["add", "sub", "mul", "rem"]);
                format!("{a}.checked_{op}({b}).unwrap_or({})", self.leaf(ty))
            }
            17 => format!("({}::from_le_bytes({a}.to_be_bytes()))", ty),
            18 => {
                let (x, y) = (self.literal(ty), self.literal(ty));
                format!("(match {a} {{ k if k == {x} || k > {y} => {b}, _ => {} }})", self.leaf(ty))
            }
            // What is an operator of a number is a function of a reference to one, and how far
            // is shifted can have any type.
            19 => match self.roll(2) {
                0 => format!("(&{a} {} &{b})", self.pick(&["&", "|", "^"])),
                _ => {
                    let (op, other) = (self.pick(&["<<", ">>"]), self.ty());
                    format!("(&{a} {op} &({} % 9))", self.leaf(other))
                }
            },
            _ => format!("(if {} {{ {a} }} else {{ {b} }})", self.truth()),
        }
    }

    fn truth(&mut self) -> String {
        let ty = self.ty();
        let op = self.pick(&["<", "<=", ">", ">=", "==", "!="]);
        format!("{} {op} {}", self.leaf(ty), self.leaf(ty))
    }

    fn program(seed: u64) -> Program {
        let mut w = Writer {
            seed: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15),
            vars: vec![("a".into(), "u8"), ("b".into(), "u8")],
            out: String::new(),
        };
        (0..5).for_each(|_| _ = w.roll(2));
        for k in 0..5 {
            let ty = w.ty();
            let depth = 1 + w.roll(2);
            let is = w.number(ty, depth);
            let _ = writeln!(w.out, "    let mut v{k}: {ty} = {is};");
            w.vars.push((format!("v{k}"), ty));
        }
        // One that a branch changes, and now and then a loop.
        let changed = 2 + w.roll(5);
        let (name, ty) = w.vars[changed].clone();
        let (when, is) = (w.truth(), w.number(ty, 1));
        let _ = writeln!(w.out, "    if {when} {{ {name} = {is}; }}");
        let loops = usize::from(w.roll(4) == 0);
        if loops == 1 {
            let is = w.number(ty, 1);
            let _ = writeln!(
                w.out,
                "    let mut i = 0u8;\n    // loop\n    while i < 3 {{ {name} = {is}; i += 1; }}"
            );
        }
        let all = (0..5).map(|k| format!("(v{k} as u128).rotate_left({})", 11 * k));
        let all: Vec<String> = all.collect();
        // Every bit of every one of them is in the result.
        let _ = writeln!(w.out, "    let h = {};", all.join(" ^ "));
        w.out += "    let h = h ^ h >> 64; let h = h ^ h >> 32; let h = h ^ h >> 16;\n";
        w.out += "    (h ^ h >> 8) as u8\n";
        Program { text: w.out, loops, outside: false }
    }
}

#[test]
fn random_numbers_of_every_width_are_what_rust_computes() {
    random::sweep("numbers", 150, Writer::program);
}
