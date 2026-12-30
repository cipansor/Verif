//! Floating point in bits against that of the machine.
//!
//! Numbers of 8 bits are all tried. What a processor would make of them is worked out in
//! `f64`, which has more than twice their bits, so that rounding twice changes nothing.

use verif::float::{self, Rounding};
use verif::smt::{self, Pred, Var, word};

/// The value of a term where the variables are these.
fn at(term: Var, x: u128, y: u128) -> u128 {
    smt::evaluate(term, |i| Some([x, y][i as usize])).expect("a value")
}

fn bit(p: Pred) -> Var {
    smt::ite(p, word(1, 1), word(0, 1))
}

/// The numbers from zero on that a format has, in order. The index is how each is written.
struct Small {
    width: u8,
    fraction: u32,
    numbers: Vec<f64>,
}

impl Small {
    fn new(width: u8, fraction: u32) -> Small {
        let top = (1 << (u32::from(width) - 1 - fraction)) - 1;
        let one = |e: i32, f: i32| (f64::from(f)) * 2f64.powi(e - top / 2 - fraction as i32);
        let all = (0..=top).flat_map(|e| (0..1 << fraction).map(move |f| (e, f)));
        // With infinity as if it were the next number, which is how rounding sees it.
        let numbers = all
            .take_while(|(e, f)| *e < top || *f == 0)
            .map(|(e, f)| if e == 0 { one(1, f) } else { one(e, (1 << fraction) + f) })
            .collect();
        Small { width, fraction, numbers }
    }

    fn infinity(&self) -> usize {
        self.numbers.len() - 1
    }

    fn nan(&self) -> u128 {
        (self.infinity() | 1 << (self.fraction - 1)) as u128
    }

    fn read(&self, bits: u128) -> f64 {
        let size = bits as usize & ((1 << (self.width - 1)) - 1);
        let a = match size.cmp(&self.infinity()) {
            std::cmp::Ordering::Less => self.numbers[size],
            std::cmp::Ordering::Equal => f64::INFINITY,
            std::cmp::Ordering::Greater => f64::NAN,
        };
        if bits >> (self.width - 1) == 1 { -a } else { a }
    }

    fn write(&self, x: f64) -> u128 {
        if x.is_nan() {
            return self.nan();
        }
        let above = self.numbers.partition_point(|n| *n <= x.abs());
        let size = match self.numbers.get(above) {
            None => self.infinity(),
            Some(next) => {
                let last = self.numbers[above - 1];
                let (down, up) = (x.abs() - last, next - x.abs());
                above - usize::from(down < up || down == up && above % 2 == 1)
            }
        };
        size as u128 | u128::from(x.is_sign_negative()) << (self.width - 1)
    }
}

/// A function of two numbers of one format that gives another, on bits.
type Machine = Box<dyn Fn(u128, u128) -> u128>;

struct Operation {
    name: &'static str,
    term: fn(Var, Var) -> Var,
    f32: fn(f32, f32) -> f32,
    f64: fn(f64, f64) -> f64,
}

const TWO: [Operation; 5] = [
    Operation { name: "%", term: float::rem, f32: |x, y| x % y, f64: |x, y| x % y },
    Operation { name: "+", term: float::add, f32: |x, y| x + y, f64: |x, y| x + y },
    Operation { name: "-", term: float::sub, f32: |x, y| x - y, f64: |x, y| x - y },
    Operation { name: "*", term: float::mul, f32: |x, y| x * y, f64: |x, y| x * y },
    Operation { name: "/", term: float::div, f32: |x, y| x / y, f64: |x, y| x / y },
];

const ONE: [Operation; 8] = [
    Operation {
        name: "sqrt",
        term: |x, _| float::sqrt(x),
        f32: |x, _| x.sqrt(),
        f64: |x, _| x.sqrt(),
    },
    Operation {
        name: "trunc",
        term: |x, _| float::round(Rounding::ToZero, x),
        f32: |x, _| x.trunc(),
        f64: |x, _| x.trunc(),
    },
    Operation {
        name: "floor",
        term: |x, _| float::round(Rounding::Down, x),
        f32: |x, _| x.floor(),
        f64: |x, _| x.floor(),
    },
    Operation {
        name: "ceil",
        term: |x, _| float::round(Rounding::Up, x),
        f32: |x, _| x.ceil(),
        f64: |x, _| x.ceil(),
    },
    Operation {
        name: "round",
        term: |x, _| float::round(Rounding::Nearest, x),
        f32: |x, _| x.round(),
        f64: |x, _| x.round(),
    },
    Operation {
        name: "round_ties_even",
        term: |x, _| float::round(Rounding::NearestEven, x),
        f32: |x, _| x.round_ties_even(),
        f64: |x, _| x.round_ties_even(),
    },
    Operation { name: "neg", term: |x, _| float::neg(x), f32: |x, _| -x, f64: |x, _| -x },
    Operation { name: "abs", term: |x, _| float::abs(x), f32: |x, _| x.abs(), f64: |x, _| x.abs() },
];

impl Operation {
    /// What the machine makes of the bits of two numbers.
    fn machine(&self, width: u8) -> Machine {
        let (of32, of64) = (self.f32, self.f64);
        match width {
            8 | 16 => {
                let f = Small::new(width, if width == 8 { 3 } else { 10 });
                Box::new(move |x, y| f.write(of64(f.read(x), f.read(y))))
            }
            32 => Box::new(move |x, y| {
                let z = of32(f32::from_bits(x as u32), f32::from_bits(y as u32));
                if z.is_nan() { 0x7fc0_0000 } else { z.to_bits().into() }
            }),
            _ => Box::new(move |x, y| {
                let z = of64(f64::from_bits(x as u64), f64::from_bits(y as u64));
                if z.is_nan() { 0x7ff8 << 48 } else { z.to_bits().into() }
            }),
        }
    }

    fn check(&self, width: u8, inputs: impl Iterator<Item = (u128, u128)>) {
        smt::with_fresh(|| {
            let (x, y) = (smt::var_named(0, width), smt::var_named(1, width));
            let (term, machine) = ((self.term)(x, y), self.machine(width));
            let nan = at(float::nan(width), 0, 0);
            for (a, b) in inputs {
                let (got, want) = (at(term, a, b), machine(a, b));
                // A bit is changed or taken from a NaN too, and Rust keeps the rest.
                let is_nan = at(bit(float::is_nan(x)), a, b) == 1;
                if ["neg", "abs"].contains(&self.name) && is_nan {
                    assert_eq!(got & (nan - 1), a & (nan - 1), "{} of {a:#x}", self.name);
                    continue;
                }
                assert_eq!(
                    got, want,
                    "{} of {a:#x} and {b:#x}: {got:#x}, not {want:#x}",
                    self.name
                );
            }
        });
    }
}

/// Numbers of 32 or 64 bits that are likely to be wrong.
fn edges(width: u8) -> Vec<u128> {
    let (top, m): (u128, u32) = if width == 32 { (0xff, 23) } else { (0x7ff, 52) };
    let (bias, unit) = (top / 2, top / 2 + u128::from(m));
    let half = 1 << (m - 1);
    let fractions = [0, 1, half - 1, half, half + 1, (1 << m) - 1];
    let exponents = [0, 1, 2, bias - 1, bias, bias + 1, unit - 1, unit, unit + 1, top - 1, top];
    let signs = [0, 1u128 << (width - 1)];
    let both = |e: u128| fractions.map(|f| e << m | f).into_iter();
    let sizes = exponents.into_iter().flat_map(both);
    sizes.flat_map(|x| signs.map(|s| s | x)).collect()
}

/// Pairs of numbers at random: any two, or two of about the same size.
fn some_pairs(width: u8, count: u64) -> impl Iterator<Item = (u128, u128)> {
    let mut state = 0x9e37_79b9_7f4a_7c15u64 | u64::from(width);
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        u128::from(state.wrapping_mul(0x2545_f491_4f6c_dd1d) >> (64 - width))
    };
    let m = if width == 32 { 23 } else { 52 };
    (0..count).map(move |k| {
        let (x, y, near) = (next(), next(), next() % 9);
        match k % 3 {
            0 => (x, y),
            1 => (x, x ^ (y & 0xff)),
            _ => {
                let e = (x >> m & (y >> m | 0xf0) & ((1 << (width - 1 - m)) - 1)) + near;
                let e = e.saturating_sub(4).min((1 << (width - 1 - m)) - 2);
                (x, y & !(((1 << (width - 1 - m)) - 1) << m) | e << m)
            }
        }
    })
}

fn pairs(all: Vec<u128>) -> impl Iterator<Item = (u128, u128)> {
    let ys = all.clone();
    all.into_iter().flat_map(move |x| ys.clone().into_iter().map(move |y| (x, y)))
}

#[test]
fn every_number_of_8_bits_is_computed_with_as_ieee_says() {
    for op in TWO {
        op.check(8, pairs((0..256).collect()));
    }
    for op in ONE {
        op.check(8, (0..256).map(|x| (x, 0)));
        op.check(16, (0..1 << 16).step_by(7).map(|x| (x, 0)));
    }
}

#[test]
fn an_f32_is_computed_with_as_the_machine_does() {
    for op in TWO {
        op.check(32, pairs(edges(32)).step_by(5).chain(some_pairs(32, 4000)));
    }
    for op in ONE {
        op.check(32, edges(32).into_iter().map(|x| (x, 0)).chain(some_pairs(32, 4000)));
    }
}

#[test]
fn an_f64_is_computed_with_as_the_machine_does() {
    for op in TWO {
        op.check(64, pairs(edges(64)).step_by(5).chain(some_pairs(64, 4000)));
    }
    for op in ONE {
        op.check(64, edges(64).into_iter().map(|x| (x, 0)).chain(some_pairs(64, 4000)));
    }
}

#[test]
fn numbers_are_compared_as_the_machine_does() {
    let terms: [fn(Var, Var) -> Pred; 3] = [float::eq, float::lt, float::le];
    let of_f64 = |x: f64, y: f64| [x == y, x < y, x <= y];
    let check = |width,
                 inputs: &mut dyn Iterator<Item = (u128, u128)>,
                 want: &dyn Fn(u128, u128) -> [bool; 3]| {
        smt::with_fresh(|| {
            let (x, y) = (smt::var_named(0, width), smt::var_named(1, width));
            let terms = terms.map(|t| bit(t(x, y)));
            for (a, b) in inputs {
                let got = terms.map(|t| at(t, a, b) == 1);
                assert_eq!(got, want(a, b), "{a:#x} and {b:#x}");
            }
        });
    };
    let f = Small::new(8, 3);
    check(8, &mut pairs((0..256).collect()), &|x, y| of_f64(f.read(x), f.read(y)));
    let of = |x: u128| f32::from_bits(x as u32).into();
    check(32, &mut pairs(edges(32)).chain(some_pairs(32, 3000)), &|x, y| of_f64(of(x), of(y)));
    let of = |x: u128| f64::from_bits(x as u64);
    check(64, &mut pairs(edges(64)).chain(some_pairs(64, 3000)), &|x, y| of_f64(of(x), of(y)));
}

#[test]
fn a_number_is_what_the_machine_says_it_is() {
    smt::with_fresh(|| {
        let x = smt::var_named(0, 64);
        let kinds: [fn(Var) -> Pred; 5] = [
            float::is_nan,
            float::is_infinite,
            float::is_finite,
            float::is_zero,
            float::is_sign_negative,
        ];
        let kinds = kinds.map(|k| bit(k(x)));
        let copied = float::copysign(x, smt::var_named(1, 64));
        for (a, b) in
            edges(64).into_iter().zip(edges(64).into_iter().rev()).chain(some_pairs(64, 900))
        {
            let of = f64::from_bits(a as u64);
            let want =
                [of.is_nan(), of.is_infinite(), of.is_finite(), of == 0.0, of.is_sign_negative()];
            assert_eq!(kinds.map(|k| at(k, a, b) == 1), want, "{of}");
            assert_eq!(at(copied, a, b), of.copysign(f64::from_bits(b as u64)).to_bits().into());
        }
    });
}

/// Each integer type as its width, whether it has a sign, and the casts of it as words.
macro_rules! integers {
    ($($int:ident)*) => {
        [$((
            $int::BITS as u8,
            $int::MIN != 0,
            (|x| (x as $int as f32).to_bits().into()) as fn(u128) -> u128,
            (|x| (x as $int as f64).to_bits().into()) as fn(u128) -> u128,
            (|x| f32::from_bits(x as u32) as $int as u128) as fn(u128) -> u128,
            (|x| f64::from_bits(x as u64) as $int as u128) as fn(u128) -> u128,
        )),*]
    };
}

#[test]
fn an_integer_becomes_the_number_that_a_cast_gives_and_back() {
    let low = |x: u128, w: u8| x & (u128::MAX >> (128 - w));
    for (w, signed, to32, to64, from32, from64) in
        integers!(u8 u16 u32 u64 u128 i8 i16 i32 i64 i128)
    {
        smt::with_fresh(|| {
            let x = smt::var_named(0, w);
            let near = |k: u32| (0..5).map(move |d| (1u128 << k).wrapping_add(d).wrapping_sub(2));
            let numbers = (0..u32::from(w))
                .flat_map(|k| near(k).chain([u128::MAX >> k, !(3 << k), 0x01ff_ffff << k]));
            let terms = [32, 64].map(|to| float::from_int(x, signed, to));
            for n in numbers.map(|n| low(n, w)) {
                let of = if signed { (n << (128 - w)) as i128 as u128 } else { n };
                let of = if signed { (of as i128 >> (128 - w)) as u128 } else { of };
                assert_eq!(terms.map(|t| at(t, n, 0)), [to32(of), to64(of)], "{n:#x} of {w} bits");
            }
        });
        for (width, from) in [(32, from32), (64, from64)] {
            smt::with_fresh(|| {
                let term = float::to_int(smt::var_named(0, width), signed, w);
                let more = some_pairs(width, 900).map(|p| p.0);
                for x in edges(width).into_iter().chain(more) {
                    assert_eq!(at(term, x, 0), low(from(x), w), "{x:#x} to {w} bits");
                }
            });
        }
    }
}

#[test]
fn a_number_of_one_format_becomes_the_nearest_of_another() {
    smt::with_fresh(|| {
        let (x, y) = (smt::var_named(0, 32), smt::var_named(1, 64));
        let (wide, narrow) = (float::convert(x, 64), float::convert(y, 32));
        let more = some_pairs(64, 4000).map(|p| p.1);
        // Between two numbers of 32 bits, and near where they end.
        let halves = edges(32).into_iter().flat_map(|a| {
            let of = f64::from(f32::from_bits(a as u32)).to_bits();
            [of, of ^ 1 << 28, of ^ 1 << 28 ^ 1, (of ^ 1 << 28).wrapping_sub(1)].map(u128::from)
        });
        for b in edges(64).into_iter().chain(more).chain(halves) {
            let want = f64::from_bits(b as u64) as f32;
            let want = if want.is_nan() { 0x7fc0_0000 } else { want.to_bits() };
            assert_eq!(at(narrow, 0, b), want.into(), "{b:#x}");
        }
        for (a, _) in edges(32).into_iter().map(|a| (a, 0)).chain(some_pairs(32, 2000)) {
            let want = f64::from(f32::from_bits(a as u32));
            let want = if want.is_nan() { 0x7ff8 << 48 } else { want.to_bits() };
            assert_eq!(at(wide, a, 0), want.into(), "{a:#x}");
        }
    });
}

/// What a program that computes with measurements relies on.
#[test]
fn bounds_of_sums_and_products_are_proved_and_wrong_ones_are_not() {
    smt::with_fresh(|| {
        let (x, y) = (smt::var(32), smt::var(32));
        let of = |x: f32| word(x.to_bits().into(), 32);
        let within = |x, a: f32, b: f32| smt::and(float::le(of(a), x), float::le(x, of(b)));
        let both = smt::and(within(x, -1.0, 1.0), within(y, 0.0, 100.0));
        assert!(smt::prove_implies(both, within(float::add(x, y), -1.0, 101.0)).is_proved());
        assert!(!smt::prove_implies(both, within(float::add(x, y), -1.0, 100.0)).is_proved());
        assert!(smt::prove_implies(both, within(float::mul(x, y), -100.0, 100.0)).is_proved());
        assert!(!smt::prove_implies(both, within(float::mul(x, y), 0.0, 100.0)).is_proved());
        let turn = float::rem(x, of(360.0));
        let some = float::is_finite(x);
        assert!(smt::prove_implies(some, float::lt(float::abs(turn), of(360.0))).is_proved());
        assert!(!smt::prove_implies(some, within(turn, 0.0, 360.0)).is_proved());
        let sums = [float::add(x, y), float::add(y, x)];
        assert!(smt::prove_implies(both, float::eq(sums[0], sums[1])).is_proved());
        assert!(!smt::prove(float::eq(x, x)).is_proved(), "NaN is not itself");
        assert!(
            !smt::prove_implies(smt::not(float::is_nan(x)), float::lt(x, float::add(x, of(1.0))))
                .is_proved()
        );
    });
}
