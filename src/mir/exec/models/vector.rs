//! The vectors of x86-64: `core::arch::x86_64::_mm_add_epi8` and the like.
//!
//! An `__m128i` is its 128 bits, with the first byte in the lowest of them, as it is in memory.
//! What each function does is taken from the documentation of the instruction that it is named
//! after. Only SSE2 is here, which every x86-64 machine has. That a machine has any other is
//! for the program to find out, and what happens on one that has not is undefined.

use crate::mir::exec::machine::Machine;
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::state::State;
use crate::mir::exec::value::Value;
use crate::mir::parse::path::std_path;
use crate::mir::parse::{Int, Ty};
use crate::smt::{self, Pred, Var};

/// How many bits there are in a vector.
const WIDTH: u8 = 128;

/// Whether a printed path is that of a function of a vector.
pub(crate) fn is_vector_function(c: &StdCall<'_>) -> bool {
    is_module_of_vectors(&c.path.qualifier) && c.method().starts_with("_mm_")
}

/// Whether something in this module is for the vectors of x86. A name that is the only one
/// can be printed without a module.
pub(crate) fn is_module_of_vectors(module: &str) -> bool {
    let of = |m: &str| {
        let m = m.strip_prefix("arch::").or(m.strip_prefix("core_arch::"));
        m.is_some_and(|m| m.starts_with("x86"))
    };
    module.is_empty() || std_path(module).is_some_and(of)
}

/// The parts of a vector, of so many bits each and the lowest first.
fn lanes(x: Var, width: u8) -> Vec<Var> {
    (0..u32::from(smt::bits(x) / width))
        .map(|k| smt::truncate(smt::lshr(x, k * u32::from(width)), width))
        .collect()
}

/// The vector with these parts.
fn joined(parts: impl IntoIterator<Item = Var>) -> Var {
    let mut at = 0;
    parts.into_iter().fold(smt::word(0, WIDTH), |all, part| {
        let here = smt::shl(smt::truncate(part, WIDTH), at);
        at += u32::from(smt::bits(part));
        smt::bor(all, here)
    })
}

/// Do the same with the parts of two vectors.
fn each(a: Var, b: Var, width: u8, f: impl Fn(Var, Var) -> Var) -> Var {
    joined(lanes(a, width).into_iter().zip(lanes(b, width)).map(|(a, b)| f(a, b)))
}

/// All ones where something holds, and zero where it does not.
fn mask(p: Pred, width: u8) -> Var {
    smt::ite(p, smt::all_ones(width), smt::word(0, width))
}

/// The nearest number that there is in a narrower type.
fn squeezed(x: Var, to: Int) -> Var {
    let (from, narrow) = (smt::bits(x), to.width());
    let word = |v: i128| smt::word(v as u128 & (u128::MAX >> (128 - from)), from);
    let (least, most) = match to.is_signed() {
        true => (word(-(1 << (narrow - 1))), word((1 << (narrow - 1)) - 1)),
        false => (word(0), word((1 << narrow) - 1)),
    };
    let x = smt::ite(smt::slt(x, least), least, smt::ite(smt::slt(most, x), most, x));
    smt::truncate(x, narrow)
}

/// The number of an `_epi8` or `_epu16`, and whether it has a sign.
fn lane_of(name: &str) -> Option<(&str, u8, bool)> {
    let (op, lane) = name.rsplit_once('_')?;
    let (width, signed) = match lane.strip_prefix("epi") {
        Some(width) => (width, true),
        None => (lane.strip_prefix("epu")?, false),
    };
    Some((op, width.trim_end_matches('x').parse().ok()?, signed))
}

impl Machine<'_, '_> {
    /// `None` for one that is not modelled.
    pub(super) fn vector_function(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        if !is_vector_function(c) {
            return None;
        }
        let name = c.method().strip_prefix("_mm_")?;
        if let Some(done) = self.vector_in_memory(&mut st, c, name) {
            return Some(done.map(|v| vec![(st, v)]));
        }
        let args: Option<Vec<Var>> = c.call.args.iter().map(|v| self.cx.force(v).word()).collect();
        let args = args?;
        let fixed = || match c.path.generics.as_slice() {
            [Ty::Other(n)] => n.parse::<u32>().ok(),
            _ => None,
        };
        let made = match (name, args.as_slice()) {
            ("movemask_epi8", [a]) => {
                let top = (0..16).map(|k| smt::truncate(smt::lshr(*a, 8 * k + 7), 1));
                smt::truncate(joined(top), 32)
            }
            ("cvtsi128_si32", [a]) => smt::truncate(*a, 32),
            ("cvtsi128_si64" | "cvtsi128_si64x", [a]) => smt::truncate(*a, 64),
            ("extract_epi16", [a]) => smt::truncate(*lanes(*a, 16).get(fixed()? as usize)?, 32),
            (_, args) => vector(name, args, &fixed)?,
        };
        let int = Int::of(&self.cx.layouts.bare(&c.call.ret))?;
        (int.width() == smt::bits(made)).then(|| Ok(vec![(st, Value::Word(made, int))]))
    }

    /// Those that read a vector out of memory, or write one.
    fn vector_in_memory(
        &mut self,
        st: &mut State,
        c: &StdCall<'_>,
        name: &str,
    ) -> Option<Result<Value, String>> {
        let (all, low) = (Int::U128.ty(), Int::U64.ty());
        let mut at = self.as_pointer(st, &c.arg(0));
        if matches!(name, "loadl_epi64" | "storel_epi64") {
            at = at.map(|at| self.cast_pointer(st, &at, Some(&all), &low));
        }
        let at = match name {
            "loadu_si128" | "load_si128" | "loadl_epi64" | "storeu_si128" | "store_si128"
            | "storel_epi64" => at,
            _ => return None,
        };
        let Some(at) = at else {
            return Some(Err(c.refuse("of a pointer that is not known")));
        };
        if matches!(name, "load_si128" | "store_si128") {
            self.aligned(st, &at, &all);
        }
        let there = |v: Var| Value::Word(v, Int::U128);
        let done = match name {
            "loadl_epi64" => match self.read_through(st, &at, &low) {
                Value::Word(x, _) => there(smt::truncate(x, WIDTH)),
                v => v,
            },
            "loadu_si128" | "load_si128" => self.read_through(st, &at, &all),
            _ => {
                let Value::Word(x, _) = self.cx.force(&c.arg(1)) else { return None };
                let written = match name {
                    "storel_epi64" => {
                        let half = Value::Word(smt::truncate(x, 64), Int::U64);
                        self.write_through(st, &at, &low, half)
                    }
                    _ => self.write_through(st, &at, &all, there(x)),
                };
                return Some(written.map(|()| Value::unit()));
            }
        };
        Some(Ok(done))
    }
}

/// What a function makes of vectors and numbers. `fixed` is the number that is given as a
/// const parameter.
fn vector(name: &str, args: &[Var], fixed: &dyn Fn() -> Option<u32>) -> Option<Var> {
    let zero = |width| smt::word(0, width);
    Some(match (name, args) {
        ("setzero_si128", []) => zero(WIDTH),
        ("and_si128", [a, b]) => smt::band(*a, *b),
        ("or_si128", [a, b]) => smt::bor(*a, *b),
        ("xor_si128", [a, b]) => smt::bxor(*a, *b),
        ("andnot_si128", [a, b]) => smt::band(smt::bxor(*a, smt::all_ones(WIDTH)), *b),
        ("cvtsi32_si128" | "cvtsi64_si128" | "cvtsi64x_si128", [a]) => smt::truncate(*a, WIDTH),
        ("move_epi64", [a]) => smt::truncate(smt::truncate(*a, 64), WIDTH),
        // By so many bytes.
        ("slli_si128" | "bslli_si128", [a]) => match fixed()? {
            n @ 0..16 => smt::shl(*a, n * 8),
            _ => zero(WIDTH),
        },
        ("srli_si128" | "bsrli_si128", [a]) => match fixed()? {
            n @ 0..16 => smt::lshr(*a, n * 8),
            _ => zero(WIDTH),
        },
        ("shuffle_epi32", [a]) => {
            let (all, by) = (lanes(*a, 32), fixed()?);
            joined((0..4).map(|k| all[(by >> (2 * k) & 3) as usize]))
        }
        ("shufflelo_epi16" | "shufflehi_epi16", [a]) => {
            let (mut all, by) = (lanes(*a, 16), fixed()?);
            let first = if name == "shufflelo_epi16" { 0 } else { 4 };
            let of = all[first..first + 4].to_vec();
            for k in 0..4 {
                all[first + k] = of[(by >> (2 * k) & 3) as usize];
            }
            joined(all)
        }
        ("insert_epi16", [a, x]) => {
            let mut all = lanes(*a, 16);
            *all.get_mut(fixed()? as usize)? = smt::truncate(*x, 16);
            joined(all)
        }
        _ => {
            let (op, width, signed) = lane_of(name)?;
            in_lanes(op, width, signed, args, fixed)?
        }
    })
}

/// The functions that do something with each part of the vectors.
fn in_lanes(
    op: &str,
    width: u8,
    signed: bool,
    args: &[Var],
    fixed: &dyn Fn() -> Option<u32>,
) -> Option<Var> {
    if !matches!(width, 8 | 16 | 32 | 64) {
        return None;
    }
    let is_narrow = width <= 16;
    let less = if signed { smt::slt } else { smt::ult };
    let int = |width: u8, signed: bool| match width {
        8 => Int::U8.with_sign(signed),
        16 => Int::U16.with_sign(signed),
        _ => Int::U32.with_sign(signed),
    };
    let wide = |x: Var| match signed {
        true => smt::sign_extend(x, width * 2),
        false => smt::truncate(x, width * 2),
    };
    // Every one is given, with the highest first.
    if op == "set" || op == "setr" {
        if args.len() != usize::from(WIDTH / width) || args.iter().any(|x| smt::bits(*x) != width) {
            return None;
        }
        let up = args.iter().copied();
        return Some(if op == "set" { joined(up.rev()) } else { joined(up) });
    }
    Some(match (op, args) {
        ("set1", [x]) if smt::bits(*x) == width => {
            joined(std::iter::repeat_n(*x, (WIDTH / width).into()))
        }
        ("add", [a, b]) if signed => each(*a, *b, width, smt::add),
        ("sub", [a, b]) if signed => each(*a, *b, width, smt::sub),
        ("adds" | "subs", [a, b]) if is_narrow => {
            let of = if op == "adds" { smt::add } else { smt::sub };
            // With a sign the difference of two that have none is seen to be below zero.
            each(*a, *b, width, |a, b| squeezed(of(wide(a), wide(b)), int(width, signed)))
        }
        ("cmpeq", [a, b]) if signed && width < 64 => {
            each(*a, *b, width, |a, b| mask(smt::eq(a, b), width))
        }
        ("cmpgt", [a, b]) if signed && width < 64 => {
            each(*a, *b, width, |a, b| mask(smt::slt(b, a), width))
        }
        ("cmplt", [a, b]) if signed && width < 64 => {
            each(*a, *b, width, |a, b| mask(smt::slt(a, b), width))
        }
        ("min", [a, b]) if (width, signed) == (8, false) || (width, signed) == (16, true) => {
            each(*a, *b, width, |a, b| smt::ite(less(b, a), b, a))
        }
        ("max", [a, b]) if (width, signed) == (8, false) || (width, signed) == (16, true) => {
            each(*a, *b, width, |a, b| smt::ite(less(a, b), b, a))
        }
        ("avg", [a, b]) if is_narrow && !signed => each(*a, *b, width, |a, b| {
            let all = smt::add(smt::add(wide(a), wide(b)), smt::word(1, width * 2));
            smt::truncate(smt::lshr(all, 1), width)
        }),
        ("mullo", [a, b]) if (width, signed) == (16, true) => each(*a, *b, 16, smt::mul),
        ("mulhi", [a, b]) if width == 16 => {
            each(*a, *b, 16, |a, b| smt::truncate(smt::lshr(smt::mul(wide(a), wide(b)), 16), 16))
        }
        ("mul", [a, b]) if (width, signed) == (32, false) => each(*a, *b, 64, |a, b| {
            let low = |x: Var| smt::truncate(smt::truncate(x, 32), 64);
            smt::mul(low(a), low(b))
        }),
        ("madd", [a, b]) if (width, signed) == (16, true) => {
            let all = lanes(*a, 16).into_iter().zip(lanes(*b, 16));
            let all: Vec<Var> = all.map(|(a, b)| smt::mul(wide(a), wide(b))).collect();
            joined(all.chunks(2).map(|two| smt::add(two[0], two[1])))
        }
        ("sad", [a, b]) if (width, signed) == (8, false) => {
            let all = lanes(*a, 8).into_iter().zip(lanes(*b, 8));
            let far = |(a, b): (Var, Var)| {
                let far = smt::ite(smt::ult(a, b), smt::sub(b, a), smt::sub(a, b));
                smt::truncate(far, 64)
            };
            let all: Vec<Var> = all.map(far).collect();
            joined(
                all.chunks(8)
                    .map(|half| half.iter().fold(smt::word(0, 64), |s, x| smt::add(s, *x))),
            )
        }
        ("slli" | "srli" | "srai", [a]) if signed && width > 8 => {
            let (n, most) = (fixed()?, u32::from(width));
            let one = |x: Var| match op {
                "srai" => smt::ashr(x, n.min(most - 1)),
                _ if n >= most => smt::word(0, width),
                "slli" => smt::shl(x, n),
                _ => smt::lshr(x, n),
            };
            if op == "srai" && width == 64 {
                return None;
            }
            joined(lanes(*a, width).into_iter().map(one))
        }
        ("unpacklo" | "unpackhi", [a, b]) if signed => {
            let (a, b) = (lanes(*a, width), lanes(*b, width));
            let half = a.len() / 2;
            let from = if op == "unpacklo" { 0 } else { half };
            joined((from..from + half).flat_map(|k| [a[k], b[k]]))
        }
        ("packs" | "packus", [a, b]) if signed && (width == 16 || (width, op) == (32, "packs")) => {
            let to = int(width / 2, op == "packs");
            let all = lanes(*a, width).into_iter().chain(lanes(*b, width));
            joined(all.map(|x| squeezed(x, to)))
        }
        _ => return None,
    })
}
