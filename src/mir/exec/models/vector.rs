//! The vectors of x86-64: `core::arch::x86_64::_mm_add_epi8` and the like.
//!
//! An `__m128i` is its 128 bits, with the first byte in the lowest of them, as it is in memory,
//! and an `__m256i` is two of them. What each function does is taken from the documentation of the
//! instruction that it is named after. Every x86-64 machine has SSE2. What is newer is for the
//! program to find out, and undefined on a machine that has it not.

use crate::mir::exec::layout::Shape;
use crate::mir::exec::machine::Machine;
use crate::mir::exec::models::{Model, StdCall};
use crate::mir::exec::pointer::Moved;
use crate::mir::exec::rvalue::usize_word;
use crate::mir::exec::state::State;
use crate::mir::exec::symbols::Show;
use crate::mir::exec::value::{Index, Value};
use crate::mir::parse::path::std_path;
use crate::mir::parse::{Int, Ty};
use crate::smt::{self, Pred, Var};

/// How many bits there are in a vector.
const WIDTH: u8 = 128;

/// The functions of 128 bits that every x86-64 machine has.
const OLD: [&str; 109] = [
    "add_epi16",
    "add_epi32",
    "add_epi64",
    "add_epi8",
    "adds_epi16",
    "adds_epi8",
    "adds_epu16",
    "adds_epu8",
    "and_pd",
    "and_ps",
    "and_si128",
    "andnot_pd",
    "andnot_ps",
    "andnot_si128",
    "avg_epu16",
    "avg_epu8",
    "bslli_si128",
    "bsrli_si128",
    "castpd_si128",
    "castps_si128",
    "castsi128_pd",
    "castsi128_ps",
    "cmpeq_epi16",
    "cmpeq_epi32",
    "cmpeq_epi8",
    "cmpgt_epi16",
    "cmpgt_epi32",
    "cmpgt_epi8",
    "cmplt_epi16",
    "cmplt_epi32",
    "cmplt_epi8",
    "cvtsi128_si32",
    "cvtsi128_si64",
    "cvtsi128_si64x",
    "cvtsi32_si128",
    "cvtsi64_si128",
    "cvtsi64x_si128",
    "extract_epi16",
    "insert_epi16",
    "load_si128",
    "loadl_epi64",
    "loadu_si128",
    "madd_epi16",
    "max_epi16",
    "max_epu8",
    "min_epi16",
    "min_epu8",
    "move_epi64",
    "movemask_epi8",
    "mul_epu32",
    "mulhi_epi16",
    "mulhi_epu16",
    "mullo_epi16",
    "or_pd",
    "or_ps",
    "or_si128",
    "packs_epi16",
    "packs_epi32",
    "packus_epi16",
    "sad_epu8",
    "set1_epi16",
    "set1_epi32",
    "set1_epi64x",
    "set1_epi8",
    "set_epi16",
    "set_epi32",
    "set_epi64x",
    "set_epi8",
    "setr_epi16",
    "setr_epi32",
    "setr_epi8",
    "setzero_pd",
    "setzero_ps",
    "setzero_si128",
    "shuffle_epi32",
    "shufflehi_epi16",
    "shufflelo_epi16",
    "slli_epi16",
    "slli_epi32",
    "slli_epi64",
    "slli_si128",
    "srai_epi16",
    "srai_epi32",
    "srli_epi16",
    "srli_epi32",
    "srli_epi64",
    "srli_si128",
    "store_si128",
    "storel_epi64",
    "storeu_si128",
    "sub_epi16",
    "sub_epi32",
    "sub_epi64",
    "sub_epi8",
    "subs_epi16",
    "subs_epi8",
    "subs_epu16",
    "subs_epu8",
    "unpackhi_epi16",
    "unpackhi_epi32",
    "unpackhi_epi64",
    "unpackhi_epi8",
    "unpacklo_epi16",
    "unpacklo_epi32",
    "unpacklo_epi64",
    "unpacklo_epi8",
    "xor_pd",
    "xor_ps",
    "xor_si128",
];

/// The functions of 128 bits that not every machine has, by what it has to have.
const NEWER: [(&str, &[&str]); 6] = [
    ("sse3", &["lddqu_si128"]),
    (
        "ssse3",
        &[
            "abs_epi8",
            "abs_epi16",
            "abs_epi32",
            "alignr_epi8",
            "hadd_epi16",
            "hadd_epi32",
            "maddubs_epi16",
            "mulhrs_epi16",
            "shuffle_epi8",
        ],
    ),
    (
        "sse4.1",
        &[
            "blend_epi16",
            "blendv_epi8",
            "cmpeq_epi64",
            "cvtepi16_epi32",
            "cvtepi16_epi64",
            "cvtepi32_epi64",
            "cvtepi8_epi16",
            "cvtepi8_epi32",
            "cvtepi8_epi64",
            "cvtepu16_epi32",
            "cvtepu16_epi64",
            "cvtepu32_epi64",
            "cvtepu8_epi16",
            "cvtepu8_epi32",
            "cvtepu8_epi64",
            "extract_epi32",
            "extract_epi64",
            "extract_epi8",
            "insert_epi32",
            "insert_epi64",
            "insert_epi8",
            "max_epi32",
            "max_epi8",
            "max_epu16",
            "max_epu32",
            "min_epi32",
            "min_epi8",
            "min_epu16",
            "min_epu32",
            "mul_epi32",
            "mullo_epi32",
            "packus_epi32",
            "test_all_ones",
            "test_all_zeros",
            "testc_si128",
            "testz_si128",
        ],
    ),
    ("sse4.2", &["cmpgt_epi64"]),
    ("pclmulqdq", &["clmulepi64_si128"]),
    (
        "avx2",
        &[
            "blend_epi32",
            "broadcastb_epi8",
            "broadcastd_epi32",
            "broadcastq_epi64",
            "broadcastw_epi16",
        ],
    ),
];

/// The functions of 256 bits that a machine with AVX has. Every other one is of AVX2.
const OF_AVX: [&str; 37] = [
    "and_pd",
    "and_ps",
    "andnot_pd",
    "andnot_ps",
    "castpd_si256",
    "castps_si256",
    "castsi128_si256",
    "castsi256_pd",
    "castsi256_ps",
    "castsi256_si128",
    "extract_epi32",
    "extract_epi64",
    "extractf128_si256",
    "insert_epi16",
    "insert_epi32",
    "insert_epi64",
    "insert_epi8",
    "insertf128_si256",
    "lddqu_si256",
    "load_si256",
    "loadu_si256",
    "or_pd",
    "or_ps",
    "set1_epi16",
    "set1_epi32",
    "set1_epi64x",
    "set1_epi8",
    "setzero_pd",
    "setzero_ps",
    "setzero_si256",
    "store_si256",
    "storeu_si256",
    "testc_si256",
    "testz_si256",
    "xor_pd",
    "xor_ps",
    "zextsi128_si256",
];

/// Whether a printed path is that of a function of a vector.
pub(crate) fn is_vector_function(c: &StdCall<'_>) -> bool {
    let is = c.method().starts_with("_mm_") || c.method().starts_with("_mm256_");
    is && is_module_of_vectors(&c.path.qualifier)
}

/// What a machine has to have for a function that is modelled, if it is not in all of them.
/// `None` for one that is not.
fn need_of(name: &str, is_wide: bool) -> Option<Option<&'static str>> {
    if is_wide {
        // `_mm256_set_epi8`, `_mm256_setr_epi32`
        let is_old =
            OF_AVX.contains(&name) || name.starts_with("set_") || name.starts_with("setr_");
        return Some(Some(if is_old { "avx" } else { "avx2" }));
    }
    let newer = NEWER.iter().find(|(_, all)| all.contains(&name)).map(|(feature, _)| *feature);
    (newer.is_some() || OLD.contains(&name)).then_some(newer)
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
    // What is no term any more, since there were too many, has one bit. Nothing is said of it, or
    // of its parts.
    let all = if smt::bits(x) < width { WIDTH } else { smt::bits(x) };
    (0..u32::from(all / width))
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

/// The part of a vector that a number says, which is as small as there are parts.
fn chosen(parts: &[Var], by: Var) -> Var {
    let mut all = parts.to_vec();
    let mut bit = 0;
    while all.len() > 1 {
        let odd = smt::eq_const(smt::truncate(smt::lshr(by, bit), 1), 1);
        all = all.chunks(2).map(|two| smt::ite(odd, two[1], two[0])).collect();
        bit += 1;
    }
    all[0]
}

/// The product of two numbers of 64 bits whose bits are added without a carry.
fn carryless(a: Var, b: Var) -> Var {
    let a = smt::truncate(a, WIDTH);
    (0..64).fold(smt::word(0, WIDTH), |sum, k| {
        let is = smt::eq_const(smt::truncate(smt::lshr(b, k), 1), 1);
        smt::bxor(sum, smt::ite(is, smt::shl(a, k), smt::word(0, WIDTH)))
    })
}

/// 1 where something holds, as those answer that ask about a whole vector.
fn answer(p: Pred) -> Var {
    smt::ite(p, smt::word(1, 32), smt::word(0, 32))
}

/// Whether no bit is in all of some vectors.
fn is_zero(all: impl IntoIterator<Item = Var>) -> Pred {
    all.into_iter().fold(smt::truth(true), |is, x| smt::and(is, smt::eq_const(x, 0)))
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
    let (width, signed) = width_of(lane)?;
    Some((op, width, signed))
}

/// The width of what `epi8` or `epu16` stands for, and whether it has a sign.
fn width_of(lane: &str) -> Option<(u8, bool)> {
    let (width, signed) = match lane.strip_prefix("epi") {
        Some(width) => (width, true),
        None => (lane.strip_prefix("epu")?, false),
    };
    Some((width.trim_end_matches('x').parse().ok()?, signed))
}

/// What `cvtepu8_epi16` makes of what: the width before and whether it has a sign, and the one
/// after.
fn widened(name: &str) -> Option<(u8, bool, u8)> {
    let (from, to) = name.strip_prefix("cvt")?.split_once('_')?;
    let (from, signed) = width_of(from)?;
    Some((from, signed, width_of(to)?.0))
}

impl Machine<'_, '_> {
    /// `None` for one that is not modelled.
    pub(super) fn vector_function(&mut self, mut st: State, c: &StdCall<'_>) -> Model {
        if !is_vector_function(c) {
            return None;
        }
        let wide = c.method().strip_prefix("_mm256_");
        let name = wide.or_else(|| c.method().strip_prefix("_mm_"))?;
        let need = need_of(name, wide.is_some())?;
        let done = match self.vector_in_memory(&mut st, c, name) {
            Some(done) => done,
            None => Ok(self.vector_of(c, name, wide.is_some())?),
        };
        if let Some(need) = need {
            self.runs_on(&st, need);
        }
        Some(done.map(|v| vec![(st, v)]))
    }

    /// Those that make something of vectors and numbers.
    fn vector_of(&mut self, c: &StdCall<'_>, name: &str, is_wide: bool) -> Option<Value> {
        let args: Vec<Vec<Var>> =
            c.call.args.iter().map(|v| self.halves(v)).collect::<Option<_>>()?;
        let fixed = || match c.path.generics.as_slice() {
            [Ty::Other(n)] => n.parse::<u32>().ok(),
            _ => None,
        };
        let made = match (is_wide, name, args.as_slice()) {
            // What is in the upper half is not said.
            (true, "castsi128_si256", [a]) => {
                vec![a[0], self.cx.var(WIDTH, "", Show::Int(Int::U128))]
            }
            (true, _, args) => wide_vector(name, args, &fixed)?,
            (false, _, args) => {
                let one = |v: &Vec<Var>| (v.len() == 1).then(|| v[0]);
                vec![vector(name, &args.iter().map(one).collect::<Option<Vec<_>>>()?, &fixed)?]
            }
        };
        self.whole(&c.call.ret, &made)
    }

    /// A number, or the halves of a vector of 256 bits with the lower first.
    fn halves(&self, v: &Value) -> Option<Vec<Var>> {
        match self.cx.force(v) {
            Value::Record(def, fields) if def.is_wide_vector() => {
                let Value::Seq(s) = self.cx.force(&fields[0]) else { return None };
                let half = |k| self.cx.force(&self.cx.element(&s, Index::At(k))).word();
                Some(vec![half(0)?, half(1)?])
            }
            v => Some(vec![v.word()?]),
        }
    }

    /// The value of a type that is made of these.
    fn whole(&self, ty: &Ty, parts: &[Var]) -> Option<Value> {
        if let (Shape::Record(def), [_, _]) = (self.cx.layouts.shape(ty), parts) {
            let is = def.is_wide_vector() && parts.iter().all(|x| smt::bits(*x) == WIDTH);
            let halves = parts.iter().map(|x| Value::Word(*x, Int::U128)).collect();
            return is.then(|| Value::Record(def, vec![Value::array(Int::U128.ty(), halves)]));
        }
        let (int, [x]) = (Int::of(&self.cx.layouts.bare(ty))?, parts) else { return None };
        (int.width() == smt::bits(*x)).then_some(Value::Word(*x, int))
    }

    /// Those that read a vector out of memory, or write one.
    fn vector_in_memory(
        &mut self,
        st: &mut State,
        c: &StdCall<'_>,
        name: &str,
    ) -> Option<Result<Value, String>> {
        let (op, of) = name.rsplit_once('_')?;
        // What the whole of it is, and what it is read and written in parts of.
        let (all, part) = match of {
            "si128" => (Int::U128.ty(), Int::U128),
            "si256" => (Ty::Other("std::arch::x86_64::__m256i".into()), Int::U128),
            "epi64" if matches!(op, "loadl" | "storel") => (Int::U128.ty(), Int::U64),
            _ => return None,
        };
        if !matches!(op, "loadu" | "load" | "lddqu" | "loadl" | "storeu" | "store" | "storel") {
            return None;
        }
        let Some(at) = self.as_pointer(st, &c.arg(0)) else {
            return Some(Err(c.refuse("of a pointer that is not known")));
        };
        if matches!(op, "load" | "store") {
            self.aligned(st, &at, &all);
        }
        let mut each = vec![self.cast_pointer(st, &at, Some(&all), &part.ty())];
        if of == "si256" {
            let on = Moved { back: false, signed: false, wrapping: false };
            match self.moved_by(st, &each[0], usize_word(1), on, Some(16)) {
                Ok(next) => each.push(next),
                Err(why) => return Some(Err(why)),
            }
        }
        if op.starts_with('l') {
            let read = |at| self.read_through(st, at, &part.ty()).word();
            let read: Option<Vec<Var>> = each.iter().map(read).collect();
            let whole = |x: &Var| smt::truncate(*x, WIDTH);
            let made = read.map(|all| all.iter().map(whole).collect::<Vec<_>>());
            let made = made.and_then(|parts| self.whole(&c.call.ret, &parts));
            return Some(Ok(made.unwrap_or(Value::Unknown)));
        }
        let halves = self.halves(&c.arg(1))?;
        for (at, x) in each.iter().zip(halves) {
            let x = Value::Word(smt::truncate(x, part.width()), part);
            if let Err(why) = self.write_through(st, at, &part.ty(), x) {
                return Some(Err(why));
            }
        }
        Some(Ok(Value::unit()))
    }
}

/// The same as [`vector`] for one of 256 bits, whose halves are vectors that most of these do
/// the same with, one beside the other.
fn wide_vector(name: &str, args: &[Vec<Var>], fixed: &dyn Fn() -> Option<u32>) -> Option<Vec<Var>> {
    let numbers = || args.iter().map(|x| (x.len() == 1).then(|| x[0])).collect::<Option<Vec<_>>>();
    let both = |f: &dyn Fn(Var, Var) -> Var, a: &[Var], b: &[Var]| [f(a[0], b[0]), f(a[1], b[1])];
    let parts = |x: &[Var], width: u8| -> Vec<Var> {
        x.iter().flat_map(|half| lanes(*half, width)).collect()
    };
    let halves = |all: Vec<Var>| -> Vec<Var> {
        let half = all.len() / 2;
        vec![joined(all[..half].iter().copied()), joined(all[half..].iter().copied())]
    };
    let two = |k: usize| args.get(k).filter(|x| x.len() == 2);
    Some(match (name, args) {
        ("castsi256_si128", [a]) => vec![a[0]],
        ("zextsi128_si256", [a]) => vec![a[0], smt::word(0, WIDTH)],
        ("castsi256_pd" | "castpd_si256" | "castsi256_ps" | "castps_si256", [a]) => a.clone(),
        ("broadcastsi128_si256", [a]) => vec![a[0], a[0]],
        ("extracti128_si256" | "extractf128_si256", [_]) => vec![*two(0)?.get(fixed()? as usize)?],
        ("inserti128_si256" | "insertf128_si256", [_, b]) => {
            let mut all = two(0)?.clone();
            *all.get_mut(fixed()? as usize)? = b[0];
            all
        }
        ("movemask_epi8", [_]) => {
            let [low, high] = two(0)?[..] else { return None };
            let mask = |x| vector("movemask_epi8", &[x], fixed);
            vec![smt::bor(mask(low)?, smt::shl(mask(high)?, 16))]
        }
        ("testz_si256", [_, _]) => vec![answer(is_zero(both(&smt::band, two(0)?, two(1)?)))],
        ("testc_si256", [_, _]) => {
            let less = |a, b| smt::band(smt::bxor(a, smt::all_ones(WIDTH)), b);
            vec![answer(is_zero(both(&less, two(0)?, two(1)?)))]
        }
        ("permute2x128_si256", [_, _]) => {
            let (from, by) = ([two(0)?.clone(), two(1)?.clone()].concat(), fixed()?);
            let one = |by: u32| match by & 8 {
                0 => from[(by & 3) as usize],
                _ => smt::word(0, WIDTH),
            };
            vec![one(by), one(by >> 4)]
        }
        ("permute4x64_epi64", [_]) => {
            let (from, by) = (parts(two(0)?, 64), fixed()?);
            halves((0..4).map(|k| from[(by >> (2 * k) & 3) as usize]).collect())
        }
        ("permutevar8x32_epi32", [_, _]) => {
            let from = parts(two(0)?, 32);
            halves(parts(two(1)?, 32).into_iter().map(|by| chosen(&from, by)).collect())
        }
        _ if name.starts_with("set_") || name.starts_with("setr_") => {
            let (mut all, (op, width, true)) = (numbers()?, lane_of(name)?) else { return None };
            let is = all.len() == 256 / usize::from(width);
            if !is || all.iter().any(|x| smt::bits(*x) != width) {
                return None;
            }
            if op == "set" {
                all.reverse();
            }
            halves(all)
        }
        _ if name.starts_with("cvtep") => {
            // Each half is made of half of the parts, or of fewer.
            let [a] = numbers()?[..] else { return None };
            let (from, _, to) = widened(name)?;
            let low = u32::from(from) * (128 / u32::from(to));
            vec![vector(name, &[a], fixed)?, vector(name, &[smt::lshr(a, low)], fixed)?]
        }
        _ if name.starts_with("broadcast") => {
            let [a] = numbers()?[..] else { return None };
            let half = vector(name, &[a], fixed)?;
            vec![half, half]
        }
        _ if name.starts_with("extract_") => {
            let (_, width, _) = lane_of(name)?;
            let part = *parts(two(0)?, width).get(fixed()? as usize)?;
            vec![smt::truncate(part, width.max(32))]
        }
        ("insert_epi8" | "insert_epi16" | "insert_epi32" | "insert_epi64", [_, x]) => {
            let (_, width, _) = lane_of(name)?;
            let mut all = parts(two(0)?, width);
            *all.get_mut(fixed()? as usize)? = smt::truncate(x[0], width);
            halves(all)
        }
        ("blend_epi32", [_, _]) => {
            let by = fixed()?;
            let half = |k: usize| {
                let fixed = || Some(by >> (4 * k) & 15);
                vector("blend_epi32", &[two(0)?[k], two(1)?[k]], &fixed)
            };
            vec![half(0)?, half(1)?]
        }
        _ => {
            let half = |k: usize| {
                let args: Vec<Var> = args.iter().map(|x| x[k.min(x.len() - 1)]).collect();
                vector(&name.replace("si256", "si128"), &args, fixed)
            };
            vec![half(0)?, half(1)?]
        }
    })
}

/// What a function makes of vectors and numbers. `fixed` is the number that is given as a
/// const parameter.
fn vector(name: &str, args: &[Var], fixed: &dyn Fn() -> Option<u32>) -> Option<Var> {
    let zero = |width| smt::word(0, width);
    Some(match (name, args) {
        ("movemask_epi8", [a]) => {
            let top = (0..16).map(|k| smt::truncate(smt::lshr(*a, 8 * k + 7), 1));
            smt::truncate(joined(top), 32)
        }
        ("cvtsi128_si32", [a]) => smt::truncate(*a, 32),
        ("cvtsi128_si64" | "cvtsi128_si64x", [a]) => smt::truncate(*a, 64),
        ("extract_epi8" | "extract_epi16" | "extract_epi32" | "extract_epi64", [a]) => {
            let (_, width, _) = lane_of(name)?;
            smt::truncate(*lanes(*a, width).get(fixed()? as usize)?, width.max(32))
        }
        ("setzero_si128" | "setzero_pd" | "setzero_ps", []) => zero(WIDTH),
        ("and_si128" | "and_pd" | "and_ps", [a, b]) => smt::band(*a, *b),
        ("or_si128" | "or_pd" | "or_ps", [a, b]) => smt::bor(*a, *b),
        ("xor_si128" | "xor_pd" | "xor_ps", [a, b]) => smt::bxor(*a, *b),
        ("andnot_si128" | "andnot_pd" | "andnot_ps", [a, b]) => {
            smt::band(smt::bxor(*a, smt::all_ones(WIDTH)), *b)
        }
        ("castsi128_pd" | "castpd_si128" | "castsi128_ps" | "castps_si128", [a]) => *a,
        ("testz_si128" | "test_all_zeros", [a, b]) => answer(is_zero([smt::band(*a, *b)])),
        ("testc_si128", [a, b]) => {
            answer(is_zero([smt::band(smt::bxor(*a, smt::all_ones(WIDTH)), *b)]))
        }
        ("test_all_ones", [a]) => answer(is_zero([smt::bxor(*a, smt::all_ones(WIDTH))])),
        ("clmulepi64_si128", [a, b]) => {
            let (a, b, by) = (lanes(*a, 64), lanes(*b, 64), fixed()?);
            carryless(a[(by & 1) as usize], b[(by >> 4 & 1) as usize])
        }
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
        ("insert_epi8" | "insert_epi16" | "insert_epi32" | "insert_epi64", [a, x]) => {
            let (_, width, _) = lane_of(name)?;
            let mut all = lanes(*a, width);
            *all.get_mut(fixed()? as usize)? = smt::truncate(*x, width);
            joined(all)
        }
        ("shuffle_epi8", [a, by]) => {
            let from = lanes(*a, 8);
            joined(lanes(*by, 8).into_iter().map(|by| {
                let is = smt::eq_const(smt::lshr(by, 7), 0);
                smt::ite(is, chosen(&from, by), zero(8))
            }))
        }
        ("blendv_epi8", [a, b, by]) => {
            let all = lanes(*a, 8).into_iter().zip(lanes(*b, 8)).zip(lanes(*by, 8));
            joined(all.map(|((a, b), by)| smt::ite(smt::eq_const(smt::lshr(by, 7), 0), a, b)))
        }
        ("blend_epi16" | "blend_epi32", [a, b]) => {
            let (_, width, _) = lane_of(name)?;
            let (all, by) = (lanes(*a, width).into_iter().zip(lanes(*b, width)), fixed()?);
            joined(all.enumerate().map(|(k, (a, b))| if by >> k & 1 == 0 { a } else { b }))
        }
        // The bytes of the first behind those of the second, from one of them on.
        ("alignr_epi8", [a, b]) => {
            let all = [lanes(*b, 8), lanes(*a, 8)].concat();
            let from = fixed()? as usize;
            joined((from..from + 16).map(|k| all.get(k).copied().unwrap_or(zero(8))))
        }
        ("maddubs_epi16", [a, b]) => {
            let all = lanes(*a, 8).into_iter().zip(lanes(*b, 8));
            let all: Vec<Var> =
                all.map(|(a, b)| smt::mul(smt::truncate(a, 32), smt::sign_extend(b, 32))).collect();
            let int = Int::U16.with_sign(true);
            joined(all.chunks(2).map(|two| squeezed(smt::add(two[0], two[1]), int)))
        }
        ("mulhrs_epi16", [a, b]) => each(*a, *b, 16, |a, b| {
            let all = smt::mul(smt::sign_extend(a, 32), smt::sign_extend(b, 32));
            let all = smt::add(smt::ashr(all, 14), smt::word(1, 32));
            smt::truncate(smt::lshr(all, 1), 16)
        }),
        ("hadd_epi16" | "hadd_epi32", [a, b]) => {
            let (_, width, _) = lane_of(name)?;
            let all = [lanes(*a, width), lanes(*b, width)].concat();
            joined(all.chunks(2).map(|two| smt::add(two[0], two[1])))
        }
        _ if name.starts_with("cvtep") => {
            let [a] = args else { return None };
            let (from, signed, to) = widened(name)?;
            let wide = |x| if signed { smt::sign_extend(x, to) } else { smt::truncate(x, to) };
            joined(lanes(*a, from).into_iter().take((WIDTH / to).into()).map(wide))
        }
        _ if name.starts_with("broadcast") => {
            let [a] = args else { return None };
            let (_, width, _) = lane_of(name)?;
            joined(std::iter::repeat_n(smt::truncate(*a, width), (WIDTH / width).into()))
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
        ("abs", [a]) if signed && width < 64 => {
            let zero = smt::word(0, width);
            let one = |x| smt::ite(smt::slt(x, zero), smt::sub(zero, x), x);
            joined(lanes(*a, width).into_iter().map(one))
        }
        ("add", [a, b]) if signed => each(*a, *b, width, smt::add),
        ("sub", [a, b]) if signed => each(*a, *b, width, smt::sub),
        ("adds" | "subs", [a, b]) if is_narrow => {
            let of = if op == "adds" { smt::add } else { smt::sub };
            // With a sign the difference of two that have none is seen to be below zero.
            each(*a, *b, width, |a, b| squeezed(of(wide(a), wide(b)), int(width, signed)))
        }
        ("cmpeq", [a, b]) if signed => each(*a, *b, width, |a, b| mask(smt::eq(a, b), width)),
        ("cmpgt", [a, b]) if signed => each(*a, *b, width, |a, b| mask(smt::slt(b, a), width)),
        ("cmplt", [a, b]) if signed && width < 64 => {
            each(*a, *b, width, |a, b| mask(smt::slt(a, b), width))
        }
        ("min", [a, b]) if width < 64 => each(*a, *b, width, |a, b| smt::ite(less(b, a), b, a)),
        ("max", [a, b]) if width < 64 => each(*a, *b, width, |a, b| smt::ite(less(a, b), b, a)),
        ("avg", [a, b]) if is_narrow && !signed => each(*a, *b, width, |a, b| {
            let all = smt::add(smt::add(wide(a), wide(b)), smt::word(1, width * 2));
            smt::truncate(smt::lshr(all, 1), width)
        }),
        ("mullo", [a, b]) if signed && matches!(width, 16 | 32) => each(*a, *b, width, smt::mul),
        ("mulhi", [a, b]) if width == 16 => {
            each(*a, *b, 16, |a, b| smt::truncate(smt::lshr(smt::mul(wide(a), wide(b)), 16), 16))
        }
        ("mul", [a, b]) if width == 32 => each(*a, *b, 64, |a, b| {
            let low = |x: Var| wide(smt::truncate(x, 32));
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
        ("packs" | "packus", [a, b]) if signed && matches!(width, 16 | 32) => {
            let to = int(width / 2, op == "packs");
            let all = lanes(*a, width).into_iter().chain(lanes(*b, width));
            joined(all.map(|x| squeezed(x, to)))
        }
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// With too many terms for the engine there are some that are none. That is said where one is
    /// asked about, and it is no reason to stop here.
    #[test]
    fn a_vector_that_is_no_term_has_parts() {
        let none = smt::with_fresh(|| smt::var(WIDTH));
        smt::with_fresh(|| {
            for width in [8, 16, 32, 64] {
                assert_eq!(lanes(none, width).len(), usize::from(WIDTH / width));
            }
            for name in ["clmulepi64_si128", "shuffle_epi32", "shufflelo_epi16", "hadd_epi16"] {
                vector(name, &[none, none], &|| Some(0x11));
                vector(name, &[none], &|| Some(0x11));
            }
        });
    }
}
