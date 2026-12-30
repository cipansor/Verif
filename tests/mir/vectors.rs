//! The vectors of x86-64.
#![cfg(target_arch = "x86_64")]

use crate::support::{
    Dice, hold_what_they_gave, none_is_proved, pick, rustc, sweep, told_apart, verify_all_src,
};
use verif::mir::verify::FnOutcome;

const HEAD: &str = "use std::arch::x86_64::*;\n";

/// What takes two vectors.
const TWO: [&str; 53] = [
    "and_si128",
    "or_si128",
    "xor_si128",
    "andnot_si128",
    "add_epi8",
    "add_epi16",
    "add_epi32",
    "add_epi64",
    "sub_epi8",
    "sub_epi16",
    "sub_epi32",
    "sub_epi64",
    "adds_epi8",
    "adds_epi16",
    "adds_epu8",
    "adds_epu16",
    "subs_epi8",
    "subs_epi16",
    "subs_epu8",
    "subs_epu16",
    "cmpeq_epi8",
    "cmpeq_epi16",
    "cmpeq_epi32",
    "cmpgt_epi8",
    "cmpgt_epi16",
    "cmpgt_epi32",
    "cmplt_epi8",
    "cmplt_epi16",
    "cmplt_epi32",
    "min_epu8",
    "min_epi16",
    "max_epu8",
    "max_epi16",
    "avg_epu8",
    "avg_epu16",
    "mullo_epi16",
    "mulhi_epi16",
    "mulhi_epu16",
    "mul_epu32",
    "madd_epi16",
    "sad_epu8",
    "unpacklo_epi8",
    "unpacklo_epi16",
    "unpacklo_epi32",
    "unpacklo_epi64",
    "unpackhi_epi8",
    "unpackhi_epi16",
    "unpackhi_epi32",
    "unpackhi_epi64",
    "packs_epi16",
    "packs_epi32",
    "packus_epi16",
    "cmpeq_epi8",
];

/// What takes a vector and a number that is fixed, and how many numbers there are to choose from.
const FIXED: [(&str, usize); 14] = [
    ("slli_epi16", 20),
    ("slli_epi32", 36),
    ("slli_epi64", 70),
    ("srli_epi16", 20),
    ("srli_epi32", 36),
    ("srli_epi64", 70),
    ("srai_epi16", 20),
    ("srai_epi32", 36),
    ("slli_si128", 18),
    ("srli_si128", 18),
    ("bslli_si128", 18),
    ("shuffle_epi32", 256),
    ("shufflelo_epi16", 256),
    ("shufflehi_epi16", 256),
];

/// What makes a vector of a number `n`.
const MADE: [&str; 13] = [
    "_mm_set1_epi8(n as i8)",
    "_mm_set1_epi16(n as i16)",
    "_mm_set1_epi32(n as i32)",
    "_mm_set1_epi64x(!(n as i64) << 7)",
    "_mm_set_epi64x(n as i64, (n as i64) << 9)",
    "_mm_setr_epi32(n as i32, 2, !n as i32, 4)",
    "_mm_set_epi16(1, n as i16, 3, 4, 5, 6, (n >> 9) as i16, 8)",
    "_mm_setr_epi16(1, n as i16, 3, 4, 5, 6, (n >> 9) as i16, 8)",
    "_mm_set_epi8(1, n as i8, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, (n >> 9) as i8, 16)",
    "_mm_setr_epi8(1, n as i8, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, (n >> 9) as i8, 16)",
    "_mm_cvtsi32_si128(n as i32)",
    "_mm_cvtsi64_si128(!(n as i64))",
    "_mm_setzero_si128()",
];

/// What takes a vector and is no other.
const ONE: [&str; 6] = [
    "_mm_set1_epi32(_mm_movemask_epi8(v))",
    "_mm_set1_epi32(_mm_cvtsi128_si32(v))",
    "_mm_set1_epi64x(_mm_cvtsi128_si64(v))",
    "_mm_set1_epi32(_mm_extract_epi16::<5>(v))",
    "_mm_insert_epi16::<3>(v, 0x12345)",
    "_mm_move_epi64(v)",
];

/// The statements that make `v` something else.
fn step(dice: &mut Dice, which: usize) -> String {
    let odd = |dice: &mut Dice| (dice.roll(1 << 16) << 16 | dice.roll(1 << 16)) as u32;
    let (a, b) = (odd(dice), odd(dice));
    let made = MADE[dice.roll(MADE.len())];
    let other = format!("{{ let n = x.wrapping_mul({a}) ^ {b}; {made} }}");
    match which {
        k if k < TWO.len() => match dice.roll(2) {
            0 => format!("v = _mm_{}(v, {other});", TWO[k]),
            _ => format!("v = _mm_{}({other}, v);", TWO[k]),
        },
        k if k < TWO.len() + FIXED.len() => {
            let (name, n) = FIXED[k - TWO.len()];
            format!("v = _mm_{name}::<{}>(v);", dice.roll(n))
        }
        k if k < TWO.len() + FIXED.len() + ONE.len() => {
            format!("v = {};", ONE[k - TWO.len() - FIXED.len()])
        }
        k => {
            let made = MADE[k - TWO.len() - FIXED.len() - ONE.len()];
            format!("v = _mm_add_epi8(v, {{ let n = x ^ {b}; {made} }});")
        }
    }
}

/// Each function that is modelled is run on this machine, and what came out is the contract.
#[test]
fn random_vectors_are_what_the_machine_makes_of_them() {
    let Some(rustc) = rustc() else {
        return;
    };
    let all = TWO.len() + FIXED.len() + ONE.len() + MADE.len();
    let (seed, cases, mut dice) = sweep(all as u64);
    let bodies: Vec<String> = (0..cases)
        .map(|i| {
            let first = step(&mut dice, i as usize % all);
            let more: Vec<String> = (0..i as usize / all)
                .map(|_| {
                    let which = dice.roll(all);
                    step(&mut dice, which)
                })
                .collect();
            format!("{first} {}", more.join(" "))
        })
        .collect();
    let function = |name: &str, body: &str| {
        format!(
            "pub fn {name}(x: u32, k: bool) -> [u32; 4] {{ unsafe {{\n    \
             let mut v = _mm_set_epi32(x as i32, 0x7f80ff01, !x as i32, -(k as i32));\n    \
             {body}\n    let mut out = [0; 4];\n    \
             _mm_storeu_si128(out.as_mut_ptr() as *mut __m128i, v);\n    out\n}} }}\n"
        )
    };
    hold_what_they_gave(&rustc, ("vectors", seed), HEAD, &bodies, 4, &mut dice, &function, &|_| {
        None
    });
}

/// What takes two vectors and is newer than SSE2, by what the machine has to have.
const NEWER: [(&str, &[&str]); 6] = [
    ("ssse3", &["hadd_epi16", "hadd_epi32", "maddubs_epi16", "mulhrs_epi16", "shuffle_epi8"]),
    (
        "sse4.1",
        &[
            "cmpeq_epi64",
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
        ],
    ),
    ("sse4.2", &["cmpgt_epi64"]),
    ("pclmulqdq", &[]),
    ("avx", &[]),
    ("avx2", &[]),
];

/// What else there is of these, with `v` for a vector and `w` for another one. A `#` is for a
/// number below the one that stands behind it.
const NEWER_ALONE: [(&str, &str); 45] = [
    ("sse3", "_mm_lddqu_si128(&v as *const __m128i)"),
    ("ssse3", "_mm_abs_epi8(v)"),
    ("ssse3", "_mm_abs_epi16(v)"),
    ("ssse3", "_mm_abs_epi32(v)"),
    ("ssse3", "_mm_alignr_epi8::<#34>(v, w)"),
    ("sse4.1", "_mm_blend_epi16::<#256>(v, w)"),
    ("sse4.1", "_mm_blendv_epi8(v, w, _mm_add_epi8(v, w))"),
    ("sse4.1", "_mm_cvtepi16_epi32(v)"),
    ("sse4.1", "_mm_cvtepi16_epi64(v)"),
    ("sse4.1", "_mm_cvtepi32_epi64(v)"),
    ("sse4.1", "_mm_cvtepi8_epi16(v)"),
    ("sse4.1", "_mm_cvtepi8_epi32(v)"),
    ("sse4.1", "_mm_cvtepi8_epi64(v)"),
    ("sse4.1", "_mm_cvtepu16_epi32(v)"),
    ("sse4.1", "_mm_cvtepu16_epi64(v)"),
    ("sse4.1", "_mm_cvtepu32_epi64(v)"),
    ("sse4.1", "_mm_cvtepu8_epi16(v)"),
    ("sse4.1", "_mm_cvtepu8_epi32(v)"),
    ("sse4.1", "_mm_cvtepu8_epi64(v)"),
    ("sse4.1", "_mm_set1_epi32(_mm_extract_epi8::<#16>(v))"),
    ("sse4.1", "_mm_set1_epi32(_mm_extract_epi32::<#4>(v))"),
    ("sse4.1", "_mm_set1_epi64x(_mm_extract_epi64::<#2>(v))"),
    ("sse4.1", "_mm_insert_epi8::<#16>(v, _mm_cvtsi128_si32(w))"),
    ("sse4.1", "_mm_insert_epi32::<#4>(v, _mm_cvtsi128_si32(w))"),
    ("sse4.1", "_mm_insert_epi64::<#2>(v, _mm_cvtsi128_si64(w))"),
    ("sse4.1", "_mm_set1_epi32(_mm_test_all_ones(_mm_or_si128(v, w)))"),
    ("sse4.1", "_mm_set1_epi32(_mm_test_all_ones(_mm_cmpeq_epi8(v, v)))"),
    ("sse4.1", "_mm_set1_epi32(_mm_test_all_zeros(v, w))"),
    ("sse4.1", "_mm_set1_epi32(_mm_test_all_zeros(v, _mm_andnot_si128(v, w)))"),
    ("sse4.1", "_mm_set1_epi32(_mm_testc_si128(v, w))"),
    ("sse4.1", "_mm_set1_epi32(_mm_testc_si128(v, _mm_and_si128(v, w)))"),
    ("sse4.1", "_mm_set1_epi32(_mm_testz_si128(v, w))"),
    ("pclmulqdq", "_mm_clmulepi64_si128::<0x00>(v, w)"),
    ("pclmulqdq", "_mm_clmulepi64_si128::<0x01>(v, w)"),
    ("pclmulqdq", "_mm_clmulepi64_si128::<0x10>(v, w)"),
    ("pclmulqdq", "_mm_clmulepi64_si128::<0x11>(v, w)"),
    ("avx2", "_mm_blend_epi32::<#16>(v, w)"),
    ("avx2", "_mm_broadcastb_epi8(v)"),
    ("avx2", "_mm_broadcastw_epi16(v)"),
    ("avx2", "_mm_broadcastd_epi32(v)"),
    ("avx2", "_mm_broadcastq_epi64(v)"),
    ("sse2", "_mm_castpd_si128(_mm_xor_pd(_mm_castsi128_pd(v), _mm_castsi128_pd(w)))"),
    ("sse2", "_mm_castpd_si128(_mm_andnot_pd(_mm_castsi128_pd(v), _mm_castsi128_pd(w)))"),
    ("sse2", "_mm_castps_si128(_mm_or_ps(_mm_castsi128_ps(v), _mm_castsi128_ps(w)))"),
    ("sse2", "_mm_castps_si128(_mm_and_ps(_mm_castsi128_ps(v), _mm_castsi128_ps(w)))"),
];

/// The same with vectors of 256 bits, for what is not the same as twice the half.
const WIDE_ALONE: [(&str, &str); 58] = [
    ("avx2", "_mm256_abs_epi8(v)"),
    ("avx2", "_mm256_abs_epi16(v)"),
    ("avx2", "_mm256_abs_epi32(v)"),
    ("avx2", "_mm256_alignr_epi8::<#34>(v, w)"),
    ("avx2", "_mm256_blend_epi16::<#256>(v, w)"),
    ("avx2", "_mm256_blend_epi32::<#256>(v, w)"),
    ("avx2", "_mm256_blendv_epi8(v, w, _mm256_add_epi8(v, w))"),
    ("avx2", "_mm256_broadcastsi128_si256(_mm256_castsi256_si128(v))"),
    ("avx2", "_mm256_broadcastb_epi8(_mm256_castsi256_si128(v))"),
    ("avx2", "_mm256_broadcastd_epi32(_mm256_castsi256_si128(v))"),
    ("avx2", "_mm256_cvtepi16_epi32(_mm256_castsi256_si128(v))"),
    ("avx2", "_mm256_cvtepi8_epi64(_mm256_castsi256_si128(v))"),
    ("avx2", "_mm256_cvtepi8_epi16(_mm256_castsi256_si128(v))"),
    ("avx2", "_mm256_cvtepu8_epi16(_mm256_castsi256_si128(v))"),
    ("avx2", "_mm256_cvtepu8_epi32(_mm256_castsi256_si128(v))"),
    ("avx2", "_mm256_cvtepu32_epi64(_mm256_castsi256_si128(v))"),
    ("avx2", "_mm256_set1_epi32(_mm256_extract_epi8::<#32>(v))"),
    ("avx2", "_mm256_set1_epi32(_mm256_extract_epi16::<#16>(v))"),
    ("avx", "_mm256_set1_epi32(_mm256_extract_epi32::<#8>(v))"),
    ("avx", "_mm256_set1_epi64x(_mm256_extract_epi64::<#4>(v))"),
    ("avx", "_mm256_insert_epi8::<#32>(v, 0x7a)"),
    ("avx", "_mm256_insert_epi16::<#16>(v, 0x7a7b)"),
    ("avx", "_mm256_insert_epi32::<#8>(v, _mm_cvtsi128_si32(_mm256_castsi256_si128(w)))"),
    ("avx", "_mm256_insert_epi64::<#4>(v, _mm_cvtsi128_si64(_mm256_castsi256_si128(w)))"),
    ("avx2", "_mm256_zextsi128_si256(_mm256_extracti128_si256::<#2>(v))"),
    ("avx", "_mm256_zextsi128_si256(_mm256_extractf128_si256::<#2>(v))"),
    ("avx2", "_mm256_inserti128_si256::<#2>(v, _mm256_castsi256_si128(w))"),
    ("avx", "_mm256_insertf128_si256::<#2>(v, _mm256_castsi256_si128(w))"),
    (
        "avx2",
        "_mm256_inserti128_si256::<1>(_mm256_castsi128_si256(_mm256_castsi256_si128(w)), \
         _mm256_castsi256_si128(v))",
    ),
    ("avx2", "_mm256_set1_epi32(_mm256_movemask_epi8(v))"),
    ("avx2", "_mm256_permute2x128_si256::<#256>(v, w)"),
    ("avx2", "_mm256_permute4x64_epi64::<#256>(v)"),
    ("avx2", "_mm256_permutevar8x32_epi32(v, w)"),
    ("avx2", "_mm256_shuffle_epi32::<#256>(v)"),
    ("avx2", "_mm256_shufflelo_epi16::<#256>(v)"),
    ("avx2", "_mm256_shufflehi_epi16::<#256>(v)"),
    ("avx2", "_mm256_slli_epi16::<#20>(v)"),
    ("avx2", "_mm256_srli_epi32::<#36>(v)"),
    ("avx2", "_mm256_srai_epi16::<#20>(v)"),
    ("avx2", "_mm256_slli_epi64::<#70>(v)"),
    ("avx2", "_mm256_slli_si256::<#18>(v)"),
    ("avx2", "_mm256_srli_si256::<#18>(v)"),
    ("avx", "_mm256_set1_epi32(_mm256_testz_si256(v, w))"),
    ("avx2", "_mm256_set1_epi32(_mm256_testz_si256(v, _mm256_andnot_si256(v, w)))"),
    ("avx", "_mm256_set1_epi32(_mm256_testc_si256(v, w))"),
    ("avx2", "_mm256_set1_epi32(_mm256_testc_si256(v, _mm256_and_si256(v, w)))"),
    ("avx", "_mm256_set1_epi8(_mm_cvtsi128_si32(_mm256_castsi256_si128(v)) as i8)"),
    ("avx", "_mm256_set1_epi16(_mm_cvtsi128_si32(_mm256_castsi256_si128(v)) as i16)"),
    ("avx2", "_mm256_or_si256(v, _mm256_setr_epi32(1, 2, 4, 8, 16, 32, 64, 1 << 31))"),
    ("avx2", "_mm256_xor_si256(v, _mm256_set_epi64x(1, 2, 3 << 40, -4))"),
    ("avx2", "_mm256_xor_si256(v, _mm256_setr_epi64x(1, 2, 3 << 40, -4))"),
    (
        "avx2",
        "_mm256_shuffle_epi8(v, _mm256_setr_epi8(3, 1, 2, -1, 4, 9, 9, 9, 15, 14, 13, 0, 0, 7, 16, \
         127, 5, 6, 7, 8, -128, 1, 1, 1, 2, 2, 12, 11, 10, 0, 0, 0))",
    ),
    ("avx", "_mm256_lddqu_si256(&v as *const __m256i)"),
    ("avx", "_mm256_loadu_si256(&w as *const __m256i)"),
    ("avx", "_mm256_load_si256(&v as *const __m256i)"),
    ("avx", "_mm256_castpd_si256(_mm256_xor_pd(_mm256_castsi256_pd(v), _mm256_castsi256_pd(w)))"),
    (
        "avx",
        "_mm256_castps_si256(_mm256_andnot_ps(_mm256_castsi256_ps(v), _mm256_castsi256_ps(w)))",
    ),
    ("avx", "_mm256_castpd_si256(_mm256_and_pd(_mm256_setzero_pd(), _mm256_castsi256_pd(w)))"),
];

/// The `97` of `rustc 1.97.0`.
fn minor_of(rustc: &str) -> u32 {
    let out = std::process::Command::new(rustc).arg("--version").output().unwrap();
    let said = String::from_utf8(out.stdout).unwrap();
    said.split('.').nth(1).unwrap().parse().unwrap()
}

/// Put a number in the place of `#` and the number behind it.
fn filled(text: &str, dice: &mut Dice) -> String {
    let Some((before, rest)) = text.split_once('#') else { return text.to_string() };
    let end = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
    format!("{before}{}{}", dice.roll(rest[..end].parse().unwrap()), &rest[end..])
}

/// The same for what not every machine has. Each stands in a function that says what it needs, so
/// that `rustc` finds out whether that is enough, and this one has nothing to say about it then.
#[test]
fn random_newer_vectors_are_what_the_machine_makes_of_them() {
    let Some(rustc) = rustc() else {
        return;
    };
    let mut all: Vec<(&str, String, bool)> = Vec::new();
    for (feature, names) in NEWER {
        for name in names {
            all.push((feature, format!("_mm_{name}(v, w)"), false));
            all.push(("avx2", format!("_mm256_{name}(v, w)"), true));
        }
    }
    // There is no `_mm256_cmplt`.
    for name in TWO.iter().filter(|name| !name.starts_with("cmplt")) {
        all.push(("avx2", format!("_mm256_{}(v, w)", name.replace("si128", "si256")), true));
    }
    all.extend(NEWER_ALONE.iter().map(|(feature, text)| (*feature, text.to_string(), false)));
    all.extend(WIDE_ALONE.iter().map(|(feature, text)| (*feature, text.to_string(), true)));
    // What this machine has not can only be compared with one that has it.
    let has = |feature: &str| match feature {
        "sse2" => true,
        "sse3" => std::is_x86_feature_detected!("sse3"),
        "ssse3" => std::is_x86_feature_detected!("ssse3"),
        "sse4.1" => std::is_x86_feature_detected!("sse4.1"),
        "sse4.2" => std::is_x86_feature_detected!("sse4.2"),
        "pclmulqdq" => std::is_x86_feature_detected!("pclmulqdq"),
        "avx" => std::is_x86_feature_detected!("avx"),
        "avx2" => std::is_x86_feature_detected!("avx2"),
        _ => panic!("{feature}"),
    };
    all.retain(|(feature, ..)| has(feature));
    let (seed, cases, mut dice) = sweep(all.len() as u64);
    // From this one on a call is only `unsafe` where the machine may not have what it needs.
    let says_when_it_is_safe = minor_of(&rustc) >= 88;
    let bodies: Vec<String> = (0..cases)
        .map(|i| {
            let (feature, text, is_wide) = &all[i as usize % all.len()];
            let text = filled(text, &mut dice);
            let (a, b) = (dice.roll(1 << 32) as u64, dice.roll(1 << 32) as u64);
            let (ty, make, store) = match is_wide {
                true => ("__m256i", "_mm256_set_epi32", "_mm256_storeu_si256"),
                false => ("__m128i", "_mm_set_epi32", "_mm_storeu_si128"),
            };
            let half = |n: &str, c: u64| {
                format!("({n} ^ {c}) as i32, 0x7f80ff01, !({n} as i32), -(k as i32)")
            };
            let vector = |n: &str, c: u64| match is_wide {
                true => {
                    format!(
                        "{make}({}, {})",
                        half(n, c),
                        half(&format!("({n} >> 5)"), c.rotate_left(16) as u32 as u64)
                    )
                }
                false => format!("{make}({})", half(n, c)),
            };
            let text = match says_when_it_is_safe && !text.contains("&v") && !text.contains("&w") {
                true => text,
                false => format!("unsafe {{ {text} }}"),
            };
            format!(
                "#[target_feature(enable = \"{feature}\")]\n    \
                 unsafe fn made(v: {ty}, w: {ty}) -> {ty} {{ {text} }}\n    \
                 let v = {};\n    let w = {};\n    \
                 {store}(out.as_mut_ptr() as *mut {ty}, made(v, w));",
                vector("x", a),
                vector("x.wrapping_mul(0x9e3779b1)", b)
            )
        })
        .collect();
    let function = |name: &str, body: &str| {
        format!(
            "pub fn {name}(x: u32, k: bool) -> [u32; 8] {{ unsafe {{\n    \
             let mut out = [0; 8];\n    {body}\n    out\n}} }}\n"
        )
    };
    let sweep = ("newer", seed);
    let ran = hold_what_they_gave(&rustc, sweep, HEAD, &bodies, 8, &mut dice, &function, &|_| None);
    assert_eq!(ran, bodies.len(), "`rustc` does not take them all");
}

/// The search for a byte that `memchr` does.
#[test]
fn a_vector_is_the_bytes_that_were_loaded() {
    told_apart(
        r#"
mod vectors {
    use core::arch::x86_64::*;
    /// For a `use` of all names, as crates have it.
    pub trait Vector: Copy {
        unsafe fn splat(byte: u8) -> Self;
        unsafe fn load(data: *const u8) -> Self;
        unsafe fn same(self, other: Self) -> u32;
    }
    impl Vector for __m128i {
        unsafe fn splat(byte: u8) -> __m128i { unsafe { _mm_set1_epi8(byte as i8) } }
        unsafe fn load(data: *const u8) -> __m128i { unsafe { _mm_loadu_si128(data as *const __m128i) } }
        unsafe fn same(self, other: __m128i) -> u32 {
            unsafe { _mm_movemask_epi8(_mm_cmpeq_epi8(self, other)) as u32 }
        }
    }
}
use vectors::Vector;
use core::arch::x86_64::{__m128i, _mm_load_si128, _mm_loadl_epi64, _mm_cvtsi128_si64};
spec! { requires: k < 16, ensures: (ret >> k) & 1 == (if of[k] == byte { 1 } else { 0 }) }
pub fn found(of: &[u8; 16], byte: u8, k: usize) -> u32 {
    unsafe { <__m128i as Vector>::load(of.as_ptr()).same(<__m128i as Vector>::splat(byte)) }
}
spec! { requires: k < 8, ensures: ret >> (8 * k) & 0xff == of[k] as u64 }
pub fn low(of: &[u8; 8], k: usize) -> u64 {
    unsafe { _mm_cvtsi128_si64(_mm_loadl_epi64(of.as_ptr() as *const __m128i)) as u64 }
}

spec! { requires: k < 16, ensures: (ret >> k) & 1 == 1 }
pub fn found_cannot_prove_this(of: &[u8; 16], byte: u8, k: usize) -> u32 {
    unsafe { <__m128i as Vector>::load(of.as_ptr()).same(<__m128i as Vector>::splat(byte)) }
}
spec! { ensures: true }
pub fn too_short_cannot_prove_this(of: &[u8; 15], byte: u8) -> u32 {
    unsafe { <__m128i as Vector>::load(of.as_ptr()).same(<__m128i as Vector>::splat(byte)) }
}
spec! { ensures: true }
pub fn low_cannot_prove_this(of: &[u8; 7]) -> u64 {
    unsafe { _mm_cvtsi128_si64(_mm_loadl_epi64(of.as_ptr() as *const __m128i)) as u64 }
}
spec! { ensures: true }
pub fn not_aligned_cannot_prove_this(of: &[u8; 32]) -> u64 {
    unsafe { _mm_cvtsi128_si64(_mm_load_si128(of.as_ptr().add(1) as *const __m128i)) as u64 }
}
"#,
    );
}

/// What needs more than every x86-64 machine has is not taken for granted, and a function of
/// the crate with such a name is its own.
#[test]
fn what_a_machine_has_to_have_is_said() {
    let src = r#"
use core::arch::x86_64::*;
macro_rules! spec { ($($t:tt)*) => {}; }
#[target_feature(enable = "avx2")]
unsafe fn wide(x: u8) -> u8 { x }
#[target_feature(enable = "avx2,bmi1", enable = "fma")]
unsafe fn most(x: u8) -> u8 { x }

spec! { ensures: ret == 0 }
pub fn newer() -> i32 { unsafe { _mm_cvtsi128_si32(_mm_abs_epi8(_mm_setzero_si128())) } }
spec! { ensures: ret == x }
pub fn blind(x: u8) -> u8 { unsafe { wide(x) } }
spec! { ensures: ret == x }
pub fn several(x: u8) -> u8 { unsafe { most(x) } }
spec! { ensures: ret == x }
pub fn asked(x: u8) -> u8 {
    if std::is_x86_feature_detected!("avx2") { unsafe { wide(x) } } else { x }
}
spec! { ensures: ret == x }
pub fn asked_more(x: u8) -> u8 {
    if std::is_x86_feature_detected!("avx512f") { unsafe { wide(x) } } else { x }
}
spec! { ensures: ret == x }
pub fn asked_less(x: u8) -> u8 {
    if std::is_x86_feature_detected!("sse4.2") { unsafe { wide(x) } } else { x }
}
spec! { ensures: ret == x }
pub fn asked_too_late(x: u8) -> u8 {
    let y = unsafe { wide(x) };
    if std::is_x86_feature_detected!("avx2") { y } else { x }
}
spec! { ensures: ret == x }
#[target_feature(enable = "avx2")]
pub unsafe fn itself(x: u8) -> u8 { unsafe { wide(x) } }
spec! { ensures: ret == x }
#[target_feature(enable = "avx")]
pub unsafe fn too_little(x: u8) -> u8 { unsafe { wide(x) } }
spec! { ensures: ret == x }
#[cfg_attr(target_arch = "x86_64", target_feature(enable = "avx2"))]
pub unsafe fn if_there(x: u8) -> u8 { unsafe { wide(x) } }
spec! { ensures: ret == x }
pub fn within(x: u8) -> u8 { let f = |x| unsafe { wide(x) }; f(x) }
spec! { ensures: ret == x }
pub fn by_pointer(x: u8) -> u8 { let f: unsafe fn(u8) -> u8 = wide; unsafe { f(x) } }
pub struct Wide(u8);
impl Wide {
    #[target_feature(enable = "avx2")]
    unsafe fn clone(&self) -> u8 { self.0 }
}
#[derive(Clone)]
pub struct Kept(u8);
spec! { ensures: ret.0 == x.0 }
pub fn derived(x: &Kept) -> Kept { x.clone() }
spec! { ensures: ret == x.0 }
pub fn of_the_same_name(x: &Wide) -> u8 { unsafe { x.clone() } }
"#;
    let Some(outcomes) = verify_all_src(src) else { return };
    let needs = |name: &str| match pick(&outcomes, name) {
        FnOutcome::Verified { processor, .. } => processor.join(" "),
        o => panic!("`{name}`: {o}"),
    };
    for name in ["asked", "asked_more", "itself", "if_there", "derived"] {
        assert_eq!(needs(name), "", "{name}");
    }
    let less = ["asked_less", "asked_too_late", "too_little"];
    for name in less.iter().chain(&["blind", "within", "by_pointer", "of_the_same_name"]) {
        assert_eq!(needs(name), "avx2", "{name}");
    }
    assert_eq!((needs("newer"), needs("several")), ("ssse3".into(), "avx2 bmi1 fma".into()));
    let said = pick(&outcomes, "several").to_string();
    assert!(said.ends_with(", on a processor with `avx2` and `bmi1` and `fma`"), "{said}");
}

/// A clause holds or not wherever the program runs, so nothing in it is only for some machines.
#[test]
fn a_clause_is_for_every_processor() {
    none_is_proved(
        r#"
#[target_feature(enable = "avx2")]
unsafe fn wide(x: u8) -> u8 { x }
spec! { ensures: ret == wide(x) }
pub fn said_cannot_prove_this(x: u8) -> u8 { unsafe { wide(x) } }
"#,
    );
}

/// One of the crate with the name of one of a vector is its own.
#[test]
fn other_vectors_are_not_known() {
    none_is_proved(
        r#"
pub mod own {
    #[allow(non_camel_case_types)]
    pub struct __m128i(pub u8);
    pub unsafe fn _mm_setzero_si128() -> u8 { 1 }
    pub unsafe fn _mm256_setzero_si256() -> u8 { 1 }
}
spec! { ensures: ret == 0 }
pub fn own_cannot_prove_this() -> u8 { unsafe { own::_mm_setzero_si128() } }
spec! { ensures: ret == 0 }
pub fn own_wide_cannot_prove_this() -> u8 { unsafe { own::_mm256_setzero_si256() } }
"#,
    );
}

/// The functions of AVX2 that `memchr` does the same with, and what it makes of an `__m256i` as
/// a value: one that is moved, kept in a struct, and as large and as aligned as it is.
#[test]
fn a_wide_vector_is_a_value() {
    told_apart(
        r#"
use core::arch::x86_64::*;
#[derive(Clone, Copy)]
pub struct Pair { byte: __m256i, len: u8 }
spec! { requires: k < 32, ensures: (ret >> k) & 1 == (if of[k] == byte { 1 } else { 0 }) }
#[target_feature(enable = "avx2")]
pub unsafe fn found(of: &[u8; 32], byte: u8, k: usize) -> u32 {
    let p = Pair { byte: _mm256_set1_epi8(byte as i8), len: 3 };
    let q = p;
    let there = unsafe { _mm256_loadu_si256(of.as_ptr() as *const __m256i) };
    _mm256_movemask_epi8(_mm256_cmpeq_epi8(there, q.byte)) as u32
}
spec! { requires: k < 32, ensures: (ret >> k) & 1 == (if of[k] > byte { 1 } else { 0 }) }
#[target_feature(enable = "avx2")]
pub unsafe fn found_cannot_prove_this(of: &[u8; 32], byte: u8, k: usize) -> u32 {
    let p = Pair { byte: _mm256_set1_epi8(byte as i8), len: 3 };
    let there = unsafe { _mm256_loadu_si256(of.as_ptr() as *const __m256i) };
    _mm256_movemask_epi8(_mm256_cmpeq_epi8(there, p.byte)) as u32
}
spec! { ensures: ret == 64 }
pub fn size() -> usize { size_of::<__m256i>() + align_of::<__m256i>() }
spec! { ensures: ret == 48 }
pub fn size_cannot_prove_this() -> usize { size_of::<__m256i>() + align_of::<__m256i>() }
spec! { ensures: ret == of[0] }
pub fn put(of: &[u64; 4]) -> u64 {
    let mut to = [0u64; 4];
    unsafe {
        let v = _mm256_lddqu_si256(of.as_ptr() as *const __m256i);
        _mm256_storeu_si256(to.as_mut_ptr() as *mut __m256i, v);
    }
    to[0]
}
spec! { ensures: ret == of[0] }
pub fn put_cannot_prove_this(of: &[u64; 4]) -> u64 {
    let mut to = [0u64; 4];
    unsafe {
        let v = _mm256_lddqu_si256(of.as_ptr() as *const __m256i);
        _mm256_storeu_si256(to.as_mut_ptr() as *mut __m256i, v);
    }
    to[1]
}
spec! { ensures: true }
pub fn too_short_cannot_prove_this(of: &[u8; 31]) -> __m256i {
    unsafe { _mm256_loadu_si256(of.as_ptr() as *const __m256i) }
}
spec! { ensures: true }
pub fn not_aligned_cannot_prove_this(of: &[u128; 2]) -> __m256i {
    unsafe { _mm256_load_si256(of.as_ptr() as *const __m256i) }
}
spec! { ensures: ret == 0 }
pub fn upper_cannot_prove_this() -> i32 {
    unsafe {
        let v = _mm256_castsi128_si256(_mm_setzero_si128());
        _mm_cvtsi128_si32(_mm256_extracti128_si256::<1>(v))
    }
}
"#,
    );
}
