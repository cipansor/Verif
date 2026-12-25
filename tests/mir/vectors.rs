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

/// What needs more than every x86-64 machine has is not taken for granted.
#[test]
fn what_a_machine_has_to_have_is_said() {
    let src = r#"
macro_rules! spec { ($($t:tt)*) => {}; }
#[target_feature(enable = "avx2")]
unsafe fn wide(x: u8) -> u8 { x }
#[target_feature(enable = "avx2,bmi1", enable = "fma")]
unsafe fn most(x: u8) -> u8 { x }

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
    assert_eq!(needs("several"), "avx2 bmi1 fma");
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

/// What needs more than every x86-64 machine has is not taken for granted, and a function of
/// the crate with such a name is its own.
#[test]
fn other_vectors_are_not_known() {
    none_is_proved(
        r#"
use core::arch::x86_64::{__m128i, _mm_abs_epi8, _mm_setzero_si128, _mm_cvtsi128_si32};
spec! { ensures: ret == 0 }
pub fn newer_cannot_prove_this() -> i32 {
    unsafe { _mm_cvtsi128_si32(_mm_abs_epi8(_mm_setzero_si128())) }
}
mod own {
    #[allow(non_camel_case_types)]
    pub struct __m128i(pub u8);
    #[allow(clippy::missing_safety_doc)]
    pub unsafe fn _mm_setzero_si128() -> u8 { 1 }
}
spec! { ensures: ret == 0 }
pub fn own_cannot_prove_this() -> u8 { unsafe { own::_mm_setzero_si128() } }
"#,
    );
}
