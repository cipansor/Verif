//! False proofs that were found by reading the code and trying to deceive it.
//!
//! Every contract here is false of its function, and every one was proved once. They are
//! together by what was wrong, and `SOUNDNESS.md` has a row for each.

use crate::support::*;

#[test]
fn a_postcondition_is_about_what_a_reference_points_at_in_the_end() {
    none_is_proved(
        r#"
pub enum Op { A, B }
pub struct C { pub lo: u8 }
spec! { requires: c.lo == 0, ensures: c.lo == 0 }
pub fn a_field(c: &mut C) { c.lo = 5; }
spec! { requires: c[0] == 0, ensures: c[0] == 0 }
pub fn an_element(c: &mut [u8; 2]) { c[0] = 5; }
spec! { requires: matches!(o, Op::A), ensures: matches!(o, Op::A) }
pub fn a_tag(o: &mut Op) { *o = Op::B; }
spec! { requires: o.is_none(), ensures: o.is_none() }
pub fn an_option(o: &mut Option<u8>) { *o = Some(1); }
impl C {
    spec! { requires: self.lo == 0, ensures: self.lo == 0 }
    pub fn of_a_method(&mut self) { self.lo = 1; }
}
spec! { requires: v.len() == 1, ensures: v.len() == 1 }
pub fn a_length(v: &mut Vec<u8>) { v.push(1); }
spec! { requires: v.len() == 1 && v[0] == 3, ensures: v[0] == 3 }
pub fn an_element_of_a_vec(v: &mut Vec<u8>) { v[0] = 4; }
"#,
    );
}

#[test]
fn a_reference_is_followed_wherever_it_is_kept() {
    none_is_proved(
        r#"
pub struct H<'a> { pub r: &'a mut u8 }
fn set(r: &mut u8, v: u8) { *r = v; }
fn set_boxed(b: &mut Box<u8>) { **b = 9; }
spec! { ensures: ret == a }
pub fn in_a_struct(a: u8) -> u8 { let mut x = a; { let h = H { r: &mut x }; *h.r = 9; } x }
spec! { ensures: ret == a }
pub fn in_a_tuple(a: u8) -> u8 { let mut x = a; { let t = (&mut x, 1u8); *t.0 = 9; } x }
spec! { ensures: ret == a }
pub fn in_a_pattern(a: u8) -> u8 { let mut c = [a, 2]; { let [f, _] = &mut c; *f = 9; } c[0] }
spec! { requires: s[0] == 1 && s[1] == 2, ensures: ret == 1 }
pub fn in_a_pattern_of_two(s: &mut [u8; 2]) -> u8 { { let [a, b] = s; *a = *b; } s[0] }
spec! { ensures: ret == 1 }
pub fn behind_another(a: u8) -> u8 {
    let (x, y) = (1u8, 2u8);
    let mut p = &x;
    { let q = &mut p; *q = &y; }
    *p
}
spec! { requires: *x == 1 && c, ensures: ret == 1 }
pub fn chosen(x: &mut u8, y: &mut u8, c: bool) -> u8 {
    { let p = if c { &mut *x } else { &mut *y }; *p = 9; }
    *x
}
spec! { requires: *x == 0 && *y == 0, ensures: old(*x) == 0 && *y == 0 }
pub fn bound_again<'a>(mut x: &'a mut u8, y: &'a mut u8) { x = y; *x = 5; }
spec! { ensures: ret == a }
pub fn to_a_box(a: u8) -> u8 { let mut b = Box::new(a); set_boxed(&mut b); *b }
spec! { requires: x == 1, ensures: ret == 1 }
pub fn into_a_box(x: u8) -> u8 { let mut b = Box::new(x); set(&mut b, 7); *b }
spec! { requires: x == 1, ensures: ret == 1 }
pub fn through_two(x: u8) -> u8 { let mut b = Box::new(x); let r = &mut b; **r = 7; *b }
"#,
    );
}

#[test]
fn a_write_to_a_part_or_a_whole_is_not_lost() {
    none_is_proved(
        r#"
pub enum Op { A, B }
fn set_none(o: &mut Option<u8>) { *o = None; }
fn set_b(o: &mut Op) { *o = Op::B; }
fn some(r: &mut Option<u8>, v: u8) { *r = Some(v); }
spec! { ensures: ret == 8 }
pub fn a_tuple_in_a_tuple(a: u8) -> u8 { let mut t = ((a, a), 3u8); t.0 = (7, 8); t.1 }
spec! { ensures: ret == a }
pub fn a_tuple_by_reference(a: u8, b: u8) -> u8 {
    let mut t = (a, b);
    { let p = &mut t; *p = (b, a); }
    t.0
}
spec! { ensures: ret == a }
pub fn a_variant(a: u8) -> u8 {
    let mut o = Some(a);
    set_none(&mut o);
    match o { Some(x) => x, None => 77 }
}
spec! { requires: matches!(o, Op::A), ensures: ret == 1 }
pub fn a_tag(mut o: Op) -> u8 { set_b(&mut o); match o { Op::A => 1, Op::B => 2 } }
spec! { requires: matches!(*o, Some(3)), ensures: ret == 3 }
pub fn a_payload(o: &mut Option<u8>) -> u8 {
    if let Some(x) = o { *x = 4; }
    match o { Some(x) => *x, None => 0 }
}
spec! { requires: x == 1, ensures: ret == 1 }
pub fn a_payload_by_a_callee(x: u8) -> u8 { let mut o = Some(x); some(&mut o, 7); o.unwrap() }
spec! { requires: x == 1, ensures: ret == 1 }
pub fn a_payload_that_is_gone(x: u8) -> u8 { let mut o = Some(x); set_none(&mut o); o.unwrap() }
"#,
    );
}

#[test]
fn a_loop_changes_everything_it_writes() {
    none_is_proved(
        r#"
pub struct Rs<'a> { pub s: &'a [u8] }
fn same(p: &mut u8) -> &mut u8 { p }
spec! { requires: v.len() == 1, invariant: i <= 3, ensures: v.len() == 1 }
pub fn by_push(v: &mut Vec<u8>) { let mut i = 0u8; while i < 3 { v.push(4); i += 1; } }
spec! { requires: v.len() == 1, invariant: i <= 3, ensures: v.len() == 1 }
pub fn by_clear(v: &mut Vec<u8>) { let mut i = 0u8; while i < 3 { v.clear(); i += 1; } }
spec! { requires: v.len() == 5, invariant: i <= 3, ensures: v.len() == 5 }
pub fn by_pop(v: &mut Vec<u8>) { let mut i = 0u8; while i < 3 { v.pop(); i += 1; } }
spec! { requires: s.len() == 1, invariant: i <= 3, ensures: s.len() == 1 }
pub fn by_push_str(s: &mut String) { let mut i = 0u8; while i < 3 { s.push_str("ab"); i += 1; } }
spec! { requires: v.len() == 1, invariant: i <= 3, ensures: ret == 1 }
pub fn of_its_own(mut v: Vec<u8>) -> u8 {
    let mut i = 0u8;
    while i < 3 { v.push(1); i += 1; }
    v.len() as u8
}
spec! { requires: *x == 0, invariant: i <= 3, ensures: *x == 0 }
pub fn by_what_a_callee_returns(x: &mut u8) {
    let mut i = 0u8;
    while i < 3 { *same(x) = 4; i += 1; }
}
spec! { invariant: i <= 3, ensures: ret == 0 }
pub fn in_a_box(a: u8) -> u8 {
    let mut x = Box::new(0u8);
    let mut i = 0u8;
    while i < 3 { *x = 4; i += 1; }
    *x
}
spec! { requires: s.len() == 3 && t.len() == 1, invariant: i <= 3, ensures: ret == 3 }
pub fn which_slice<'a>(mut s: &'a [u8], t: &'a [u8]) -> u8 {
    let mut i = 0u8;
    while i < 3 { s = t; i += 1; }
    s.len() as u8
}
spec! { requires: r.s.len() == 3, invariant: i <= 3, ensures: ret == 3 }
pub fn which_slice_of_a_field(r: &mut Rs) -> u8 {
    let mut i = 0u8;
    while i < 3 { r.s = &[]; i += 1; }
    r.s.len() as u8
}
spec! { invariant: i <= 3, ensures: ret == 4 }
pub fn which_variable(a: u8) -> u8 {
    let (mut x, mut y) = (0u8, 0u8);
    {
        let mut p = &mut x;
        let mut i = 0u8;
        while i < 3 { p = &mut y; i += 1; }
        *p = 4;
    }
    x
}
"#,
    );
}

#[test]
fn a_recursive_call_writes_through_its_arguments() {
    none_is_proved(
        r#"
spec! { decreases: n, ensures: *x == 0 && ret == 0 }
pub fn down(x: &mut u8, n: u8) -> u8 {
    if n == 0 { *x = 0; 0 } else { *x = 7; down(x, n - 1); *x = 9; 0 }
}
"#,
    );
}

#[test]
fn a_default_method_is_not_the_one_of_a_type_with_its_own() {
    none_is_proved(
        r#"
pub trait T { fn v(&self) -> u8 { 1 } }
impl T for u8 { fn v(&self) -> u8 { *self } }
impl T for [u8; 2] { fn v(&self) -> u8 { 22 } }
pub struct G<X> { pub v: X }
impl<X: T> G<X> { pub fn g(&self) -> u8 { self.v.v() } }
spec! { ensures: ret == 1 }
pub fn of_a_parameter(a: u8) -> u8 { G { v: a }.g() }
spec! { ensures: ret == 1 }
pub fn of_an_array(a: u8) -> u8 { [a, a].v() }
"#,
    );
}

#[test]
fn items_of_two_blocks_are_two_items() {
    none_is_proved(
        r#"
spec! { ensures: ret == 0 }
pub fn constants(a: u8) -> u8 {
    let x = { const A: u8 = 78; A };
    let y = { const A: u8 = 79; A };
    x ^ y
}
spec! { ensures: ret == 2 }
pub fn functions(a: u8) -> u8 {
    let x = { fn inner() -> u8 { 1 } inner() };
    let y = { fn inner() -> u8 { 5 } inner() };
    x + y
}
pub fn outer(c: bool) -> u8 {
    if c {
        fn g() -> u8 { 1 }
        g()
    } else {
        spec! { ensures: ret == 1 }
        fn g() -> u8 { 0 }
        g()
    }
}
"#,
    );
}

#[test]
fn an_iterator_does_what_its_closures_say() {
    none_is_proved(
        r#"
spec! { requires: x.len() == 1 && x[0] == 7, ensures: ret == 7 }
pub fn mapped_max(x: &[u8]) -> u8 { x.iter().map(|v| *v + 1).max().unwrap_or(9) }
spec! { requires: x == [1, 2, 9], ensures: ret == 1 }
pub fn filtered_min(x: [u8; 3]) -> u8 { x.iter().filter(|v| **v > 1).copied().min().unwrap_or(0) }
spec! { requires: x == [1, 2, 9], ensures: ret == 9 }
pub fn mapped_last(x: [u8; 3]) -> u8 {
    x.iter().copied().map(|v| v.wrapping_add(1)).last().unwrap_or(0)
}
spec! { requires: x == [1, 2, 9], ensures: ret == 2 }
pub fn filtered_nth(x: [u8; 3]) -> u8 { x.iter().copied().filter(|v| *v > 1).nth(1).unwrap_or(0) }
spec! { requires: x.len() == 1 && x[0] == 7, ensures: ret == 1 }
pub fn a_negated_condition(x: &[u8]) -> u8 { x.iter().copied().filter(|&v| !(v > 3)).count() as u8 }
spec! { requires: x == [1, 2, 9], ensures: ret == 15 }
pub fn a_value_that_is_not_used(x: [u8; 3]) -> u8 {
    x.iter().copied().map(|v| { let _t = v.wrapping_add(1); 0 }).sum::<u8>()
}
spec! { requires: x == [1, 2, 9], ensures: ret == 12 }
pub fn a_sum_that_is_not_used(x: [u8; 3]) -> u8 {
    x.iter().copied().fold(0u8, |s, v| { let _t = s + v; 0 })
}
spec! { ensures: ret }
pub fn by_hand(xs: [u8; 3]) -> bool {
    let mut it = xs.iter();
    let mut n = 0u8;
    while let Some(_) = it.next() { n += 1; }
    n == 1
}
"#,
    );
}

#[test]
fn a_payload_and_a_number_belong_to_one_variant() {
    none_is_proved(
        r#"
pub enum Ev { P(u8), Q(u8, u8) }
pub mod m { pub enum Option { Some(u8), None } }
spec! { ensures: ret.Ok == 3 }
pub fn of_a_result(a: u8) -> Result<u8, u8> { Err(3) }
spec! { ensures: ret.P == b }
pub fn of_its_own(a: u8, b: u8) -> Ev { Ev::Q(a, b) }
spec! { requires: a == 5, ensures: ret == 1 }
pub fn beside_another_option(a: u8) -> u8 {
    let o = if a > 1 { Some(a) } else { None };
    o.is_none() as u8
}
"#,
    );
}

#[test]
fn a_contract_stays_with_its_function() {
    none_is_proved(
        r##"
/// requires: x < 10
/// ensures: ret < 10
#[inline] pub fn an_attribute_beside_it(x: u8) -> u8 { x.wrapping_sub(1) }
pub fn id(x: u8) -> u8 { x }
pub struct S;
impl S {
    pub fn usage(&self) -> &'static str {
        "tool {
  }
}"
    }
    /// ensures: ret == 1
    pub fn after_a_text(&self) -> u8 { 0 }
}
#[cfg(not(test))] pub mod n {
    /// ensures: ret == 1
    pub fn in_a_module_with_an_attribute() -> u8 { 0 }
}
#[allow(dead_code)] impl S {
    /// ensures: ret == 1
    pub fn in_an_impl_with_an_attribute(&self) -> u8 { 0 }
}
/// ensures: ret >= 1
///     && ret == 2
pub fn on_two_lines() -> u8 { 1 }
pub mod m {
    /// ensures: ret == 1
    pub(super) fn seen_above() -> u8 { 0 }
    /// ensures: ret == 1
    pub(in crate::m) fn seen_within() -> u8 { 0 }
    /// ensures: ret == 1
    pub extern "system" fn of_another_abi() -> u8 { 0 }
    /** ensures: ret == 1 */
    pub fn in_a_block_comment() -> u8 { 0 }
    /// ensures: ret == 1
    #[allow(
        dead_code,
    )]
    pub fn an_attribute_on_lines() -> u8 { 0 }
    pub struct P {
        pub x: u8 }
    /// ensures: ret == 1
    pub fn after_a_struct() -> u8 { 0 }
}
spec!( ensures: ret == 1, );
pub fn in_parentheses() -> u8 { 0 }
spec!
{ ensures: ret == 1, }
pub fn on_a_line_of_its_own() -> u8 { 0 }
#[inline] /// ensures: ret == 1
pub fn behind_an_attribute() -> u8 { 0 }
"##,
    );
}

#[test]
fn a_field_is_counted_where_it_is_declared() {
    none_is_proved(
        r#"
pub mod m {
    pub struct P {
        pub(super) a: u8,
        pub b: u8,
        pub c: u8,
    }
    spec! { requires: p.b == 1, ensures: ret == 1 }
    pub fn seen_above(p: &P) -> u8 { p.a }
}
pub struct Q {
    pub a:
        u8,
    pub b: u8,
    pub c: u8,
}
spec! { requires: q.b == 1, ensures: ret == 1 }
pub fn on_two_lines(q: &Q) -> u8 { q.a }
pub struct R {
    pub r#type: u8,
    pub b: u8,
    pub c: u8,
}
spec! { requires: r.b == 1, ensures: ret == 1 }
pub fn a_raw_name(r: &R) -> u8 { r.r#type }
pub struct T { pub a: u8, /* old: u8, */ pub b: u8, pub c: u8 }
spec! { requires: t.c == 1, ensures: ret == 1 }
pub fn after_a_comment(t: &T) -> u8 { t.b }
pub struct V {
    pub a: u8, pub b: u8,
    pub c: u8,
}
spec! { requires: v.c == 1, ensures: ret == 1 }
pub fn two_on_a_line(v: &V) -> u8 { v.b }
"#,
    );
}

#[test]
fn a_variant_has_the_number_that_rustc_gives_it() {
    none_is_proved(
        r#"
pub enum E { P, Q((u8, u8)), S, T }
spec! { requires: matches!(e, E::T), ensures: ret == 1 }
pub fn after_two_parentheses(e: E) -> u8 { match e { E::P => 0, E::Q(..) => 0, E::S => 1, E::T => 0 } }
spec! { ensures: ret <= 2 }
pub fn without_naming_one(e: &E) -> u8 { match e { E::P => 0, E::Q(..) => 1, E::S => 2, E::T => 3 } }
pub enum F {
    P,
    r#Q,
    S,
    T,
}
spec! { requires: matches!(e, F::T), ensures: ret == 1 }
pub fn after_a_raw_name(e: F) -> u8 { match e { F::P => 0, F::Q => 0, F::S => 1, F::T => 0 } }
pub enum Op { B, A }
pub mod m {
    pub enum Op { A, B }
    spec! { requires: matches!(q, Op::B), ensures: ret == 0 }
    pub fn of_two_with_one_name(q: Op, _o: super::Op) -> u8 { match q { Op::A => 0, Op::B => 1 } }
}
"#,
    );
}

#[test]
fn a_build_has_only_what_its_options_pick() {
    none_is_proved(
        r#"
#[cfg(not(any()))]
pub struct U { pub b: u8, pub a: u8 }
#[cfg(any())]
pub struct U { pub a: u8, pub b: u8 }
spec! { requires: u.a == 1, ensures: ret == 1 }
pub fn a_struct(u: &U) -> u8 { u.b }
#[cfg(not(any()))]
pub enum D { B, A }
#[cfg(any())]
pub enum D { A, B }
spec! { requires: matches!(d, D::A), ensures: ret == 0 }
pub fn an_enum(d: D) -> u8 { match d { D::A => 1, D::B => 0 } }
pub struct S;
impl S {
    /// ensures: ret == 1
    #[cfg(not(any()))]
    pub fn a_method(&self) -> u8 { 0 }
    /// ensures: true
    #[cfg(any())]
    pub fn a_method(&self) -> u8 { 0 }
}
"#,
    );
}

#[test]
fn a_constant_is_the_one_in_scope() {
    none_is_proved(
        r#"
pub const K: usize = 3;
spec! { ensures: ret == 3 }
pub fn of_a_parameter<const K: usize>() -> usize { K }
pub mod k {
    pub const K: usize = 7;
    spec! { ensures: ret == K }
    pub fn of_a_module() -> usize { 3 }
}
"#,
    );
}

#[test]
fn a_number_in_a_clause_has_the_type_rust_gives_it() {
    none_is_proved(
        r#"
/// ensures: ret as u32 >= 16 << 4
pub fn a_shift(_x: u8) -> u8 { 0 }
/// ensures: (3 << 7) as u32 == 128
pub fn a_shift_that_is_cast(_x: u8) -> u8 { 0 }
/// ensures: -(-7) < 0
pub fn negated_twice(_x: i8) -> u8 { 0 }
"#,
    );
}

#[test]
fn the_bytes_of_a_wide_number_are_all_swapped() {
    none_is_proved(
        r#"
spec! { requires: x == 1, ensures: ret == 65536 }
pub fn of_four(x: u32) -> u32 { x.swap_bytes() }
spec! { requires: x == 1, ensures: ret == 4294967296 }
pub fn of_eight(x: u64) -> u64 { x.to_be() }
"#,
    );
}

#[test]
fn every_impl_of_a_trait_owes_its_contract() {
    none_is_proved(
        r#"
pub trait T { spec! { ensures: ret == 1 } fn f(&self) -> u8; }
pub mod q {
    use super::*;
    impl T for i64 { fn f(&self) -> u8 { 0 } }
}
pub mod r {
    use super::T as Z;
    impl Z for i32 { fn f(&self) -> u8 { 0 } }
}
macro_rules! im { ($t:ty) => { impl T for $t { fn f(&self) -> u8 { 0 } } } }
im!(u32);
#[allow(unused)] impl T for u16 { fn f(&self) -> u8 { 0 } }
"#,
    );
}

/// The dump prints the parameter of `fn f<Item>()` and the `Item` of the crate alike.
#[test]
fn a_type_parameter_is_not_the_type_with_its_name() {
    let source = r#"
pub trait Limit { const K: u32; fn limit() -> u32; }
#[derive(Clone, Copy, PartialEq, Default)]
#[repr(C)]
pub struct Item { pub a: u64, pub b: u64 }
impl Limit for Item { const K: u32 = 7; fn limit() -> u32 { 7 } }
pub struct Other;
impl Limit for Other { const K: u32 = 9; fn limit() -> u32 { 9 } }
/// ensures: ret == 7
pub fn a_method<PARAM: Limit>() -> u32 { PARAM::limit() }
/// ensures: ret == 7
pub fn a_constant<PARAM: Limit>() -> u32 { PARAM::K }
/// ensures: ret == 16
pub fn a_size<PARAM>() -> usize { core::mem::size_of::<PARAM>() }
/// requires: xs.len() > 0
/// ensures: ret > xs.len()
pub fn a_length<PARAM>(xs: &[PARAM]) -> usize { xs.len() + 1 }
/// ensures: ret
pub fn itself<PARAM: PartialEq>(x: PARAM) -> bool { x == x }
pub struct Wrap<PARAM> { pub is: PARAM }
impl<PARAM: Limit> Wrap<PARAM> {
    pub const K: u32 = crate::Item::K * 10 + PARAM::K;
    /// ensures: ret == 77
    pub fn both(&self) -> u32 { crate::Item::limit() * 10 + PARAM::limit() }
}
/// ensures: ret == 99
pub fn a_call(x: &Wrap<Other>) -> u32 { x.both() }
/// ensures: ret == 99
pub fn a_constant_of_a_block() -> u32 { Wrap::<Other>::K }
"#;
    for name in ["Item", "Q"] {
        none_is_proved(&source.replace("PARAM", name));
    }
    // Names that the library has without a path.
    for name in ["Ordering", "String", "u8", "PhantomData"] {
        none_is_proved(&format!(
            "#[allow(non_camel_case_types)]\n\
             /// requires: true\n\
             /// ensures: ret > 0\n\
             pub fn f<{name}>(xs: &[{name}]) -> usize {{ xs.len() + 1 }}\n"
        ));
    }
    // Nothing is lost for one with a name of its own.
    told_apart(
        r#"
pub trait Limit { fn limit() -> u32; }
pub struct Item;
impl Limit for Item { fn limit() -> u32 { 7 } }
pub struct Other;
impl Limit for Other { fn limit() -> u32 { 9 } }
pub struct Wrap<Q>(pub Q);
impl<Q: Limit> Wrap<Q> { fn both(&self) -> u32 { crate::Item::limit() * 10 + Q::limit() } }
/// ensures: ret == 79
pub fn a_call(x: &Wrap<Other>) -> u32 { x.both() }
/// ensures: ret == 99
pub fn a_call_cannot_prove_this(x: &Wrap<Other>) -> u32 { x.both() }
"#,
    );
}

#[test]
fn a_clause_that_names_an_element_needs_there_to_be_one() {
    none_is_proved(
        r#"
spec! { requires: true, ensures: ret[0] == ret[0] }
pub fn whatever_it_is(s: &[u8]) -> &[u8] { s }
spec! { requires: true, ensures: x[0] == 7 }
pub fn filled(x: &mut [u8]) { x.fill(7); }
spec! { requires: n < 100, ensures: ret[3] == 7 }
pub fn a_vec(n: usize) -> Vec<u8> { vec![7; n] }
spec! { requires: true, ensures: x[0] < 9 || true }
pub fn on_the_left(x: &[u8]) {}
spec! { requires: x[0] == 1, ensures: x[0] == 1 }
pub fn required(x: &[u8]) {}
"#,
    );
    told_apart(
        r#"
spec! { requires: true, ensures: x.is_empty() || x[0] == 7 }
pub fn filled(x: &mut [u8]) { x.fill(7); }
spec! { requires: x.len() > 3, ensures: x[3] == 7 }
pub fn long_enough(x: &mut [u8]) { x.fill(7); }
spec! { requires: x.len() > 3, ensures: x[3] == 8 }
pub fn long_enough_cannot_prove_this(x: &mut [u8]) { x.fill(7); }
"#,
    );
}

/// A `&[char]` as a pattern is one of the characters in it, and of none there is none.
#[test]
fn a_list_of_characters_is_not_the_text_of_them() {
    none_is_proved(
        r#"
spec! { requires: true, ensures: ret }
pub fn in_front(s: &str) -> bool { let any: &[char] = &[]; s.starts_with(any) }
spec! { requires: true, ensures: ret }
pub fn at_the_end(s: &str) -> bool { let any: &[char] = &[]; s.ends_with(any) }
spec! { requires: true, ensures: s.ends_with(any) }
pub fn in_a_contract(s: &str, any: &[char; 0]) {}
"#,
    );
    told_apart(
        r#"
spec! { requires: true, ensures: ret && s.starts_with("") }
pub fn an_empty_text(s: &str) -> bool { s.starts_with("") }
spec! { requires: true, ensures: ret }
pub fn a_text_cannot_prove_this(s: &str) -> bool { s.starts_with("a") }
"#,
    );
}

/// rustc prints an item of another crate by its name alone when no other item has that name, and
/// a crate with neither `std` nor `alloc` in it can have a `Vec` that is not the library's.
#[test]
fn what_is_called_as_the_library_calls_it_is_not_always_the_library() {
    if rustc().is_none() {
        return;
    }
    let own = "use dep::{Box, String, ToString, Vec};
        spec! { ensures: ret > 0 }
        pub fn one_more_cannot_prove_this(v: &Vec<u8>) -> usize { v.len() + 1 }
        spec! { ensures: ret == 0 }
        pub fn a_new_one_cannot_prove_this() -> usize { Vec::<u8>::new().len() }
        spec! { ensures: ret == 0 }
        pub fn a_text_cannot_prove_this() -> usize { String::new().len() }
        spec! { ensures: true }
        pub fn a_box_cannot_prove_this() -> Box<u8> { Box::new(1) }
        spec! { ensures: true }
        pub fn a_trait_cannot_prove_this(x: u8) -> u32 { ToString::to_string(&x) }";
    let of_alloc = "extern crate alloc;
        use alloc::{boxed::Box, string::{String, ToString}, vec::Vec};
        spec! { requires: v.len() < 9, ensures: ret > 0 }
        pub fn one_more(v: &Vec<u8>) -> usize { v.len() + 1 }
        spec! { ensures: ret == 0 }
        pub fn a_new_one() -> usize { Vec::<u8>::new().len() }
        spec! { ensures: ret == 0 }
        pub fn a_text() -> usize { String::new().len() }
        spec! { ensures: *ret == 1 }
        pub fn a_box() -> Box<u8> { Box::new(1) }
        spec! { ensures: true }
        pub fn a_trait(x: u8) -> String { x.to_string() }";
    // With `std` as well, there are two of each and both are printed with their paths.
    let both = format!("{own} pub fn first(v: std::vec::Vec<u8>) -> u8 {{ v[0] }}");
    let files = Files::new(&[
        (
            "dep.rs",
            "#![no_std]
             pub struct Vec<T>(pub Option<T>);
             impl<T> Vec<T> {
                 pub fn len(&self) -> usize { usize::MAX }
                 pub fn new() -> Self { Vec(None) }
             }
             pub struct String;
             impl String {
                 pub fn len(&self) -> usize { 7 }
                 pub fn new() -> Self { String }
             }
             pub struct Box<T>(pub T);
             impl<T> Box<T> { pub fn new(_: T) -> Self { panic!() } }
             pub trait ToString { fn to_string(&self) -> u32; }
             impl ToString for u8 { fn to_string(&self) -> u32 { panic!() } }",
        ),
        ("own.rs", &format!("#![no_std]\n{SPEC}{own}")),
        ("maybe.rs", &format!("#![cfg_attr(not(feature = \"std\"), no_std)]\n{SPEC}{own}")),
        ("both.rs", &format!("{SPEC}{both}")),
        ("alloc.rs", &format!("#![no_std]\n{SPEC}{of_alloc}")),
    ]);
    let opts = files.with_library("dep", "rlib");
    for (file, all) in [("own.rs", 0), ("maybe.rs", 0), ("both.rs", 0), ("alloc.rs", 5)] {
        let report = files.verify(file, &opts);
        assert!(report.outcomes.len() >= 5, "{report}");
        let proved = report.outcomes.iter().filter(|(_, o)| verdict(o) == "verified").count();
        assert_eq!(proved, all, "{file}: {report}");
    }
}
