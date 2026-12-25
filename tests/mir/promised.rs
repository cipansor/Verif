//! Which `impl` a type parameter, a `dyn Tr` or an associated type has a trait by. The caller
//! of `fn f<T: Tr>()` says that, and an `impl<U: Copy> Tr for U` in the crate is one of those
//! that it can pick from.

use crate::support::{none_is_proved, told_apart};

/// Two types with a trait: every one that is `Copy`, and one that is not.
const TWO: &str = r#"
pub trait Q { fn q(&self) -> u8; }
impl<U: Copy> Q for U { fn q(&self) -> u8 { 0 } }
pub struct B(pub String);
impl Q for B { fn q(&self) -> u8 { 1 } }
"#;

fn with_two(rest: &str) -> String {
    format!("{TWO}{rest}")
}

/// The body of the `impl` for any `U: Copy` was run for a type that whoever calls the function
/// picks, and for the one behind a `dyn`. Each of these gives a 1 for a `B`.
#[test]
fn an_impl_for_any_type_is_not_that_of_a_type_which_is_not_known() {
    none_is_proved(&with_two(
        r#"
/// ensures: ret == 0
pub fn of_a_parameter<T: Q + ?Sized>(d: &T) -> u8 { d.q() }
/// ensures: ret == 0
pub fn of_an_impl(d: &impl Q) -> u8 { d.q() }
/// ensures: ret == 0
pub fn of_a_dyn(d: &dyn Q) -> u8 { d.q() }
/// ensures: ret == 0
pub fn of_a_box(d: Box<dyn Q>) -> u8 { d.q() }
/// ensures: ret == 0
pub fn of_a_mut(d: &mut dyn Q) -> u8 { d.q() }
/// ensures: ret == 0
pub fn of_a_dyn_with_more(d: &(dyn Q + Send)) -> u8 { d.q() }
/// ensures: ret == 0
pub fn with_a_lifetime<'a, T: 'a + Q>(d: &'a T) -> u8 { d.q() }
/// ensures: ret == 0
pub fn of_an_element<T: Q>(v: &Vec<T>) -> u8 { if v.len() > 0 { v[0].q() } else { 0 } }
/// ensures: ret == 0
pub fn in_a_closure<T: Q>(t: &T) -> u8 { let f = |x: &T| x.q(); f(t) }
/// ensures: ret == 0
pub fn as_a_function<T: Q>(t: Option<T>) -> u8 { t.as_ref().map(T::q).unwrap_or(0) }

fn inner<U: Q + ?Sized>(u: &U) -> u8 { u.q() }
/// ensures: ret == 0
pub fn one_call_down<T: Q>(x: &T) -> u8 { inner(x) }
/// ensures: ret == 0
pub fn a_dyn_one_call_down(x: &dyn Q) -> u8 { inner(x) }

macro_rules! made {
    ($n:ident) => {
        /// ensures: ret == 0
        pub fn $n<T: Q>(t: &T) -> u8 { t.q() }
    };
}
made!(by_a_macro);

pub trait Whole { fn whole(&self) -> u8; }
impl<T: Q + ?Sized> Whole for T { fn whole(&self) -> u8 { self.q() } }
/// ensures: ret == 0
pub fn through_another_impl(d: &dyn Q) -> u8 { d.whole() }
"#,
    ));
}

/// The promise need not be that `T: Q` in the function's own bounds.
#[test]
fn a_trait_is_promised_in_many_ways() {
    none_is_proved(&with_two(
        r#"
pub struct W<T>(pub T);
impl<T: Copy> Q for W<T> { fn q(&self) -> u8 { 0 } }
impl Q for W<B> { fn q(&self) -> u8 { 1 } }

/// ensures: ret == 0
pub fn of_a_type_with_it<T>(x: &W<T>) -> u8 where W<T>: Q { x.q() }
/// ensures: ret == 0
pub fn for_any_lifetime<T>(x: &W<T>) -> u8 where for<'a> W<T>: Q { x.q() }

impl<T> W<T> {
    /// ensures: ret == 0
    pub fn of_the_outer_one(&self, t: &T) -> u8 where T: Q { t.q() }
}
impl<T> W<T> where T: Q {
    /// ensures: ret == 0
    pub fn of_the_whole_impl(&self) -> u8 { self.0.q() }
}

pub trait R {
    fn r(&self) -> u8;
    /// ensures: ret == 0
    fn provided(&self) -> u8 { self.r() }
}
impl<U: Copy> R for U { fn r(&self) -> u8 { 0 } }
impl R for B { fn r(&self) -> u8 { 1 } }

pub trait Down: Q { fn down(&self) -> u8 { self.q() } }
impl Down for B {}
/// ensures: ret == 0
pub fn by_what_it_asks_for<T: Down>(x: &T) -> u8 { x.q() }
/// ensures: ret == 0
pub fn by_what_a_dyn_asks_for(x: &dyn Down) -> u8 { x.q() }
pub trait Below where Self: Q {}
impl Below for B {}
/// ensures: ret == 0
pub fn by_its_where(x: &dyn Below) -> u8 { x.q() }

pub trait V { fn v(self) -> u8; }
impl<U: Copy> V for U { fn v(self) -> u8 { 0 } }
/// ensures: ret == 0
pub fn of_a_reference<T>(t: &T) -> u8 where for<'a> &'a T: V { t.v() }

pub trait L<'x> { fn l(&self) -> u8; }
impl<'x, U: Copy> L<'x> for U { fn l(&self) -> u8 { 0 } }
impl<'x> L<'x> for B { fn l(&self) -> u8 { 1 } }
pub trait Longer: for<'x> L<'x> {}
/// ensures: ret == 0
pub fn of_every_lifetime<T: Longer>(t: &T) -> u8 { t.l() }
"#,
    ));
}

/// What is asked of an associated type is in its trait, or in a bound of another shape. Here the
/// other type with the trait is in a crate that uses this one.
#[test]
fn a_trait_is_promised_of_an_associated_type() {
    none_is_proved(
        r#"
pub trait Q { fn q(&self) -> u8; }
impl<U: Copy> Q for U { fn q(&self) -> u8 { 0 } }

pub trait Has { type It: Q; fn it(&self) -> Self::It; }
/// ensures: ret == 0
pub fn by_its_trait<H: Has>(h: &H) -> u8 { h.it().q() }
/// ensures: ret == 0
pub fn inside_a_bound<I: Iterator<Item: Q>>(mut i: I) -> u8 {
    match i.next() { Some(x) => x.q(), None => 0 }
}
/// ensures: ret == 0
pub fn in_a_where<I: Iterator>(mut i: I) -> u8 where I::Item: Q {
    match i.next() { Some(x) => x.q(), None => 0 }
}
/// ensures: ret == 0
pub fn of_a_parameter<T: Q>(x: &T) -> u8 { x.q() }
"#,
    );
}

/// It is not only the methods that an `impl` has.
#[test]
fn a_constant_a_type_and_a_conversion_are_of_an_impl_too() {
    none_is_proved(&with_two(
        r#"
pub trait K { const K: u8; type O; fn k(&self) -> u8 { Self::K } }
impl<U: Copy> K for U { const K: u8 = 1; type O = u8; }
impl K for B { const K: u8 = 2; type O = u16; }
/// ensures: ret == 1
pub fn a_constant<T: K>(_x: &T) -> u8 { T::K }
/// ensures: ret == 1
pub fn a_constant_in_a_method<T: K>(x: &T) -> u8 { x.k() }
/// ensures: ret <= 1
pub fn a_type<T: K>(_x: &T) -> usize { std::mem::size_of::<T::O>() }

pub struct N(pub u8);
impl<U: Copy> From<U> for N { fn from(_: U) -> N { N(0) } }
impl From<B> for N { fn from(_: B) -> N { N(1) } }
/// ensures: ret.0 == 0
pub fn into<T: Into<N>>(x: T) -> N { x.into() }
/// ensures: ret.0 == 0
pub fn from<T>(x: T) -> N where N: From<T> { N::from(x) }

pub trait P<X> { fn p(&self) -> u8 { 5 } }
impl<U: Copy, X> P<X> for U {}
impl P<u8> for B { fn p(&self) -> u8 { 6 } }
/// ensures: ret == 5
pub fn with_an_argument(d: &dyn P<u8>) -> u8 { d.p() }
"#,
    ));
}

/// Where the compiler had only the `impl`s to go by, the one that it took is known.
#[test]
fn an_impl_that_the_compiler_settled_on_is_the_one() {
    told_apart(&with_two(
        r#"
/// ensures: ret == 0
pub fn of_a_copy<T: Copy>(x: T) -> u8 { x.q() }
/// ensures: ret == 1
pub fn of_a_copy_cannot_prove_this<T: Copy>(x: T) -> u8 { x.q() }

/// ensures: ret == 0
pub fn of_a_number(x: u8) -> u8 { x.q() }
/// ensures: ret == 1
pub fn of_the_other(x: &B) -> u8 { x.q() }
/// ensures: ret == 0
pub fn of_the_other_cannot_prove_this(x: &B) -> u8 { x.q() }

/// ensures: ret == 0
pub fn of_a_reference_to_a_dyn(x: &&dyn Q) -> u8 { <&dyn Q as Q>::q(x) }

fn inner<U: Q>(u: &U) -> u8 { u.q() }
/// ensures: ret == 0
pub fn one_call_down<T: Copy>(x: &T) -> u8 { inner(x) }
/// ensures: ret == 1
pub fn one_call_down_cannot_prove_this<T: Copy>(x: &T) -> u8 { inner(x) }

pub struct W<T>(pub T);
impl<T: Q> Q for W<T> { fn q(&self) -> u8 { self.0.q() } }
/// ensures: ret == 0
pub fn inside<T: Copy>(x: &W<T>) -> u8 { x.q() }
/// ensures: ret == 1
pub fn inside_cannot_prove_this<T: Copy>(x: &W<T>) -> u8 { x.q() }

pub trait Any { fn any(&self) -> u8; }
impl<T: ?Sized> Any for T { fn any(&self) -> u8 { 8 } }
/// ensures: ret == 8
pub fn of_every_type(d: &dyn Q) -> u8 { d.any() }
/// ensures: ret == 0
pub fn of_every_type_cannot_prove_this(d: &dyn Q) -> u8 { d.any() }
pub struct N(pub u8);
impl<U: Copy> From<U> for N { fn from(_: U) -> N { N(0) } }
/// ensures: ret.0 == 0
pub fn from<T: Copy>(x: T) -> N { N::from(x) }
/// ensures: ret.0 == 1
pub fn from_cannot_prove_this<T: Copy>(x: T) -> N { N::from(x) }

mod own {
    pub trait Tr { fn tr(&self) -> u8; }
    impl<U: Copy> Tr for U { fn tr(&self) -> u8 { 5 } }
}
/// ensures: ret == 5
pub(crate) fn of_the_only_impl<T: own::Tr>(x: &T) -> u8 { own::Tr::tr(x) }
/// ensures: ret == 4
pub(crate) fn of_the_only_impl_cannot_prove_this<T: own::Tr>(x: &T) -> u8 { own::Tr::tr(x) }
"#,
    ));
}

/// What is behind a `dyn Tr` that was made of a reference right here is known, and only what
/// comes with `Tr` goes there.
#[test]
fn a_dyn_that_was_made_here_does_as_what_it_was_made_of() {
    told_apart(
        r#"
pub trait Up { fn up(&self) -> u8; }
pub trait R: Up { fn r(&self) -> u8; }
pub struct A(pub u8);
#[repr(transparent)]
pub struct B(pub A);
impl Up for A { fn up(&self) -> u8 { 5 } }
impl Up for B { fn up(&self) -> u8 { 6 } }
impl R for A { fn r(&self) -> u8 { 1 } }
impl R for B { fn r(&self) -> u8 { 2 } }

spec! { ensures: ret == 1 }
pub fn one(a: &A) -> u8 { let d: &dyn R = a; d.r() }
spec! { ensures: ret == 2 }
pub fn one_cannot_prove_this(a: &A) -> u8 { let d: &dyn R = a; d.r() }
spec! { ensures: ret == 5 }
pub fn above(a: &A) -> u8 { let d: &dyn R = a; d.up() }
spec! { ensures: ret == 6 }
pub fn above_cannot_prove_this(a: &A) -> u8 { let d: &dyn R = a; d.up() }
spec! { ensures: ret == if c { 1 } else { 2 } }
pub fn either(a: &A, b: &B, c: bool) -> u8 { let d: &dyn R = if c { a } else { b }; d.r() }
spec! { ensures: ret == 1 }
pub fn either_cannot_prove_this(a: &A, b: &B, c: bool) -> u8 {
    let d: &dyn R = if c { a } else { b };
    d.r()
}
spec! { ensures: ret == 12 }
pub fn a_part(b: &B) -> u8 { let (d, e): (&dyn R, &dyn R) = (&b.0, b); 10 * d.r() + e.r() }
spec! { ensures: ret == 11 }
pub fn a_part_cannot_prove_this(b: &B) -> u8 {
    let (d, e): (&dyn R, &dyn R) = (&b.0, b);
    10 * d.r() + e.r()
}
spec! { ensures: ret == 2 }
pub fn by_a_raw_pointer(a: &A) -> u8 {
    let p = a as *const A as *const B as *const dyn R;
    unsafe { &*p }.r()
}
spec! { ensures: ret == 1 }
pub fn by_a_raw_pointer_cannot_prove_this(a: &A) -> u8 {
    let p = a as *const A as *const B as *const dyn R;
    unsafe { &*p }.r()
}
fn through<T: R>(t: &T) -> u8 { let d: &dyn R = t; d.r() }
spec! { ensures: ret == 12 }
pub fn in_a_generic_function(a: &A, b: &B) -> u8 { 10 * through(a) + through(b) }
spec! { ensures: ret == 11 }
pub fn in_a_generic_function_cannot_prove_this(a: &A, b: &B) -> u8 { 10 * through(a) + through(b) }

pub trait Own { fn own(&self) -> u8; }
impl Own for A { fn own(&self) -> u8 { 3 } }
impl Own for dyn R { fn own(&self) -> u8 { 4 } }
spec! { ensures: ret == 4 }
pub fn of_the_dyn_itself(a: &A) -> u8 { let d: &(dyn R + 'static) = a; d.own() }
spec! { ensures: ret == 3 }
pub fn of_the_dyn_itself_cannot_prove_this(a: &A) -> u8 {
    let d: &(dyn R + 'static) = a;
    d.own()
}
"#,
    );
}

/// One place can be that of two types, one after the other.
#[test]
fn a_dyn_of_a_place_that_two_types_had_is_not_known() {
    none_is_proved(
        r#"
pub trait R { fn r(&self) -> u8; }
#[repr(transparent)] pub struct A(pub u8);
#[repr(transparent)] pub struct B(pub A);
impl R for A { fn r(&self) -> u8 { 1 } }
impl R for B { fn r(&self) -> u8 { 2 } }
spec! { ensures: ret == 1 }
pub fn both(a: &A) -> u8 {
    let first: &dyn R = a;
    let x = first.r();
    let second = unsafe { &*(a as *const A as *const B as *const dyn R) };
    if x == 1 { second.r() } else { 1 }
}
"#,
    );
}
