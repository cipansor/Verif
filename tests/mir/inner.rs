//! Items that are declared in a function, which have the name of the function and of its type in
//! front of theirs and nothing else to do with either.

use crate::support::sorted;

/// Each has a name that the type has too, and is not that.
#[test]
fn what_a_method_has_in_it_is_not_what_its_type_has() {
    sorted(
        r#"
pub struct V<T>(pub T);
impl<T> V<T> {
    pub const K: u8 = 1;
    pub fn get(&self) -> u8 { 1 }
    pub fn helper() -> u8 { 1 }
    /// ensures: ret == 2
    pub fn method() -> u8 {
        struct In<A>(A);
        impl<A> In<A> { fn get(&self) -> u8 { 2 } }
        In(3u8).get()
    }
    /// ensures: ret == 1
    pub fn method_cannot_prove_this() -> u8 {
        struct In<A>(A);
        impl<A> In<A> { fn get(&self) -> u8 { 2 } }
        In(3u8).get()
    }
    /// ensures: ret == 2
    pub fn constant() -> u8 { const K: u8 = 2; K }
    /// ensures: ret == 1
    pub fn constant_cannot_prove_this() -> u8 { const K: u8 = 2; K }
    /// ensures: ret == 2
    pub fn of_the_type() -> u8 { const K: u8 = 1; K + Self::K }
    /// ensures: ret == 2
    pub fn variable() -> u8 { static K: u8 = 2; K }
    /// ensures: ret == 1
    pub fn variable_cannot_prove_this() -> u8 { static K: u8 = 2; K }
    /// ensures: ret == 2
    pub fn function() -> u8 { fn helper() -> u8 { 2 } helper() }
    /// ensures: ret == 1
    pub fn function_cannot_prove_this() -> u8 { fn helper() -> u8 { 2 } helper() }
    /// ensures: ret == 5
    pub fn pointer(x: Option<u8>) -> u8 {
        fn helper(_: u8) -> u8 { 4 }
        fn one<A>(_: A) -> u8 { 1 }
        let f: fn(u8) -> u8 = one::<u8>;
        x.map(helper).unwrap_or(4) + f(1)
    }
    /// ensures: ret == 3
    pub fn in_a_closure(x: u8) -> u8 {
        let f = |y: u8| { fn helper() -> u8 { 2 } const K: u8 = 1; helper() + K + y / 255 };
        f(x / 2)
    }
    /// ensures: ret == 7
    pub fn further_in() -> u8 {
        struct In<A>(A);
        impl<A> In<A> {
            fn helper() -> u8 { fn helper() -> u8 { 4 } const K: u8 = 3; helper() + K }
        }
        In::<u8>::helper()
    }
    /// ensures: ret == 1 + b as u8
    pub fn sides(b: bool) -> u8 {
        enum Side { L, R }
        match if b { Side::R } else { Side::L } { Side::L => 1, Side::R => 2 }
    }
    /// ensures: ret == 2
    pub fn sides_cannot_prove_this(b: bool) -> u8 {
        enum Side { L, R }
        match if b { Side::R } else { Side::L } { Side::L => 1, Side::R => 2 }
    }
    /// ensures: ret == 39
    pub fn texts() -> usize {
        fn w() -> usize { 2 }
        w() + "V::<T>::texts::w()".len() + "\"<V<T> as Tr>::t::w".len()
    }
}
"#,
    );
}

/// The same method for two types, or for one type with other arguments, and for a trait that is
/// implemented more than once.
#[test]
fn each_implementation_has_what_is_in_it() {
    sorted(
        r#"
pub mod a { pub struct D<T>(pub T); }
pub mod b { pub struct D<T>(pub T); }
pub mod c {
    impl<T> crate::a::D<T> {
        /// ensures: ret == 5
        pub fn moved() -> u8 { fn w() -> u8 { 5 } w() }
    }
    impl<T> crate::b::D<T> {
        /// ensures: ret == 5
        pub fn moved_cannot_prove_this() -> u8 { fn w() -> u8 { 6 } w() }
    }
}
pub struct E<T>(pub T);
impl E<u8> {
    pub fn w() -> u8 { fn w() -> u8 { 5 } const K: u8 = 1; w() + K }
}
impl E<u16> {
    pub fn w() -> u8 { fn w() -> u8 { 6 } const K: u8 = 2; w() + K }
}
/// ensures: ret == 68
pub fn arguments() -> u8 { E::<u8>::w() * 10 + E::<u16>::w() }
/// ensures: ret == 66
pub fn arguments_cannot_prove_this() -> u8 { E::<u8>::w() * 10 + E::<u16>::w() }

pub struct F(pub u8);
impl From<u8> for F { fn from(x: u8) -> F { const K: u8 = 1; F(K + x / 255) } }
impl From<bool> for F { fn from(_: bool) -> F { const K: u8 = 2; F(K) } }
/// ensures: ret == 21
pub fn traits() -> u8 { F::from(true).0 * 10 + F::from(3u8).0 }
/// ensures: ret == 12
pub fn traits_cannot_prove_this() -> u8 { F::from(true).0 * 10 + F::from(3u8).0 }

pub trait Q { fn q(&self) -> u8 { fn w() -> u8 { 1 } w() } }
impl<T> Q for [T] { fn q(&self) -> u8 { fn w() -> u8 { 2 } w() } }
impl<T> Q for &T { fn q(&self) -> u8 { fn w() -> u8 { 3 } w() } }
impl<T> Q for (T, u8) { fn q(&self) -> u8 { fn w() -> u8 { 4 } w() } }
impl Q for u8 {}
/// ensures: ret == 2341
pub fn kinds(a: &[u8]) -> u16 {
    <[u8] as Q>::q(a) as u16 * 1000 + <&u8 as Q>::q(&&1u8) as u16 * 100
        + (1u8, 1u8).q() as u16 * 10 + 1u8.q() as u16
}
/// ensures: ret == 2431
pub fn kinds_cannot_prove_this(a: &[u8]) -> u16 {
    <[u8] as Q>::q(a) as u16 * 1000 + <&u8 as Q>::q(&&1u8) as u16 * 100
        + (1u8, 1u8).q() as u16 * 10 + 1u8.q() as u16
}
"#,
    );
}

/// What cleans up behind a method is often declared in it.
#[test]
fn a_guard_that_a_method_declares() {
    sorted(
        r#"
pub struct Held { data: [u8; 4], len: usize }
impl Drop for Held { fn drop(&mut self) { let _ = self.data[self.len % 4]; } }
pub struct Drain<'a> { of: &'a mut Held, n: usize }
impl<'a> Drop for Drain<'a> {
    fn drop(&mut self) {
        struct Guard<'r, 'a, T>(&'r mut Drain<'a>, T);
        impl<'r, 'a, T> Drop for Guard<'r, 'a, T> {
            fn drop(&mut self) { self.0.of.len = self.0.n; }
        }
        let _g = Guard(self, 3u8);
    }
}
/// ensures: ret == 3
pub fn drained() -> usize {
    let mut h = Held { data: [1; 4], len: 4 };
    drop(Drain { of: &mut h, n: 3 });
    h.len
}
/// ensures: ret == 4
pub fn drained_cannot_prove_this() -> usize {
    let mut h = Held { data: [1; 4], len: 4 };
    drop(Drain { of: &mut h, n: 3 });
    h.len
}
impl Held {
    /// ensures: self.len == 1
    pub fn guarded(&mut self) {
        struct Guard<'a>(&'a mut Held);
        impl Drop for Guard<'_> { fn drop(&mut self) { self.0.len = 1; } }
        let g = Guard(self);
        g.0.len = 2;
    }
    /// ensures: self.len == 2
    pub fn guarded_cannot_prove_this(&mut self) {
        struct Guard<'a>(&'a mut Held);
        impl Drop for Guard<'_> { fn drop(&mut self) { self.0.len = 1; } }
        let g = Guard(self);
        g.0.len = 2;
    }
}
pub struct V<T> { pub len: usize, pub x: T }
impl<T> Drop for V<T> { fn drop(&mut self) {} }
impl<T: Copy> V<T> {
    pub fn alike(&self, n: usize) {
        struct Guard<T> { len: usize, x: T }
        impl<T> Drop for Guard<T> { fn drop(&mut self) { assert!(self.len < 100 || self.len > 9); } }
        let _g = Guard { len: n, x: self.x };
    }
    pub fn alike_cannot_prove_this(&self, n: usize) {
        struct Guard_cannot_prove_this<T> { len: usize, x: T }
        impl<T> Drop for Guard_cannot_prove_this<T> {
            fn drop(&mut self) { assert!(self.len < 100); }
        }
        let _g = Guard_cannot_prove_this { len: n, x: self.x };
    }
}
"#,
    );
}
