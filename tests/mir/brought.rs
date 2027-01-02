//! Code that whoever calls a function brings along: the methods of a type parameter, what is
//! behind a `dyn`, and a function that is an argument. It can do whatever its type lets it, and
//! a proof says of which it is taken that it does not panic.

use crate::support::{none_is_proved, pick, sorted, told_apart, verify_all_src, verify_src};
use verif::mir::verify::FnOutcome;

/// What a proof hangs on, as the report calls it.
fn hangs_on(outcomes: &[(String, FnOutcome)], name: &str) -> Vec<String> {
    match pick(outcomes, name) {
        FnOutcome::Verified { as_long_as, .. } => as_long_as.clone(),
        o => panic!("`{name}` has to be verified, got: {o}"),
    }
}

/// A closure can give back any value of its type each time, and nothing else is known of it. As
/// it promises nothing, what is found with one is a counterexample.
#[test]
fn a_function_that_is_given_can_give_anything() {
    told_apart(
        r#"
/// ensures: ret <= 200
pub fn capped<F: Fn(u8) -> u8>(f: F, x: u8) -> u8 {
    let y = f(x);
    if y > 200 { 200 } else { y }
}

/// ensures: ret <= 199
pub fn capped_cannot_prove_this<F: Fn(u8) -> u8>(f: F, x: u8) -> u8 {
    let y = f(x);
    if y > 200 { 200 } else { y }
}

/// ensures: ret
pub fn twice_cannot_prove_this<F: Fn() -> u8>(f: F) -> bool {
    f() == f()
}

/// ensures: ret <= 127
pub fn by_impl(f: impl FnOnce() -> u8) -> u8 {
    f() / 2
}

/// ensures: ret <= 126
pub fn by_impl_cannot_prove_this(f: impl FnOnce() -> u8) -> u8 {
    f() / 2
}

/// ensures: ret >= 1
pub fn by_pointer(f: fn(u8) -> u8) -> u8 {
    f(3).max(1)
}

/// ensures: ret >= 2
pub fn by_pointer_cannot_prove_this(f: fn(u8) -> u8) -> u8 {
    f(3).max(1)
}

/// ensures: ret.is_some() == o.is_some()
pub fn in_the_library<F: Fn(u8) -> u8>(o: Option<u8>, f: F) -> Option<u8> {
    o.map(f)
}

/// ensures: ret == o
pub fn in_the_library_cannot_prove_this<F: Fn(u8) -> u8>(o: Option<u8>, f: F) -> Option<u8> {
    o.map(f)
}

/// ensures: ret <= n
pub fn counted<F: Fn(u32) -> bool>(f: F, n: u32) -> u32 {
    let mut s = 0;
    for i in 0..n {
        if f(i) {
            s += 1;
        }
    }
    s
}

/// ensures: ret < n || n == 0
pub fn counted_cannot_prove_this<F: Fn(u32) -> bool>(f: F, n: u32) -> u32 {
    let mut s = 0;
    for i in 0..n {
        if f(i) {
            s += 1;
        }
    }
    s
}
"#,
    );
}

/// What it gives back overflows, and the report says for which value.
#[test]
fn a_counterexample_says_what_a_function_gave() {
    let Some(o) =
        verify_src("f", "/// ensures: true\npub fn f(g: impl Fn(u8) -> u8) -> u8 { g(1) + 1 }")
    else {
        return;
    };
    assert!(matches!(&o, FnOutcome::Failed { detail, .. } if detail == "g(..) = 255"), "got: {o}");
}

/// It can write whatever it gets a `&mut` of, wherever that is in what it is given, and nothing
/// else.
#[test]
fn what_is_given_is_changed_and_nothing_else() {
    told_apart(
        r#"
/// ensures: ret == *x && *y == old(*y)
pub fn one<F: FnMut(&mut u32)>(mut f: F, x: &mut u32, y: &mut u32) -> u32 {
    f(x);
    *x
}

/// ensures: ret == old(*x)
pub fn one_cannot_prove_this<F: FnMut(&mut u32)>(mut f: F, x: &mut u32) -> u32 {
    f(x);
    *x
}

/// ensures: ret == 0
pub fn behind_a_dyn_cannot_prove_this(f: &mut dyn FnMut(&mut u32)) -> u32 {
    let mut n = 0;
    f(&mut n);
    n
}

/// ensures: ret == 0
pub fn by_pointer_cannot_prove_this(f: fn(&mut u32)) -> u32 {
    let mut n = 0;
    f(&mut n);
    n
}

/// ensures: ret == 0
pub fn in_an_option_cannot_prove_this(f: Option<Box<dyn Fn(&mut u32)>>) -> u32 {
    let mut n = 0;
    if let Some(f) = f {
        f(&mut n);
    }
    n
}

/// ensures: xs.len() == old(xs.len())
pub fn a_slice_stays_as_long<F: Fn(&mut [u8])>(f: F, xs: &mut [u8]) {
    f(xs)
}

/// ensures: xs.len() == old(xs.len())
pub fn a_vec_does_not_cannot_prove_this<F: Fn(&mut Vec<u8>)>(f: F, xs: &mut Vec<u8>) {
    f(xs)
}

/// requires: xs.len() == 4
/// ensures: xs[0] == old(xs[0])
pub fn a_part<F: Fn(&mut [u8])>(f: F, xs: &mut [u8]) {
    f(&mut xs[1..3])
}

/// requires: xs.len() == 4
/// ensures: xs[1] == old(xs[1])
pub fn a_part_cannot_prove_this<F: Fn(&mut [u8])>(f: F, xs: &mut [u8]) {
    f(&mut xs[1..3])
}

/// ensures: ret == 0
pub fn in_a_loop_cannot_prove_this<F: FnMut(&mut u32)>(mut f: F, n: u32) -> u32 {
    let mut s = 0;
    for _ in 0..n {
        f(&mut s);
    }
    s
}

/// ensures: ret == x
pub fn a_shared_one<F: Fn(&u32)>(f: F, x: u32) -> u32 {
    f(&x);
    x
}
"#,
    );
}

/// The same of a method, of which its trait may promise what is not known here: nothing false
/// is proved, and where it hangs on that, nothing is refuted either.
#[test]
fn a_method_of_a_type_parameter_can_do_anything() {
    let trait_ = r#"
pub struct Two { pub a: u32, pub b: u32 }
pub struct Guard<'a> { pub at: &'a mut u32 }
pub trait Tr {
    type Lock<'a>;
    fn take(&mut self, x: &mut u32);
    fn view(&self, x: &u32);
    fn pair(&self, x: (&mut u32, u8));
    fn opt(&self, x: Option<&mut u32>);
    fn lock<'a>(&self, x: &'a mut u32) -> Self::Lock<'a>;
    fn guard<'a>(&self, x: &'a mut u32) -> Guard<'a>;
    fn pick<'a>(&self, x: &'a mut Two) -> &'a mut u32;
    fn all(&self, x: &mut [&mut u32]);
    fn boxed(&self, x: &mut Option<Box<u32>>);
    fn turn<'a>(&self, x: &mut &'a u32);
    fn see<'a>(&self, x: &'a u32) -> &'a u32;
    fn calls(&self, f: &mut dyn FnMut(u32));
    fn goes_over<I: Iterator<Item = u32>>(&self, i: I);
    fn raw(&self, p: *mut u32);
}
"#;
    let of = |rest: &str| format!("{trait_}{rest}");
    told_apart(&of(r#"
/// ensures: ret == old(*x)
pub fn only_seen<T: Tr>(t: &T, x: &mut u32) -> u32 { t.view(x); *x }

/// ensures: ret == *x
pub fn given_back<T: Tr>(t: &T, x: &u32) -> u32 { t.see(x); *x }

/// ensures: *y == old(*y)
pub fn another<T: Tr>(t: &mut T, x: &mut u32, y: &mut u32) { t.take(x) }
"#));
    none_is_proved(&of(r#"
/// ensures: ret == old(*x)
pub fn taken<T: Tr>(t: &mut T, x: &mut u32) -> u32 { t.take(x); *x }
/// ensures: ret == old(*x)
pub fn in_a_pair<T: Tr>(t: &T, x: &mut u32) -> u32 { t.pair((x, 1)); *x }
/// ensures: ret == old(*x)
pub fn in_an_option<T: Tr>(t: &T, x: &mut u32) -> u32 { t.opt(Some(x)); *x }
/// ensures: ret == old(*x)
pub fn until_it_is_dropped<T: Tr>(t: &T, x: &mut u32) -> u32 { { let _g = t.lock(x); } *x }
/// ensures: ret == old(*x)
pub fn through_what_it_gives<T: Tr>(t: &T, x: &mut u32) -> u32 { { *t.guard(x).at = 5; } *x }
/// ensures: x.a == old(x.a)
pub fn one_of_two<T: Tr>(t: &T, x: &mut Two) { *t.pick(x) = 5; }
/// ensures: *x == old(*x)
pub fn in_a_row<T: Tr>(t: &T, x: &mut u32, y: &mut u32) { t.all(&mut [x, y]) }
/// ensures: ret == 1
pub fn in_a_box<T: Tr>(t: &T) -> u32 {
    let mut o = Some(Box::new(1));
    t.boxed(&mut o);
    o.map_or(1, |b| *b)
}
/// ensures: ret == 0
pub fn where_it_leads<T: Tr>(t: &T) -> u32 { let a = 0; let mut r = &a; t.turn(&mut r); *r }
/// ensures: ret == *x
pub fn what_it_shows<T: Tr>(t: &T, x: &u32) -> u32 { *t.see(x) }
/// ensures: ret == 0
pub fn by_a_closure<T: Tr>(t: &T) -> u32 { let mut n = 0; t.calls(&mut |x| n = x); n }
/// ensures: ret == 0
pub fn by_an_iterator<T: Tr>(t: &T, v: &[u32]) -> u32 {
    let mut n = 0;
    t.goes_over(v.iter().map(|x| { n = *x; *x }));
    n
}
/// ensures: ret == 0
pub fn by_a_raw_pointer<T: Tr>(t: &T) -> u32 { let mut n = 0; t.raw(&raw mut n); n }
"#));
}

/// The library's own traits, of a type that is not known.
#[test]
fn what_the_library_asks_of_a_type_parameter() {
    told_apart(
        r#"
/// ensures: ret.len() == xs.len()
pub fn all<T: Clone>(xs: &[T]) -> Vec<T> { xs.to_vec() }
/// ensures: ret.len() == xs.len() + 1
pub fn all_cannot_prove_this<T: Clone>(xs: &[T]) -> Vec<T> { xs.to_vec() }

/// ensures: ret.is_some() == x.is_some()
pub fn cloned<T: Clone>(x: &Option<T>) -> Option<T> { x.clone() }
/// ensures: ret.is_some()
pub fn cloned_cannot_prove_this<T: Clone>(x: &Option<T>) -> Option<T> { x.clone() }

/// ensures: xs.len() == 0
pub fn cleared<T>(xs: &mut Vec<T>) { xs.clear() }
/// ensures: xs.len() == 1
pub fn cleared_cannot_prove_this<T>(xs: &mut Vec<T>) { xs.clear() }

/// ensures: ret.is_some() == (i < xs.len())
pub fn at<T: Clone>(xs: &[T], i: usize) -> Option<T> { xs.get(i).cloned() }
/// ensures: ret.is_some()
pub fn at_cannot_prove_this<T: Clone>(xs: &[T], i: usize) -> Option<T> { xs.get(i).cloned() }
"#,
    );
    none_is_proved(
        r#"
/// ensures: ret
pub fn itself<T: PartialEq>(a: T) -> bool { a == a }
/// ensures: ret
pub fn a_clone<T: Clone + PartialEq>(a: Vec<T>) -> bool { a.clone() == a }
/// ensures: ret == a
pub fn each_time<T: Clone + Into<u32>>(t: T, a: u32) -> u32 {
    let b: u32 = t.clone().into();
    if a == b { b } else { t.into() }
}
/// ensures: ret == 0
pub fn a_sum<T: std::ops::Add<Output = u8>>(a: T, b: T) -> u8 { a + b }
/// ensures: true
pub fn a_byte<T: AsRef<[u8]>>(t: T) -> u8 { t.as_ref()[0] }
"#,
    );
}

/// What is dropped with a value of a type parameter is not here. What is dropped beside it is.
#[test]
fn a_drop_of_a_type_parameter_hides_no_other() {
    let own = "pub struct Own(pub u8);
impl Drop for Own { fn drop(&mut self) { assert!(self.0 != 7); } }
pub struct Mixed<T> { pub own: Own, pub t: T }
";
    told_apart(&format!(
        "{own}
/// ensures: true
pub fn alone<T>(_x: T) {{}}
/// ensures: true
pub fn both_cannot_prove_this<T>(_m: Mixed<T>) {{}}
/// requires: m.own.0 < 7
/// ensures: true
pub fn both<T>(m: Mixed<T>) {{}}
/// requires: xs.len() == 2 && xs[0].own.0 < 7
/// ensures: true
pub fn each_cannot_prove_this<T>(xs: Vec<Mixed<T>>) {{}}
/// ensures: ret
pub fn always_the_same<T>() -> bool {{
    std::mem::needs_drop::<T>() == std::mem::needs_drop::<T>()
}}
/// ensures: ret
pub fn one_that_has_a_drop_cannot_prove_this<T>() -> bool {{ std::mem::needs_drop::<T>() }}
/// ensures: !ret
pub fn one_that_has_none_cannot_prove_this<T>() -> bool {{ std::mem::needs_drop::<T>() }}
"
    ));
}

/// A proof says what it hangs on, and so does one that is from the cache or of a crate's own
/// few types.
#[test]
fn a_proof_names_the_code_that_is_not_here() {
    let Some(outcomes) = verify_all_src(
        r#"
/// ensures: true
pub fn add<T: std::ops::Add<Output = T> + Clone>(a: &T, b: T) -> T { a.clone() + b }
/// ensures: true
pub fn call<F: Fn(u8) -> u8>(f: &F) -> u8 { f(1) }
/// ensures: true
pub fn dropped<T>(x: Vec<T>) {}
/// ensures: ret == x
pub fn none<T>(x: u8) -> u8 { x }
"#,
    ) else {
        return;
    };
    let names = hangs_on(&outcomes, "add");
    assert_eq!(names.len(), 2, "{names:?}");
    assert!(names[0].contains("Add>::add") && names[1].contains("Clone>::clone"), "{names:?}");
    assert_eq!(hangs_on(&outcomes, "call"), ["`f`"]);
    assert_eq!(hangs_on(&outcomes, "dropped"), ["the drop of `Vec<T>`"]);
    assert!(hangs_on(&outcomes, "none").is_empty());
    let said = pick(&outcomes, "add").to_string();
    assert!(said.ends_with("do not panic") && said.contains(", as long as `<T as "), "{said}");
}

/// Nobody can add a type to a trait that only the crate can name, so what its methods do is
/// known, panics included.
#[test]
fn the_few_types_of_a_trait_say_more() {
    let Some(outcomes) = verify_all_src(
        r#"
mod own {
    pub trait Tr { fn get(&self) -> u8; fn less(&self) -> u8; }
    impl Tr for u8 { fn get(&self) -> u8 { *self / 2 } fn less(&self) -> u8 { *self - 1 } }
    impl Tr for bool { fn get(&self) -> u8 { 1 } fn less(&self) -> u8 { 0 } }
}
/// ensures: true
pub fn quiet<T: own::Tr>(t: T) { t.get(); }
/// ensures: true
pub fn loud<T: own::Tr>(t: T) { t.less(); }
"#,
    ) else {
        return;
    };
    assert!(hangs_on(&outcomes, "quiet").is_empty());
    let o = pick(&outcomes, "loud");
    assert!(matches!(o, FnOutcome::Failed { .. }), "`0 - 1` for a `u8`, got: {o}");
}

/// A function of the crate that is not followed is not one that was given.
#[test]
fn a_function_that_got_lost_was_not_given() {
    none_is_proved(
        r#"
fn boom(x: u8) -> u8 { x + 1 }
fn calm(x: u8) -> u8 { x }
/// ensures: true
pub fn one_of_two(c: bool, x: u8) -> u8 {
    let f: fn(u8) -> u8 = if c { boom } else { calm };
    f(x)
}
/// ensures: true
pub fn of_many(i: usize, x: u8) -> u8 {
    let f: [fn(u8) -> u8; 2] = [boom, calm];
    f[i % 2](x)
}
/// ensures: true
pub fn put_there(f: &mut fn(u8) -> u8, c: bool, x: u8) -> u8 {
    if c { *f = boom; }
    f(x)
}
/// ensures: true
pub fn passed_on<G: Fn(fn(u8) -> u8) -> u8>(g: G) -> u8 { g(boom) }
"#,
    );
}

/// What a report counts as one step.
fn counted(outcomes: &[(String, FnOutcome)], name: &str) -> Vec<String> {
    match pick(outcomes, name) {
        FnOutcome::Verified { one_step_each, .. } => one_step_each.clone(),
        o => panic!("`{name}` has to be verified, got: {o}"),
    }
}

/// How long it takes is for whoever brings it, and how often it is called is for the function.
#[test]
fn a_call_of_code_that_is_not_here_is_one_step() {
    told_apart(
        r#"
use std::ops::Add;
/// steps: 1
pub fn called<F: Fn(u8) -> u8>(x: u8, f: &F) -> u8 { f(x) }
/// steps: 0
pub fn called_cannot_prove_this<F: Fn(u8) -> u8>(x: u8, f: &F) -> u8 { f(x) }
/// steps: 1
pub fn mapped<F: Fn(u8) -> u8>(x: Option<u8>, f: F) -> Option<u8> { x.map(f) }
/// steps: if x.is_some() { 0 } else { 1 }
pub fn mapped_cannot_prove_this<F: Fn(u8) -> u8>(x: Option<u8>, f: F) -> Option<u8> { x.map(f) }
/// steps: 2 * xs.len()
pub fn copied<T: Clone>(xs: &[T]) -> Vec<T> { xs.to_vec() }
/// requires: xs.len() > 0
/// steps: 2 * xs.len() - 1
pub fn copied_cannot_prove_this<T: Clone>(xs: &[T]) -> Vec<T> { xs.to_vec() }
/// steps: old(xs.len())
pub fn cleared<T>(xs: &mut Vec<T>) { xs.clear() }
/// requires: xs.len() > 0
/// steps: old(xs.len()) - 1
pub fn cleared_cannot_prove_this<T>(xs: &mut Vec<T>) { xs.clear() }
/// steps: 0
pub fn dropped<T>(_x: T) {}
/// steps: 0
pub fn replaced<T>(x: &mut T, y: T) { *x = y }
/// steps: 0
pub fn thrown_away<T>(x: Option<T>, y: T) -> T { x.unwrap_or(y) }
/// steps: 2 * s.len()
pub fn sum<T: Add<Output = T> + Copy>(s: &[T], z: T) -> T {
    let mut t = z;
    for x in s { t = t + *x; }
    t
}
/// requires: s.len() > 0
/// steps: 2 * s.len() - 1
pub fn sum_cannot_prove_this<T: Add<Output = T> + Copy>(s: &[T], z: T) -> T {
    let mut t = z;
    for x in s { t = t + *x; }
    t
}
/// steps: 2 * a.len()
pub fn same<T: PartialEq>(a: &Vec<T>, b: &Vec<T>) -> bool { a == b }
/// steps: 10
pub fn same_cannot_prove_this<T: PartialEq>(a: &Vec<T>, b: &Vec<T>) -> bool { a == b }
/// steps: 2
pub fn pair<T: Clone>(a: &(T, Option<T>)) -> (T, Option<T>) { a.clone() }
/// steps: 1
pub fn pair_cannot_prove_this<T: Clone>(a: &(T, Option<T>)) -> (T, Option<T>) { a.clone() }
/// steps: 2 * s.len()
pub fn each<T: Clone>(s: &[T]) -> Vec<T> { s.iter().rev().cloned().collect() }
/// requires: s.len() > 0
/// steps: 2 * s.len() - 1
pub fn each_cannot_prove_this<T: Clone>(s: &[T]) -> Vec<T> { s.iter().rev().cloned().collect() }
"#,
    );
    let src = r#"
pub trait Pin { fn set(&mut self, on: bool); }
/// steps: 2 * s.len() + 1
pub fn send<P: Pin>(p: &mut P, s: &[bool], done: &dyn Fn()) { for x in s { p.set(*x); } done() }
/// steps: v.len()
pub fn eats<T>(v: Vec<T>) -> usize { v.len() }
/// ensures: true
pub fn untimed(done: &dyn Fn()) { done() }
"#;
    let Some(outcomes) = verify_all_src(src) else { return };
    assert_eq!(counted(&outcomes, "send"), ["`<P as Pin>::set`", "`done`"]);
    assert_eq!(counted(&outcomes, "eats"), ["`<T as Drop>::drop`"]);
    assert!(counted(&outcomes, "untimed").is_empty());
    let text = pick(&outcomes, "send").to_string();
    assert!(
        text.ends_with(", where each call of `<P as Pin>::set` and `done` is one step"),
        "{text}"
    );
}

/// A method that its trait has a body for goes on for as long as that does. What the function
/// wraps the code in that it was given, or gives on with a type, is its own: a contract that counts
/// the calls of it does not say how long they take.
#[test]
fn one_step_is_only_what_somebody_else_answers_for() {
    none_is_proved(
        r#"
/// steps: 1000
pub fn all<I: Iterator<Item = u8>>(it: I) -> usize { it.count() }
pub trait Has {
    fn n(&self) -> usize;
    fn each(&self) -> usize { let mut t = 0; for _ in 0..self.n() { t += 1; } t }
}
/// steps: 1000
pub fn by_the_trait<T: Has>(t: &T) -> usize { t.each() }
/// decreases: n
/// ensures: true
/// steps: 2 * (n as usize) + 9
pub fn wrapped(g: &dyn Fn(u8) -> u8, n: u32) -> u8 {
    if n == 0 { g(0) } else { wrapped(&|x| g(g(x)), n - 1) }
}
"#,
    );
    let slow = r#"
pub trait Go {
    /// ensures: true
    /// steps: 5
    fn go(&self, f: &dyn Fn(&[u8]) -> u8, s: &[u8]) -> u8;
    /// ensures: true
    /// steps: 5
    fn twice<T: Clone>(&self, t: &T);
}
pub struct Slow(Vec<u8>);
impl Clone for Slow { fn clone(&self) -> Slow { Slow(self.0.clone()) } }
/// steps: 1000
pub fn with_a_function<G: Go>(g: &G, s: &[u8]) -> u8 {
    g.go(&|s| { let mut t = 0; for x in s { t ^= *x; } t }, s)
}
/// steps: 1000
pub fn with_a_type<G: Go>(g: &G, s: &Slow) { g.twice(s) }
"#;
    none_is_proved(slow);
    told_apart(
        r#"
pub trait Go {
    /// ensures: true
    /// steps: 5
    fn go(&self, f: &dyn Fn(&[u8]) -> u8, s: &[u8]) -> u8;
    /// ensures: true
    /// steps: 5
    fn twice<T: Clone>(&self, t: &T);
}
pub struct Two;
impl Go for Two {
    fn go(&self, f: &dyn Fn(&[u8]) -> u8, s: &[u8]) -> u8 { f(s) ^ f(&[]) }
    fn twice<T: Clone>(&self, t: &T) { let _ = (t.clone(), t.clone()); }
}
/// steps: 6
pub fn given_on<G: Go>(g: &G, f: &dyn Fn(&[u8]) -> u8, s: &[u8]) -> u8 { g.go(f, s) }
/// steps: 5
pub fn given_on_cannot_prove_this<G: Go>(g: &G, f: &dyn Fn(&[u8]) -> u8, s: &[u8]) -> u8 { g.go(f, s) }
/// steps: 6
pub fn with_its_type<G: Go, T: Clone>(g: &G, t: &T) { g.twice(t) }
/// decreases: n
/// ensures: true
/// steps: 2 * (n as usize) + 9
pub fn down(g: &dyn Fn(u8) -> u8, n: u32) -> u8 { if n == 0 { g(0) } else { g(1); down(g, n - 1) } }
"#,
    );
}

/// It is given each struct with its invariant and leaves it with that. Whoever is given one that
/// has it broken for a while could rely on it.
#[test]
fn it_keeps_what_is_always_true_of_a_struct() {
    let Some(outcomes) = verify_all_src(
        r#"
/// invariant: self.len <= 8
pub struct V { len: usize, buf: [u8; 8] }
impl V {
    /// ensures: ret <= 8
    pub fn lent<F: FnOnce(&mut V)>(&mut self, f: F) -> usize { f(self); self.len }
    /// ensures: ret <= 7
    pub fn lent_cannot_prove_this<F: FnOnce(&mut V)>(&mut self, f: F) -> usize { f(self); self.len }
    /// ensures: true
    pub fn given<F: FnOnce() -> V>(f: F) -> u8 { let v = f(); v.buf[v.len.min(7)] }
    /// ensures: true
    pub fn mended<F: FnOnce(&mut V)>(&mut self, f: F) { self.len = 0; f(self); }
    /// ensures: true
    pub fn broken_cannot_prove_this<F: FnOnce(&mut V)>(&mut self, f: F) {
        self.len = 9;
        f(self);
        self.len = 0;
    }
    /// ensures: true
    pub fn shown_cannot_prove_this<F: Fn(&V)>(&mut self, f: F) { self.len = 9; f(self); self.len = 0; }
    /// ensures: true
    pub fn a_field_cannot_prove_this<F: FnOnce(&mut usize)>(&mut self, f: F) { f(&mut self.len); }
    /// ensures: true
    pub fn each<F: Fn(&mut [V])>(xs: &mut [V], f: F) -> u8 {
        f(xs);
        if xs.len() > 1 && xs[1].len > 0 { xs[1].buf[xs[1].len - 1] } else { 0 }
    }
    /// ensures: true
    pub fn last<F: FnOnce(&mut V)>(&mut self, f: F) -> u8 {
        f(self);
        if self.len > 0 { self.buf[self.len - 1] } else { 0 }
    }
}
/// ensures: true
pub fn one_that_breaks_it_cannot_prove_this(v: &mut V) -> u8 {
    let last = v.last(|v| v.len = 9);
    v.len = 0;
    last
}
/// ensures: true
pub fn one_that_does_not(v: &mut V) -> u8 {
    let last = v.last(|v| v.len = 7);
    v.len = 0;
    last
}
"#,
    ) else {
        return;
    };
    assert_eq!(outcomes.len(), 11, "{outcomes:?}");
    for (name, o) in &outcomes {
        match name.ends_with("_cannot_prove_this") {
            true => assert!(matches!(o, FnOutcome::Failed { .. }), "{name}: {o}"),
            false => assert!(o.is_verified(), "{name}: {o}"),
        }
    }
}

/// What a method gives can be a function, and its trait may say what comes of calling that. Of one
/// that the caller gave by itself nobody said anything.
#[test]
fn a_function_that_a_method_gives_can_have_a_promise() {
    let src = r#"
pub struct Held { pub f: fn(u8) -> u8 }
/// Each gives back a function that gives back at most what it is given.
pub trait Tr {
    fn pick(&self) -> fn(u8) -> u8;
    fn boxed(&self) -> Box<dyn Fn(u8) -> u8>;
    fn held(&self) -> Held;
}
/// ensures: ret <= x
pub fn picked<T: Tr>(t: &T, x: u8) -> u8 { (t.pick())(x) }
/// ensures: ret <= x
pub fn boxed<T: Tr>(t: &T, x: u8) -> u8 { (t.boxed())(x) }
/// ensures: ret <= x
pub fn held<T: Tr>(t: &T, x: u8) -> u8 { (t.held().f)(x) }
/// ensures: ret <= x
pub fn given(f: fn(u8) -> u8, x: u8) -> u8 { f(x) }
/// ensures: ret == x
pub fn unused<T: Tr>(t: &T, x: u8) -> u8 { (t.pick())(x); x }
"#;
    let Some(outcomes) = verify_all_src(src) else { return };
    for name in ["picked", "boxed", "held"] {
        let o = pick(&outcomes, name);
        let FnOutcome::Incomplete { reasons } = o else { panic!("`{name}`: {o}") };
        assert!(reasons[0].why.contains("it hangs on what `<T as Tr>::"), "`{name}`: {o}");
    }
    assert!(matches!(pick(&outcomes, "given"), FnOutcome::Failed { .. }));
    assert!(matches!(pick(&outcomes, "unused"), FnOutcome::Verified { .. }));
}

/// Others can call what the function put in a cell of theirs, and so can the function itself when
/// it gets it back from there. That is no code that somebody brought along, and it may panic.
#[test]
fn what_the_function_left_in_a_cell_is_its_own() {
    sorted(
        r#"
use std::cell::{Cell, RefCell};
use std::rc::Rc;
type F = fn(u8) -> u8;
type Held = Box<dyn Fn(u8) -> u8>;
pub trait Tr { fn go(&self, x: u8) -> u8; }
pub struct Own;
impl Tr for Own { fn go(&self, x: u8) -> u8 { 100 + x % 100 } }
pub struct Drops(pub Cell<u8>);
impl Tr for Drops { fn go(&self, x: u8) -> u8 { x } }
impl Drop for Drops {
    fn drop(&mut self) { spec! { requires: true } self.0.set(self.0.get().wrapping_add(1)); }
}
pub trait Has { fn has(&self) -> F; }

pub fn in_a_cell_is_not_known(c: &Cell<F>, g: &dyn Fn(), x: u8) -> u8 {
    c.set(|x| 200 + x);
    g();
    c.get()(x)
}
pub fn in_a_box_is_not_known(c: &Cell<Option<Held>>, g: &dyn Fn(), x: u8) -> u8 {
    c.set(Some(Box::new(|x| 200 + x)));
    g();
    match c.take() { Some(f) => f(x), None => 0 }
}
pub fn by_a_method_is_not_known(c: &Cell<Option<Box<dyn Tr>>>, g: &dyn Fn(), x: u8) -> u8 {
    c.set(Some(Box::new(Own)));
    g();
    match c.take() { Some(f) => f.go(x), None => 0 }
}
pub fn when_it_goes_is_not_known(c: &Cell<Option<Box<dyn Tr>>>, g: &dyn Fn()) {
    c.set(Some(Box::new(Drops(Cell::new(0)))));
    g();
    drop(c.take());
}
pub fn in_a_list_is_not_known(c: &RefCell<Vec<Held>>, g: &dyn Fn(), x: u8) -> u8 {
    if let Ok(mut v) = c.try_borrow_mut() { v.push(Box::new(|x| 200 + x)); }
    g();
    let r = match c.try_borrow() {
        Ok(v) => match v.first() { Some(f) => f(x), None => 0 },
        _ => 1,
    };
    r
}
pub fn by_an_rc_is_not_known(c: &Rc<Cell<F>>, g: &dyn Fn(), x: u8) -> u8 {
    let d = c.clone();
    d.set(|x| 200 + x);
    g();
    c.get()(x)
}
pub fn by_a_drop_is_not_known<T: Has>(c: &Cell<F>, t: T, x: u8) -> u8 {
    c.set(|x| 200 + x);
    drop(t);
    c.get()(x)
}
pub fn by_another_cell_is_not_known(c: &Cell<F>, d: &Cell<F>, x: u8) -> u8 {
    c.set(|x| 200 + x);
    d.get()(x)
}
/// `t` can have the same cell.
pub fn given_back_is_not_known<T: Has>(c: &Cell<F>, t: &T, x: u8) -> u8 {
    c.set(|x| 200 + x);
    t.has()(x)
}

pub fn theirs(c: &Cell<Option<Held>>, g: &dyn Fn(), x: u8) -> u8 {
    g();
    match c.take() { Some(f) => f(x), None => 0 }
}
pub fn theirs_in_a_list(c: &RefCell<Vec<Held>>, n: &Cell<u8>, g: &dyn Fn(), x: u8) -> u8 {
    n.set(n.get().wrapping_add(1));
    g();
    let r = match c.try_borrow() {
        Ok(v) => match v.first() { Some(f) => f(x), None => 0 },
        _ => 1,
    };
    r
}
pub fn given_on(c: &Cell<Option<Box<dyn Tr>>>, d: Box<dyn Tr>, g: &dyn Fn(), x: u8) -> u8 {
    c.set(Some(d));
    g();
    match c.take() { Some(f) => f.go(x), None => 0 }
}
pub fn given_back<T: Has>(c: &Cell<F>, d: F, t: &T, x: u8) -> u8 {
    c.set(d);
    t.has()(x)
}
"#,
    );
}

/// What code that is not here lends is its own again once the reference is not used any more. A raw
/// pointer does not say how long that is.
#[test]
fn a_raw_pointer_to_what_was_lent_can_be_stale() {
    const TR: &str = "
        pub trait Tr {
            fn get(&self) -> &u8;
            fn row(&self) -> &[u8];
            fn maybe(&self) -> Option<&u8>;
            fn pair(&self) -> (&u8, u8);
            fn at(&mut self) -> &mut Box<u8>;
            fn all(&mut self) -> &mut Vec<u8>;
            fn text(&self) -> &str;
            fn swap(&self, r: &mut &u8);
            fn change(&mut self);
        }\n";
    let ways = [
        ("get", "let p: *const u8 = t.get();"),
        ("from_ref", "let p = std::ptr::from_ref(t.get());"),
        ("raw_const", "let p = &raw const *t.pair().0;"),
        ("nonnull", "let p = std::ptr::NonNull::from(t.get()).as_ptr();"),
        ("transmuted", "let p: *const u8 = unsafe { std::mem::transmute(t.get()) };"),
        ("maybe", "let Some(r) = t.maybe() else { return }; let p = r as *const u8;"),
        ("row", "let r = t.row(); if r.is_empty() { return } let p = r.as_ptr();"),
        ("one", "let r = t.row(); if r.is_empty() { return } let p = &raw const r[0];"),
        ("turn", "let Some(r) = t.row().iter().next() else { return }; let p = r as *const u8;"),
        ("boxed", "let p: *mut u8 = &mut **t.at();"),
        ("grown", "let v = t.all(); v.push(1); let p = v.as_ptr();"),
        ("text", "let s = t.text(); if s.is_empty() { return } let p = s.as_ptr();"),
        (
            "longer",
            "let Some(p) = (unsafe {
                 std::mem::transmute::<Option<&u8>, Option<&'static u8>>(t.maybe())
             }) else { return };",
        ),
        ("for_ever", "let p: &'static u8 = unsafe { std::mem::transmute(t.get()) };"),
    ];
    let mut src = String::from(TR);
    for (name, p) in ways {
        for (by, head) in [("t", "<T: Tr>(t: &mut T)"), ("d", "(t: &mut dyn Tr)")] {
            src += &format!(
                "pub fn {name}_{by}_is_not_known{head} {{
                     {p} let a = unsafe {{ *p }}; t.change(); assert!(unsafe {{ *p }} == a);
                 }}\n"
            );
        }
    }
    src += "pub fn by_fn_is_not_known(f: fn(&Vec<u8>) -> &u8, v: &mut Vec<u8>) {
                let p: *const u8 = f(v); let a = unsafe { *p };
                v.clear(); v.push(a ^ 1); assert!(unsafe { *p } == a);
            }
            pub fn twice_is_not_known<T: Tr>(t: &mut T) { drop(unsafe { std::ptr::read(t.at()) }); }\n";
    sorted(&src);
    sorted(&format!(
        "{TR}
         pub fn as_long_as_it_is_lent<T: Tr>(t: &mut T) {{
             let r = t.get(); let a = *r; assert!(*r == a); t.change();
         }}
         pub fn of_its_own<T: Tr>(t: &mut T, x: u8) {{
             let p = &raw const x; t.change(); assert!(unsafe {{ *p }} == x);
         }}
         pub fn of_an_argument(x: &mut u8) {{
             let p: *mut u8 = x; unsafe {{ *p = 1 }}; assert!(unsafe {{ *p }} == 1);
         }}"
    ));
}
