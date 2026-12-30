//! Closures: what they take with them, what they leave for the next call, and who drops them.

use crate::support::{none_is_proved, told_apart};

/// A type whose drop panics for one value, which makes a drop that was left out a false proof.
const OWN: &str = "
pub struct Own(pub u8);
impl Drop for Own { fn drop(&mut self) { assert!(self.0 != 7); } }
impl Own { fn get(&self) -> u8 { self.0 } }
fn once<F: FnOnce() -> u8>(f: F) -> u8 { f() }
fn if_some<F: FnOnce(u8) -> u8>(f: Option<F>) -> u8 { match f { Some(f) => f(1), None => 0 } }
";

/// The body of a closure that only looks at what it took does not drop it. Whoever calls it for
/// the last time does, and that is nowhere in the MIR.
#[test]
fn a_closure_that_is_called_once_drops_what_it_took() {
    told_apart(&format!(
        "{OWN}
/// ensures: ret == x
/// requires: x != 7
pub fn called(x: u8) -> u8 {{ let o = Own(x); once(move || o.get()) }}
/// ensures: ret == x
pub fn called_cannot_prove_this(x: u8) -> u8 {{ let o = Own(x); once(move || o.get()) }}
/// ensures: true
pub fn a_box_cannot_prove_this(x: u8) -> u8 {{ let o = Box::new(Own(x)); once(move || o.0) }}
/// ensures: true
pub fn an_option_cannot_prove_this(x: u8) -> u8 {{ let o = Some(Own(x)); once(move || o.is_some() as u8) }}
/// ensures: true
pub fn a_vec_cannot_prove_this(x: u8) -> u8 {{ let o = vec![Own(x)]; once(move || o.len() as u8) }}
/// ensures: true
pub fn by_its_name_cannot_prove_this(x: u8) -> u8 {{ let o = Own(x); let f = move || o.get(); f() }}
/// ensures: true
pub fn in_an_enum_cannot_prove_this(x: u8) -> u8 {{ let o = Own(x); if_some(Some(move |y| o.get() ^ y)) }}
/// ensures: true
pub fn boxed_cannot_prove_this(x: u8) -> u8 {{
    let o = Own(x);
    let f: Box<dyn FnOnce() -> u8> = Box::new(move || o.get());
    f()
}}
/// ensures: true
pub fn not_called_cannot_prove_this(x: u8) {{
    let o = Own(x);
    let _f: Box<dyn Fn() -> u8> = Box::new(move || o.get());
}}
/// ensures: true
pub fn within_another_cannot_prove_this(x: u8) -> u8 {{
    let o = Own(x);
    let f = move || o.get();
    once(move || f())
}}
"
    ));
}

/// A function of the library drops the closure that it was given, called or not.
#[test]
fn a_function_of_the_library_drops_the_closure() {
    none_is_proved(&format!(
        "{OWN}
/// ensures: true
pub fn map(x: u8) -> Option<u8> {{ let o = Own(x); Some(1u8).map(move |y| o.get() ^ y) }}
/// ensures: true
pub fn map_of_none(x: u8) -> Option<u8> {{ let o = Own(x); None::<u8>.map(move |y| o.get() ^ y) }}
/// ensures: true
pub fn one_that_would_drop_it(x: u8) -> Option<u8> {{ let o = Own(x); None::<u8>.map(move |y| {{ drop(o); y }}) }}
/// ensures: true
pub fn any(x: u8, v: &[u8; 2]) -> bool {{ let o = Own(x); v.iter().any(move |y| o.get() == *y) }}
/// ensures: true
pub fn filter(x: u8, v: &[u8; 2]) -> usize {{ let o = Own(x); v.iter().filter(move |y| o.get() == **y).count() }}
/// ensures: true
pub fn never_asked(x: u8, v: &[u8; 2]) {{ let o = Own(x); let _i = v.iter().map(move |y| o.get() ^ *y); }}
/// ensures: true
pub fn or_else(x: u8, v: Option<u8>) -> u8 {{ let o = Own(x); v.unwrap_or_else(move || o.get()) }}
/// ensures: true
pub fn retain(x: u8, v: &mut Vec<u8>) {{ let o = Own(x); v.retain(move |y| o.get() == *y) }}
/// ensures: true
pub fn from_fn(x: u8) -> [u8; 2] {{ let o = Own(x); std::array::from_fn(move |_| o.get()) }}
/// ensures: true
pub fn sort(x: u8, v: &mut [u8; 2]) {{ let o = Own(x); v.sort_by_key(move |y| o.get() ^ *y) }}
/// ensures: true
pub fn then(x: u8, b: bool) -> Option<u8> {{ let o = Own(x); b.then(move || o.get()) }}
/// ensures: true
pub fn find(x: u8, s: &str) -> usize {{ let o = Own(x); s.find(move |c: char| c as u32 == o.get() as u32).unwrap_or(0) }}
"
    ));
}

/// What has no destructor goes with a closure as before, and what came with a type is named.
#[test]
fn what_a_closure_took_need_not_be_a_number() {
    told_apart(
        r#"
/// ensures: ret.is_some() == o.is_some()
pub fn plain(o: Option<u8>, t: Vec<u8>, s: String, b: Box<u8>) -> Option<usize> {
    o.map(move |x| (t.len() ^ s.len()) ^ (*b ^ x) as usize)
}
/// ensures: ret.is_some()
pub fn plain_cannot_prove_this(o: Option<u8>, t: Vec<u8>, s: String, b: Box<u8>) -> Option<usize> {
    o.map(move |x| (t.len() ^ s.len()) ^ (*b ^ x) as usize)
}
/// ensures: ret.is_some() == o.is_some()
pub fn a_function<F: Fn(u8) -> u8>(o: Option<u8>, f: F) -> Option<u8> { o.map(move |x| f(x)) }
/// ensures: ret == o
pub fn a_function_cannot_prove_this<F: Fn(u8) -> u8>(o: Option<u8>, f: F) -> Option<u8> { o.map(move |x| f(x)) }
/// ensures: ret.is_some() == o.is_some()
pub fn a_parameter<T>(o: Option<u8>, t: T) -> Option<T> { o.map(|_| t) }
/// ensures: ret.is_none()
pub fn a_parameter_cannot_prove_this<T>(o: Option<u8>, t: T) -> Option<T> { o.map(|_| t) }
"#,
    );
}

/// `move |_| { n += 1; n }` has an `n` of its own, and the next call finds what this one left.
#[test]
fn a_closure_goes_on_where_the_last_call_left_it() {
    told_apart(
        r#"
fn twice<F: FnMut() -> u8>(mut f: F) -> u8 { f(); f() }
fn thrice<F: FnMut() -> u8>(mut f: F) -> u8 { twice(&mut f); f() }

/// ensures: ret == 3
pub fn mapped(v: &[u8; 3]) -> u8 { let mut n = 0u8; v.iter().map(move |_| { n += 1; n }).last().unwrap_or(0) }
/// ensures: ret == 1
pub fn mapped_cannot_prove_this(v: &[u8; 3]) -> u8 {
    let mut n = 0u8;
    v.iter().map(move |_| { n += 1; n }).last().unwrap_or(0)
}
/// ensures: ret == 2
pub fn sought(v: &[u8; 3]) -> usize { let mut n = 0u8; v.iter().position(move |_| { n += 1; n == 3 }).unwrap_or(9) }
/// ensures: ret == 9
pub fn sought_cannot_prove_this(v: &[u8; 3]) -> usize {
    let mut n = 0u8;
    v.iter().position(move |_| { n += 1; n == 3 }).unwrap_or(9)
}
/// ensures: ret == [1, 2, 3]
pub fn made() -> [u8; 3] { let mut n = 0u8; std::array::from_fn(move |_| { n += 1; n }) }
/// ensures: ret == [1, 1, 1]
pub fn made_cannot_prove_this() -> [u8; 3] { let mut n = 0u8; std::array::from_fn(move |_| { n += 1; n }) }
/// ensures: ret == 2
pub fn asked_twice(v: &[u8; 3]) -> u8 {
    let mut n = 0u8;
    let mut i = v.iter().map(move |_| { n += 1; n });
    i.next();
    i.next().unwrap_or(0)
}
/// ensures: ret == 1
pub fn asked_twice_cannot_prove_this(v: &[u8; 3]) -> u8 {
    let mut n = 0u8;
    let mut i = v.iter().map(move |_| { n += 1; n });
    i.next();
    i.next().unwrap_or(0)
}
/// ensures: ret == 0
pub fn the_other_n(v: &[u8; 3]) -> u8 { let mut n = 0u8; v.iter().for_each(move |_| { n += 1; }); n }
/// ensures: ret == 3
pub fn the_other_n_cannot_prove_this(v: &[u8; 3]) -> u8 {
    let mut n = 0u8;
    v.iter().for_each(move |_| { n += 1; });
    n
}
/// ensures: ret == 3
pub fn passed_on() -> u8 { let mut n = 0u8; thrice(move || { n += 1; n }) }
/// ensures: ret == 2
pub fn passed_on_cannot_prove_this() -> u8 { let mut n = 0u8; thrice(move || { n += 1; n }) }
/// ensures: ret == 1
pub fn a_copy() -> u8 { let mut n = 0u8; let mut f = move || { n += 1; n }; let mut g = f; f(); f(); g() }
/// ensures: ret == 3
pub fn a_copy_cannot_prove_this() -> u8 {
    let mut n = 0u8;
    let mut f = move || { n += 1; n };
    let mut g = f;
    f();
    f();
    g()
}
/// ensures: ret == 1
pub fn a_copy_that_is_given(v: &[u8; 2]) -> u8 {
    let mut n = 0u8;
    let f = move |_: &u8| { n += 1; n };
    v.iter().map(f).for_each(|_| ());
    v.iter().map(f).next().unwrap_or(0)
}
/// ensures: ret == 3
pub fn one_that_is_lent(v: &[u8; 2]) -> u8 {
    let mut n = 0u8;
    let mut f = move |_: &u8| { n += 1; n };
    v.iter().map(&mut f).for_each(|_| ());
    f(&0)
}
/// ensures: ret == 1
pub fn one_that_is_lent_cannot_prove_this(v: &[u8; 2]) -> u8 {
    let mut n = 0u8;
    let mut f = move |_: &u8| { n += 1; n };
    v.iter().map(&mut f).for_each(|_| ());
    f(&0)
}
/// ensures: ret.0 == 2 && ret.1 == 3
pub fn a_clone(v: &[u8; 3]) -> (u8, u8) {
    let mut n = 0u8;
    let mut i = v.iter().map(move |_| { n += 1; n });
    i.next();
    let mut j = i.clone();
    let first = j.next().unwrap_or(0);
    i.next();
    (first, i.next().unwrap_or(0))
}
/// ensures: ret.0 == 2 && ret.1 == 4
pub fn a_clone_cannot_prove_this(v: &[u8; 3]) -> (u8, u8) {
    let mut n = 0u8;
    let mut i = v.iter().map(move |_| { n += 1; n });
    i.next();
    let mut j = i.clone();
    let first = j.next().unwrap_or(0);
    i.next();
    (first, i.next().unwrap_or(0))
}
/// ensures: ret.0 == *a && ret.1 == *b
pub fn a_reference(a: &u8, b: &u8) -> (u8, u8) {
    let mut r = a;
    let mut f = move || { let x = *r; r = b; x };
    (f(), f())
}
/// ensures: ret.0 == ret.1
pub fn a_reference_cannot_prove_this(a: &u8, b: &u8) -> (u8, u8) {
    let mut r = a;
    let mut f = move || { let x = *r; r = b; x };
    (f(), f())
}
"#,
    );
    none_is_proved(
        r#"
/// ensures: !ret
pub fn any_number_of_times(v: &[u8]) -> bool {
    let mut n = 0u8;
    v.iter().any(move |_| { n = n.wrapping_add(1); n == 3 })
}
/// ensures: ret <= 1
pub fn in_a_loop(v: &[u8]) -> u8 {
    let (mut n, mut last) = (0u8, 0);
    for y in v.iter().map(move |_| { n = n.wrapping_add(1); n }) { last = y; }
    last
}
/// requires: v.len() == 3
/// ensures: v.len() == 0
pub fn retained(v: &mut Vec<u8>) { let mut n = 0u8; v.retain(move |_| { n += 1; n == 3 }) }
/// ensures: ret == [*a, *a]
pub fn a_reference_that_is_replaced(a: &u8, b: &u8) -> [u8; 2] {
    let mut r = a;
    [1u8, 2].map(move |_| { let x = *r; r = b; x })
}
"#,
    );
}

/// The clone of an iterator has the clones of the items that it owns, and nobody says that such a
/// clone is the same.
#[test]
fn a_clone_of_an_iterator_clones_what_it_owns() {
    const ODD: &str = "
pub struct Odd(pub u8);
impl Clone for Odd { fn clone(&self) -> Odd { Odd(self.0 ^ 1) } }
";
    none_is_proved(&format!(
        "{ODD}
/// ensures: ret == 4
pub fn of_an_array() -> u8 {{ let i = [Odd(4), Odd(6)].into_iter(); let mut j = i.clone(); j.next().map(|c| c.0).unwrap_or(0) }}
/// ensures: ret == 4
pub fn of_an_option() -> u8 {{ let i = Some(Odd(4)).into_iter(); let mut j = i.clone(); j.next().map(|c| c.0).unwrap_or(0) }}
/// ensures: ret == 4
pub fn of_a_vec() -> u8 {{ let i = vec![Odd(4)].into_iter(); let mut j = i.clone(); j.next().map(|c| c.0).unwrap_or(0) }}
/// ensures: ret == 4
pub fn of_a_tuple() -> u8 {{ let i = [(1u8, Odd(4))].into_iter(); let mut j = i.clone(); j.next().map(|c| c.1.0).unwrap_or(0) }}
/// ensures: ret == 4
pub fn within_another() -> u8 {{ let i = [Odd(4)].into_iter().enumerate(); let mut j = i.clone(); j.next().map(|c| c.1.0).unwrap_or(0) }}
/// ensures: ret == 4
pub fn of_a_closure() -> u8 {{ let c = Odd(4); let i = [1u8].into_iter().map(move |_| {{ let c = &c; c.0 }}); let mut j = i.clone(); j.next().unwrap_or(0) }}
/// ensures: ret
pub fn of_what_came<F: Fn(&u8) -> u8 + Clone>(v: &[u8; 2], f: F) -> bool {{ let i = v.iter().map(f); i.clone().count() == 2 }}
"
    ));
    told_apart(&format!(
        "{ODD}
/// ensures: ret == 4
pub fn of_an_array() -> u8 {{ let i = [4u8, 6].into_iter(); let mut j = i.clone(); j.next().unwrap_or(0) }}
/// ensures: ret == 6
pub fn of_an_array_cannot_prove_this() -> u8 {{ let i = [4u8, 6].into_iter(); let mut j = i.clone(); j.next().unwrap_or(0) }}
/// ensures: ret == 4
pub fn of_references(v: &[Odd; 1]) -> u8 {{ let i = v.iter(); let mut j = i.clone(); j.next().map(|c| c.0 & 0 | 4).unwrap_or(0) }}
/// ensures: ret == 4
pub fn of_a_field() -> u8 {{ let c = Odd(4); let i = [1u8].into_iter().map(move |_| c.0); let mut j = i.clone(); j.next().unwrap_or(0) }}
/// ensures: ret == x ^ y
pub fn of_a_closure(x: u8, y: u8) -> u8 {{ let i = [x].into_iter().map(move |x| x ^ y); let mut j = i.clone(); j.next().unwrap_or(0) }}
/// ensures: ret == x
pub fn of_a_closure_cannot_prove_this(x: u8, y: u8) -> u8 {{ let i = [x].into_iter().map(move |x| x ^ y); let mut j = i.clone(); j.next().unwrap_or(0) }}
"
    ));
}

/// `Box<dyn Fn()>`, in a variable, in a row of them, and behind a few references.
#[test]
fn a_boxed_closure_is_called() {
    told_apart(
        r#"
/// ensures: ret == x
pub fn one(x: u8) -> u8 { let f: Box<dyn Fn() -> u8> = Box::new(move || x); f() }
/// ensures: ret == 0
pub fn one_cannot_prove_this(x: u8) -> u8 { let f: Box<dyn Fn() -> u8> = Box::new(move || x); f() }
/// requires: x < 200
/// ensures: ret == x + 2
pub fn one_that_writes(x: u8) -> u8 {
    let mut n = x;
    { let mut f: Box<dyn FnMut()> = Box::new(|| n += 1); f(); f(); }
    n
}
/// requires: x < 200
/// ensures: ret == x + 1
pub fn one_that_writes_cannot_prove_this(x: u8) -> u8 {
    let mut n = x;
    { let mut f: Box<dyn FnMut()> = Box::new(|| n += 1); f(); f(); }
    n
}
/// ensures: ret == 3
pub fn one_that_counts() -> u8 {
    let mut n = 0u8;
    let mut f: Box<dyn FnMut() -> u8> = Box::new(move || { n += 1; n });
    f();
    f();
    f()
}
/// ensures: ret == 1
pub fn one_that_counts_cannot_prove_this() -> u8 {
    let mut n = 0u8;
    let mut f: Box<dyn FnMut() -> u8> = Box::new(move || { n += 1; n });
    f();
    f();
    f()
}
/// requires: x < 200
/// ensures: ret == x + 1
pub fn in_a_row(x: u8) -> u8 {
    let v: Vec<Box<dyn Fn(u8) -> u8>> = vec![Box::new(|x| x), Box::new(|x| x + 1)];
    v[1](x)
}
/// requires: x < 200
/// ensures: ret == x
pub fn in_a_row_cannot_prove_this(x: u8) -> u8 {
    let v: Vec<Box<dyn Fn(u8) -> u8>> = vec![Box::new(|x| x), Box::new(|x| x + 1)];
    v[1](x)
}
/// ensures: ret == 3
pub fn behind_references() -> u8 { let g: &dyn Fn(u8) -> u8 = &|x| x + 1; let h = &g; h(2) }
/// ensures: ret == 2
pub fn behind_references_cannot_prove_this() -> u8 { let g: &dyn Fn(u8) -> u8 = &|x| x + 1; let h = &g; h(2) }
"#,
    );
}

/// Two parts of one variable, each taken on its own. Before 1.100 `rustc` prints only the first
/// of them.
#[test]
fn parts_of_one_variable_are_all_taken() {
    told_apart(
        "
pub struct P { n: u32, m: u32, inner: Q, name: Box<u8> }
pub struct Q { x: u8, y: [u8; 4] }
/// requires: p.n < 10 && p.m < 10
/// ensures: p.n == old(p.n) + 1 && p.m == old(p.m) + 2
pub fn two(p: &mut P) { let mut f = || { p.n += 1; p.m += 2; }; f() }
/// requires: p.n < 10 && p.m < 10
/// ensures: p.n == old(p.n) + 2 && p.m == old(p.m) + 1
pub fn two_cannot_prove_this(p: &mut P) { let mut f = || { p.n += 1; p.m += 2; }; f() }
/// requires: p.n < 10 && p.m < 10 && k < 5
/// ensures: p.m == old(p.m) + k && p.n == k && p.inner.y[1] == 3
pub fn with_others(p: &mut P, k: u32) {
    let y = 3;
    let mut f = || { p.m += k; p.n = k; p.inner.y[1] = y; };
    f()
}
/// requires: p.n < 10 && p.m < 10 && k < 5
/// ensures: p.m == old(p.n) + k
pub fn with_others_cannot_prove_this(p: &mut P, k: u32) {
    let y = 3;
    let mut f = || { p.m += k; p.n = k; p.inner.y[1] = y; };
    f()
}
/// ensures: ret == a.n as u64 + b.m as u64 + b.n as u64
pub fn of_two(a: P, b: P) -> u64 { let f = || a.n as u64 + b.m as u64 + b.n as u64; f() }
/// ensures: ret == a.n as u64 + b.m as u64 + a.m as u64
pub fn of_two_cannot_prove_this(a: P, b: P) -> u64 { let f = || a.n as u64 + b.m as u64 + b.n as u64; f() }
/// ensures: ret.is_ok() == r.is_ok()
pub fn given_to_the_library(p: &mut P, r: Result<u32, u8>) -> Result<(), u8> { r.map(|c| { p.n = c; p.m = c; }) }
/// ensures: p.n == old(p.n)
pub fn given_to_the_library_cannot_prove_this(p: &mut P, r: Result<u32, u8>) -> Result<(), u8> {
    r.map(|c| { p.m = c; p.n = c; })
}
",
    );
}

/// One that is taken by value is missing for good there, and whether something runs when the
/// closure is dropped is then not known.
#[test]
fn a_part_that_is_not_printed_is_not_forgotten() {
    none_is_proved(&format!(
        "{OWN}
/// ensures: true
pub fn dropped(x: u8) {{ let o = (1u8, Own(x)); let _f = move || o.0 ^ o.1.get(); }}
/// ensures: true
pub fn boxed(x: u8) {{
    let o = (1u8, Own(x));
    let _f: Box<dyn Fn() -> u8> = Box::new(move || o.0 ^ o.1.get());
}}
/// ensures: true
pub fn called(x: u8) -> u8 {{ let o = (1u8, Own(x)); once(move || o.0 ^ o.1.get()) }}
/// ensures: true
pub fn not_called(x: u8) -> Option<u8> {{
    let o = (1u8, Own(x));
    None::<u8>.map(move |y| y ^ o.0 ^ o.1.get())
}}
/// ensures: ret == 2
pub fn next_to_something_like_it(t: (&mut usize, &mut usize), mut y: usize) -> usize {{
    match &mut y {{ _ => {{ let mut f = move || {{ *t.0 = 1; *t.1 = 2; }}; f(); }} }}
    y
}}
"
    ));
}

/// What a closure keeps to itself changes from round to round like a variable, and it is the same
/// closure all the while. Another one that is put there is not.
#[test]
fn a_closure_goes_on_with_what_it_has() {
    told_apart(
        r#"
/// ensures: ret == k
pub fn kept(k: u8) -> u8 {
    let mut n = 0u8;
    let mut f = move || { n = n.wrapping_add(1); n };
    let (mut i, mut last) = (0, 0);
    while i < k { last = f(); i += 1; }
    last
}
/// ensures: ret == 0
pub fn kept_cannot_prove_this(k: u8) -> u8 {
    let mut n = 0u8;
    let mut f = move || { n = n.wrapping_add(1); n };
    let (mut i, mut last) = (0, 0);
    while i < k { last = f(); i += 1; }
    last
}
pub fn a_vec(k: u8) -> usize {
    let mut v = Vec::new();
    let mut f = move |x: u8| { v.push(x); v.len() };
    let (mut i, mut last) = (0, 0);
    while i < k { last = f(i); i += 1; }
    last
}
/// ensures: ret == 0
pub fn a_vec_cannot_prove_this(k: u8) -> usize {
    let mut v = Vec::new();
    let mut f = move |x: u8| { v.push(x); v.len() };
    let (mut i, mut last) = (0, 0);
    while i < k { last = f(i); i += 1; }
    last
}
/// ensures: ret == 1
pub fn another_cannot_prove_this(k: u8) -> u8 {
    let mut f: Box<dyn Fn() -> u8> = Box::new(|| 1);
    let mut i = 0;
    while i < k { f = Box::new(move || i); i += 1; }
    f()
}
/// ensures: ret == 1
pub fn one_of_two_cannot_prove_this(k: u8) -> u8 {
    let make = |y: u8| move || y;
    let mut f = make(1);
    let mut i = 0;
    while i < k { f = make(i); i += 1; }
    f()
}
"#,
    );
}
