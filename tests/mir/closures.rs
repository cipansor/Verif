//! Closures: what they take with them, and who drops that.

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
