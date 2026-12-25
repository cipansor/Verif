//! Closures that are values: in a box, in a row, and behind references.

use crate::support::told_apart;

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
