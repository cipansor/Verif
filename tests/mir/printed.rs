//! What `write!`, a `Formatter` and what `#[derive(Debug)]` calls run: the `fmt` of each value,
//! one after another, for as long as nothing goes wrong.

use crate::support::{none_is_proved, told_apart};

/// Types whose `fmt` can be told by what it leaves behind.
const MARKS: &str = r#"
use std::fmt::{self, Debug, Display, Formatter};
pub struct One(pub *mut u8);
impl Debug for One {
    fn fmt(&self, _: &mut Formatter<'_>) -> fmt::Result { unsafe { *self.0 = 1; } Ok(()) }
}
pub struct Two(pub *mut u8);
impl Debug for Two {
    fn fmt(&self, _: &mut Formatter<'_>) -> fmt::Result { unsafe { *self.0 = 2; } Ok(()) }
}
pub struct More(pub *mut u8);
impl Debug for More {
    fn fmt(&self, _: &mut Formatter<'_>) -> fmt::Result {
        unsafe { *self.0 = (*self.0).wrapping_add(1); }
        Ok(())
    }
}
pub struct Never;
impl Debug for Never { fn fmt(&self, _: &mut Formatter<'_>) -> fmt::Result { Err(fmt::Error) } }
"#;

/// The `fmt` of a type of the crate is run. Before, a `write!` with one was refused.
#[test]
fn what_is_printed_runs_its_fmt() {
    told_apart(
        r#"
use std::fmt::{self, Debug, Display, Formatter};
pub struct Part(pub u8);
impl Debug for Part {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result { write!(f, "{}", 100 / self.0) }
}
pub struct Whole { pub n: u8, pub part: Part }
impl Display for Whole {
    spec! { requires: self.part.0 != 0 }
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{} of {:?}", self.n, self.part)
    }
}
spec! { ensures: true }
pub fn message_cannot_prove_this(p: &Whole, f: &mut Formatter<'_>) -> fmt::Result {
    write!(f, "{} of {:?}", p.n, p.part)
}
spec! { requires: p.part.0 != 0 }
pub fn fields(p: &Whole, f: &mut Formatter<'_>) -> fmt::Result {
    f.debug_struct("Whole").field("n", &p.n).field("part", &p.part).finish()
}
spec! { ensures: true }
pub fn fields_cannot_prove_this(p: &Whole, f: &mut Formatter<'_>) -> fmt::Result {
    f.debug_struct("Whole").field("n", &p.n).field("part", &p.part).finish()
}
spec! { ensures: true }
pub fn list_cannot_prove_this(p: &Whole, f: &mut Formatter<'_>) -> fmt::Result {
    f.debug_list().entry(&p.n).entry(&p.part).finish()
}
spec! { ensures: true }
pub fn map_cannot_prove_this(p: &Whole, f: &mut Formatter<'_>) -> fmt::Result {
    f.debug_map().entry(&p.n, &p.part).finish()
}
spec! { requires: n != 0 }
pub fn behind_references(n: u8, f: &mut Formatter<'_>) -> fmt::Result {
    write!(f, "{:?}", &&Part(n))
}
spec! { ensures: true }
pub fn behind_references_cannot_prove_this(n: u8, f: &mut Formatter<'_>) -> fmt::Result {
    write!(f, "{:?}", &&Part(n))
}
"#,
    );
}

/// Whoever made the formatter decides whether something can be written, and what comes after
/// an error is not printed. A `write!` was taken to print all of its arguments.
#[test]
fn an_error_ends_what_is_printed() {
    let source = r#"
spec! { requires: valid(p, 1), ensures: ret == 2 }
pub fn one_after_another(p: *mut u8, f: &mut Formatter<'_>) -> u8 {
    unsafe { *p = 0; let _ = write!(f, "{:?}{:?}", One(p), Two(p)); *p }
}
spec! { requires: valid(p, 1), ensures: ret == 1 }
pub fn one_after_another_cannot_prove_this(p: *mut u8, f: &mut Formatter<'_>) -> u8 {
    unsafe { *p = 0; let _ = write!(f, "{:?}{:?}", One(p), Two(p)); *p }
}
spec! { requires: valid(p, 1), ensures: ret == 1 || ret == 2 }
pub fn text_between(p: *mut u8, f: &mut Formatter<'_>) -> u8 {
    unsafe { *p = 0; let _ = write!(f, "{:?},{:?}", One(p), Two(p)); *p }
}
spec! { requires: valid(p, 1), ensures: ret == 2 }
pub fn text_between_cannot_prove_this(p: *mut u8, f: &mut Formatter<'_>) -> u8 {
    unsafe { *p = 0; let _ = write!(f, "{:?},{:?}", One(p), Two(p)); *p }
}
spec! { requires: valid(p, 1), ensures: ret == 1 }
pub fn a_number_before_cannot_prove_this(p: *mut u8, f: &mut Formatter<'_>) -> u8 {
    unsafe { *p = 0; let _ = write!(f, "{}{:?}", 1u8, One(p)); *p }
}
spec! { requires: valid(p, 1), ensures: ret == 1 }
pub fn a_name_before_cannot_prove_this(p: *mut u8, f: &mut Formatter<'_>) -> u8 {
    unsafe { *p = 0; let _ = f.debug_struct("S").field("one", &One(p)).finish(); *p }
}
spec! { requires: valid(p, 1), ensures: ret == 0 }
pub fn after_an_error(p: *mut u8, f: &mut Formatter<'_>) -> u8 {
    unsafe { *p = 0; let _ = write!(f, "{:?}{:?}", Never, One(p)); *p }
}
spec! { requires: valid(p, 1), ensures: ret == 1 }
pub fn after_an_error_cannot_prove_this(p: *mut u8, f: &mut Formatter<'_>) -> u8 {
    unsafe { *p = 0; let _ = write!(f, "{:?}{:?}", Never, One(p)); *p }
}
spec! { requires: valid(p, 1), ensures: ret == 1 }
pub fn the_other_way_round(p: *mut u8, f: &mut Formatter<'_>) -> u8 {
    unsafe { *p = 0; let _ = write!(f, "{1:?}{0:?}", One(p), Two(p)); *p }
}
spec! { requires: valid(p, 1), ensures: ret == 2 }
pub fn the_other_way_round_cannot_prove_this(p: *mut u8, f: &mut Formatter<'_>) -> u8 {
    unsafe { *p = 0; let _ = write!(f, "{1:?}{0:?}", One(p), Two(p)); *p }
}
"#;
    told_apart(&format!("{MARKS}{source}"));
}

/// Where it is not certain what is printed how often, nothing is said.
#[test]
fn what_is_printed_in_another_way_is_not_made_up() {
    let source = r#"
spec! { requires: valid(p, 1), ensures: ret == 1 }
pub fn twice(p: *mut u8, f: &mut Formatter<'_>) -> u8 {
    unsafe { *p = 0; let _ = write!(f, "{0:?}{0:?}", More(p)); *p }
}
spec! { requires: valid(p, 1), ensures: ret == 0 }
pub fn in_an_option(p: *mut u8, f: &mut Formatter<'_>) -> u8 {
    unsafe { *p = 0; let _ = write!(f, "{:?}", Some(More(p))); *p }
}
spec! { requires: valid(p, 1), ensures: ret == 0 }
pub fn in_another_message(p: *mut u8, f: &mut Formatter<'_>) -> u8 {
    unsafe { *p = 0; let _ = f.write_fmt(format_args!("{}", format_args!("{:?}", More(p)))); *p }
}
spec! { requires: valid(p, 1), ensures: ret == 0 }
pub fn to_a_text(p: *mut u8) -> u8 {
    unsafe { *p = 0; let _ = format!("{:?}", More(p)); *p }
}
spec! { requires: valid(p, 1), ensures: ret == 0 }
pub fn by_a_dyn(p: *mut u8, d: &dyn Debug, f: &mut Formatter<'_>) -> u8 {
    unsafe { *p = 0; let _ = f.debug_list().entry(d).entry(&More(p)).finish(); *p }
}
pub struct Own;
impl fmt::Write for Own { fn write_str(&mut self, _: &str) -> fmt::Result { panic!() } }
spec! { ensures: true }
pub fn to_a_writer_of_the_crate(x: u8) {
    use std::fmt::Write;
    let _ = write!(Own, "{x}");
}
"#;
    none_is_proved(&format!("{MARKS}{source}"));
}

/// Printing takes as long as what is printed is long, which is not counted.
#[test]
fn how_long_printing_takes_is_not_known() {
    none_is_proved(
        r#"
use std::fmt::{self, Debug, Formatter};
#[derive(Debug)] pub struct S(pub Vec<u8>);
spec! { steps: 5 }
pub fn a_message(x: &Vec<u8>, f: &mut Formatter<'_>) -> fmt::Result { write!(f, "{:?}", x) }
spec! { steps: 5 }
pub fn a_text(x: &String, f: &mut Formatter<'_>) -> fmt::Result { f.write_str(x) }
spec! { steps: 5 }
pub fn a_field(x: &Vec<u8>, f: &mut Formatter<'_>) -> fmt::Result {
    f.debug_struct("x").field("a", x).finish()
}
spec! { steps: 5 }
pub fn by_its_trait(x: &Vec<u8>, f: &mut Formatter<'_>) -> fmt::Result { Debug::fmt(x, f) }
spec! { steps: 9 }
pub fn derived(x: &S, f: &mut Formatter<'_>) -> fmt::Result { Debug::fmt(x, f) }
"#,
    );
}

/// `format_args!` has looked at the width before anything is printed.
#[test]
fn a_width_that_is_given_can_be_too_much() {
    none_is_proved(
        r#"
/// ensures: true
pub fn a_width_cannot_prove_this(n: usize) { let _a = format_args!("{:>1$}", 1u8, n); }
/// ensures: true
pub fn a_precision_cannot_prove_this(n: usize) { let _a = format_args!("{:.*}", n, 1.0f32); }
fn log(on: bool, _: std::fmt::Arguments<'_>) -> bool { on }
/// ensures: !ret
pub fn not_printed_cannot_prove_this(n: usize) -> bool { log(false, format_args!("{:1$}", 'a', n)) }
/// requires: n <= 65536
/// ensures: true
pub fn by_one_cannot_prove_this(n: usize) { let _a = format_args!("{:>1$}", 1u8, n); }
"#,
    );
}
