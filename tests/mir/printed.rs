//! What `write!`, a `Formatter` and what `#[derive(Debug)]` calls run: the `fmt` of each value,
//! one after another, for as long as nothing goes wrong.

use crate::support::{none_is_proved, pick, sorted, told_apart, verify_all_src};
use verif::mir::verify::FnOutcome;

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

/// Printing takes as long as what is printed is long, whoever it is printed to.
#[test]
fn printing_takes_as_long_as_what_is_printed() {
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

/// `write!` to a writer of the crate calls its `write_str` any number of times with any text, and
/// each of these calls is one that can be the next. What it finds has what is always true of it.
#[test]
fn a_writer_of_the_crate_is_written_to_any_number_of_times() {
    let source = r#"
use std::fmt::{self, Write};
pub struct Buf { data: [u8; 8], len: usize }
impl Write for Buf {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        for b in s.bytes() {
            if self.len == 8 { return Err(fmt::Error); }
            self.data[self.len] = b;
            self.len += 1;
        }
        Ok(())
    }
}
impl Buf {
    pub const fn new() -> Buf { Buf { data: [0; 8], len: 0 } }
    pub fn len(&self) -> usize { self.len }
}
pub struct Digit(u8);
impl fmt::Display for Digit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { assert!(self.0 < 10); f.write_str("x") }
}
pub struct Adapter<'a> { to: &'a mut Vec<u8>, calls: usize }
impl Write for Adapter<'_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.to.extend_from_slice(s.as_bytes());
        self.calls = self.calls.wrapping_add(1);
        Ok(())
    }
}
/// ensures: ret <= 8
pub fn a_number(x: u32) -> usize { let mut b = Buf::new(); let _ = write!(b, "x = {x}"); b.len() }
/// requires: x < 10
/// ensures: ret <= 8
pub fn one_of_the_crate(x: u8) -> usize { let mut b = Buf::new(); let _ = write!(b, "{}", Digit(x)); b.len() }
/// ensures: ret <= 8
pub fn one_of_the_crate_cannot_prove_this(x: u8) -> usize {
    let mut b = Buf::new();
    let _ = write!(b, "{}", Digit(x));
    b.len()
}
/// requires: v.len() < 100
/// ensures: true
pub fn through_a_reference(v: &mut Vec<u8>, x: u8) {
    let mut a = Adapter { to: v, calls: 0 };
    let _ = write!(a, "{x}");
}
"#;
    told_apart(source);
    none_is_proved(
        r#"
use std::fmt::{self, Write};
use std::mem::swap;
pub struct NoRoom { data: [u8; 8], len: usize }
impl Write for NoRoom {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        for b in s.bytes() { self.data[self.len] = b; self.len += 1; }
        Ok(())
    }
}
pub struct Picky;
impl Write for Picky {
    fn write_str(&mut self, _: &str) -> fmt::Result { Ok(()) }
    fn write_char(&mut self, c: char) -> fmt::Result { assert!(c != 'x'); Ok(()) }
}
pub struct Sum(usize);
impl Write for Sum {
    fn write_str(&mut self, s: &str) -> fmt::Result { self.0 += s.len(); Ok(()) }
}
pub struct Two<'a> { a: &'a mut u8, b: &'a mut u8 }
impl Write for Two<'_> {
    fn write_str(&mut self, _: &str) -> fmt::Result { swap(&mut self.a, &mut self.b); *self.a = 1; Ok(()) }
}
pub struct One<'a> { a: &'a mut u8 }
impl Write for One<'_> { fn write_str(&mut self, _: &str) -> fmt::Result { *self.a = 1; Ok(()) } }
/// ensures: true
pub fn runs_over(x: u32) { let _ = write!(NoRoom { data: [0; 8], len: 0 }, "{x}"); }
/// ensures: true
pub fn a_character(x: u32) { let _ = write!(Picky, "{x}"); }
/// ensures: true
pub fn too_much(x: u32) { let _ = write!(Sum(0), "{x}"); }
/// ensures: ret == 0
pub fn is_left(x: u32) -> usize { let mut s = Sum(0); let _ = write!(s, "{x}"); s.0 }
/// ensures: *b == old(*b)
pub fn the_other_one(a: &mut u8, b: &mut u8, x: u8) { let _ = write!(Two { a, b }, "{x}"); }
/// ensures: *a == old(*a)
pub fn behind_it(a: &mut u8, x: u8) { let _ = write!(One { a }, "{x}"); }
/// ensures: ret.is_ok()
pub fn that_it_worked(a: &mut u8, x: u8) -> fmt::Result { write!(One { a }, "{x}") }
"#,
    );
}

/// What `write!` puts behind a `String` is what `format!` gives, and there is always room.
#[test]
fn a_string_is_written_behind() {
    told_apart(
        r#"
use std::fmt::Write;
/// ensures: ret == "a=x;"
pub fn a_text() -> String { let mut s = String::new(); write!(s, "a={};", "x").unwrap(); s }
/// ensures: ret == "a=y;"
pub fn a_text_cannot_prove_this() -> String { let mut s = String::new(); write!(s, "a={};", "x").unwrap(); s }
/// requires: s.len() < 100
/// ensures: s.len() > old(s.len())
pub fn a_number(s: &mut String, x: u32) { write!(s, "{}", x).unwrap() }
/// requires: s.len() < 100
/// ensures: s.len() > old(s.len()) + 1
pub fn a_number_cannot_prove_this(s: &mut String, x: u32) { write!(s, "{}", x).unwrap() }
/// requires: s.len() < 100
/// ensures: true
pub fn with_a_width(s: &mut String, x: f64) { writeln!(s, "{:>5}", x).unwrap() }
"#,
    );
}

/// What somebody made with `format_args!` runs their code when it is printed.
#[test]
fn a_message_can_be_given() {
    let Some(outcomes) = verify_all_src(
        r#"
use std::fmt::{self, Arguments, Formatter, Write};
/// ensures: true
pub fn to_a_formatter(x: Arguments<'_>, f: &mut Formatter<'_>) -> fmt::Result { f.write_fmt(x) }
/// ensures: true
pub fn to_a_text(x: Arguments<'_>) -> String { fmt::format(x) }
/// requires: s.len() < 100
/// ensures: true
pub fn behind_a_text(s: &mut String, x: Arguments<'_>) { s.write_fmt(x).unwrap() }
/// ensures: true
pub fn in_another(x: Arguments<'_>, f: &mut Formatter<'_>) -> fmt::Result { write!(f, "a{}", x) }
/// ensures: ret.is_empty()
pub fn is_empty(x: Arguments<'_>) -> String { fmt::format(x) }
/// ensures: true
pub fn a_number(x: Arguments<'_>) { fmt::format(x).parse::<u8>().unwrap(); }
/// ensures: ret.is_some()
pub fn has_a_text(x: Arguments<'_>) -> Option<&'static str> { x.as_str() }
"#,
    ) else {
        return;
    };
    for name in ["to_a_formatter", "to_a_text", "behind_a_text", "in_another"] {
        match pick(&outcomes, name) {
            FnOutcome::Verified { as_long_as, .. } if as_long_as.len() == 1 => {}
            o => panic!("`{name}`: {o}"),
        }
    }
    for name in ["is_empty", "a_number", "has_a_text"] {
        let o = pick(&outcomes, name);
        assert!(!matches!(o, FnOutcome::Verified { .. }), "`{name}`: {o}");
    }
}

/// `format!` and `to_string` run the `fmt` of a type, and what they give is what that writes.
#[test]
fn the_text_of_a_type_is_what_its_fmt_writes() {
    told_apart(
        r#"
use std::fmt::{self, Debug, Display, Formatter, Write};
#[derive(Clone, Copy)]
pub enum Color { Red, Green }
impl Display for Color {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self { Color::Red => f.write_str("red"), Color::Green => write!(f, "green") }
    }
}
/// ensures: match c { Color::Red => ret == "red", Color::Green => ret == "green" }
pub fn either(c: Color) -> String { c.to_string() }
/// ensures: ret.len() == 3
pub fn either_cannot_prove_this(c: Color) -> String { c.to_string() }
/// ensures: ret == "a red b green c"
pub fn between() -> String { format!("a {} b {} c", Color::Red, Color::Green) }
/// ensures: ret == "a green b red c"
pub fn between_cannot_prove_this() -> String { format!("a {} b {} c", Color::Red, Color::Green) }
/// ensures: ret == "redredgreen"
pub fn twice() -> String { format!("{0}{0}{1}", Color::Red, Color::Green) }
/// ensures: ret == "redgreen"
pub fn twice_cannot_prove_this() -> String { format!("{0}{0}{1}", Color::Red, Color::Green) }
pub struct Pair { x: u8, c: Color }
impl Display for Pair {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_char('<')?;
        Display::fmt(&self.x, f)?;
        f.write_str(":")?;
        self.c.fmt(f)?;
        write!(f, "{}>", self.x)
    }
}
/// ensures: ret == "<7:red7>"
pub fn in_another() -> String { Pair { x: 7, c: Color::Red }.to_string() }
/// ensures: ret == "<7:red8>"
pub fn in_another_cannot_prove_this() -> String { Pair { x: 7, c: Color::Red }.to_string() }
/// ensures: ret.len() >= 8 && ret.len() <= 14
pub fn any(p: &Pair) -> String { p.to_string() }
/// ensures: ret.len() == 8
pub fn any_cannot_prove_this(p: &Pair) -> String { p.to_string() }
pub struct Wrap<T>(T);
impl<T: Display> Display for Wrap<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result { write!(f, "[{}]", self.0) }
}
/// ensures: ret == "[red]"
pub fn generic() -> String { Wrap(Color::Red).to_string() }
/// ensures: ret == "[green]"
pub fn generic_cannot_prove_this() -> String { Wrap(Color::Red).to_string() }
pub struct Padded(&'static str);
impl Display for Padded { fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result { f.pad(self.0) } }
/// ensures: ret == "xy"
pub fn padded() -> String { format!("{}", Padded("xy")) }
pub struct Alternate;
impl Display for Alternate {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        if f.alternate() { f.write_str("yes") } else { f.write_str("no") }
    }
}
/// ensures: ret == "no"
pub fn asked() -> String { format!("{}", Alternate) }
/// ensures: ret == "xnono"
pub fn behind() -> String {
    let mut s = String::from("x");
    write!(s, "{0}{0}", Alternate).unwrap();
    s
}
/// ensures: ret == "xno"
pub fn behind_cannot_prove_this() -> String {
    let mut s = String::from("x");
    write!(s, "{0}{0}", Alternate).unwrap();
    s
}
"#,
    );
    // What a width or a `#` makes of it is not described.
    none_is_proved(
        r##"
use std::fmt::{self, Display, Formatter};
pub struct Padded(&'static str);
impl Display for Padded { fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result { f.pad(self.0) } }
/// ensures: ret == "xy"
pub fn padded_cannot_prove_this() -> String { format!("{:4}", Padded("xy")) }
pub struct Alternate;
impl Display for Alternate {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        if f.alternate() { f.write_str("yes") } else { f.write_str("no") }
    }
}
/// ensures: ret == "no"
pub fn alternate_cannot_prove_this() -> String { format!("{:#}", Alternate) }
pub struct Hex<'a>(&'a [u8]);
impl Display for Hex<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        for b in self.0 { write!(f, "{:02x}", b)?; }
        Ok(())
    }
}
/// ensures: ret.is_empty()
pub fn in_a_loop_cannot_prove_this(d: &[u8]) -> String { Hex(d).to_string() }
"##,
    );
}

#[test]
fn a_derived_debug_writes_the_names_and_the_fields() {
    told_apart(
        r#"
#[derive(Debug, Clone, Copy)]
pub enum Kind { Unit, Tuple(u8, bool), Named { a: u8, b: i16 }, One(u8) }
#[derive(Debug)] pub struct Outer { x: u8, r#type: Kind }
#[derive(Debug)] pub struct Nothing;
#[derive(Debug)] pub struct Seven { a: u8, b: u8, c: u8, d: u8, e: u8, f: u8, g: u8 }
/// ensures: ret == "Unit"
pub fn unit() -> String { format!("{:?}", Kind::Unit) }
/// ensures: ret == "Tuple(3, true)"
pub fn tuple() -> String { format!("{:?}", Kind::Tuple(3, true)) }
/// ensures: ret == "Tuple(3, false)"
pub fn tuple_cannot_prove_this() -> String { format!("{:?}", Kind::Tuple(3, true)) }
/// ensures: ret == "Named { a: 1, b: -2 }"
pub fn named() -> String { format!("{:?}", Kind::Named { a: 1, b: -2 }) }
/// ensures: ret == "Named { a: 1, b: 2 }"
pub fn named_cannot_prove_this() -> String { format!("{:?}", Kind::Named { a: 1, b: -2 }) }
/// ensures: ret == "Outer { x: 7, type: One(5) }"
pub fn nested() -> String { format!("{:?}", Outer { x: 7, r#type: Kind::One(5) }) }
/// ensures: ret == "Nothing-Nothing"
pub fn empty() -> String { format!("{:?}-{0:?}", Nothing) }
/// ensures: ret == "Seven { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7 }"
pub fn many() -> String {
    format!("{:?}", Seven { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7 })
}
/// ensures: ret.len() >= 6 && ret.len() <= 8
pub fn any(x: u8) -> String { format!("{:?}", Kind::One(x)) }
/// ensures: ret.len() == 6
pub fn any_cannot_prove_this(x: u8) -> String { format!("{:?}", Kind::One(x)) }
"#,
    );
    none_is_proved(
        r#"
#[derive(Debug)] pub struct Text(&'static str);
#[derive(Debug)] pub struct Number { a: u8 }
/// ensures: ret == "Text(a)"
pub fn quotes_cannot_prove_this() -> String { format!("{:?}", Text("a")) }
/// ensures: ret == "Number { a: 1 }"
pub fn lines_cannot_prove_this() -> String { format!("{:#?}", Number { a: 1 }) }
/// ensures: ret == "Number { a: 10 }"
pub fn hex_cannot_prove_this() -> String { format!("{:02x?}", Number { a: 10 }) }
"#,
    );
}

/// A `String` takes all that is written to it, so an error can only be one that a `fmt` makes up.
#[test]
fn a_fmt_that_gives_an_error_makes_format_panic() {
    told_apart(
        r#"
use std::fmt::{self, Debug, Display, Formatter, Write};
pub struct Never;
impl Display for Never {
    fn fmt(&self, _: &mut Formatter<'_>) -> fmt::Result { Err(fmt::Error) }
}
impl Debug for Never {
    fn fmt(&self, _: &mut Formatter<'_>) -> fmt::Result { Err(fmt::Error) }
}
/// ensures: true
pub fn to_string_cannot_prove_this() -> String { Never.to_string() }
/// ensures: true
pub fn format_cannot_prove_this() -> String { format!("{}", Never) }
/// ensures: true
pub fn printed_cannot_prove_this() { println!("{}", Never) }
/// ensures: ret.is_err()
pub fn written(s: &mut String) -> fmt::Result { write!(s, "{}", Never) }
/// ensures: ret.is_ok()
pub fn written_cannot_prove_this(s: &mut String) -> fmt::Result { write!(s, "{}", Never) }
#[derive(Debug)] pub struct Derived { n: Never }
/// ensures: true
pub fn derived_cannot_prove_this(d: &Derived) -> String { format!("{:?}", d) }
pub struct Built;
impl Debug for Built {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("Built").field("n", &Never).finish()
    }
}
/// ensures: true
pub fn built_cannot_prove_this() -> String { format!("{:?}", Built) }
pub struct Perhaps(Option<u8>);
impl Display for Perhaps {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self.0 { None => Err(fmt::Error), Some(x) => write!(f, "{x}") }
    }
}
/// ensures: ret.is_ok() == p.0.is_some()
pub fn some(p: &Perhaps) -> fmt::Result { let mut s = String::new(); write!(s, "a{}b", p) }
/// ensures: s.len() == 1 || p.0.is_some()
pub fn until_then(p: &Perhaps, s: &mut String) { s.clear(); let _ = write!(s, "a{}b", p); }
/// ensures: s.len() == 2 || p.0.is_some()
pub fn until_then_cannot_prove_this(p: &Perhaps, s: &mut String) {
    s.clear();
    let _ = write!(s, "a{}b", p);
}
/// ensures: true
pub fn a_function_cannot_prove_this(f: fn(&mut Formatter<'_>) -> fmt::Result) -> String {
    pub struct By(fn(&mut Formatter<'_>) -> fmt::Result);
    impl Display for By { fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result { (self.0)(f) } }
    By(f).to_string()
}
"#,
    );
}

/// `format!` panics where the `Display` of a `T` gives an error, and `write!` gives that error.
#[test]
fn what_prints_a_type_parameter_can_give_an_error() {
    let source = r#"
use std::fmt::{self, Display, Formatter, Write};
/// ensures: ret.is_ok()
pub fn written_cannot_prove_this<T: Display>(t: &T, s: &mut String) -> fmt::Result {
    write!(s, "{}", t)
}
/// ensures: ret.is_ok()
pub fn to_a_new_one_cannot_prove_this<T: Display>(t: &T) -> fmt::Result {
    let mut s = String::new();
    write!(s, "a{}", t)
}
pub struct Loud<T>(T);
impl<T: Display> Display for Loud<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        if self.0.fmt(f).is_err() { panic!("no") }
        Ok(())
    }
}
/// ensures: true
pub fn told_cannot_prove_this<T: Display>(t: T) -> String { Loud(t).to_string() }
"#;
    none_is_proved(source);
    let all = r#"
use std::fmt::{self, Display, Formatter};
pub struct Wrap<T>(T);
impl<T: Display> Display for Wrap<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result { write!(f, "[{}]", self.0) }
}
/// ensures: true
pub fn wrapped<T: Display>(t: T) -> String { Wrap(t).to_string() }
"#;
    if let Some(all) = verify_all_src(all) {
        let said = pick(&all, "wrapped").to_string();
        assert!(said.contains("the printing of a `T`"), "{said}");
    }
}

#[test]
fn printing_to_the_standard_output_runs_the_fmt() {
    told_apart(
        r#"
use std::fmt::{self, Display, Formatter};
pub struct Picky(u8);
impl Display for Picky {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result { assert!(self.0 != 3); f.write_str("x") }
}
/// requires: d != 3
/// ensures: true
pub fn all(d: u8) { println!("a {}", Picky(d)); eprint!("{:?}", Some(d)); }
/// ensures: true
pub fn all_cannot_prove_this(d: u8) { println!("a {}", Picky(d)); }
/// ensures: true
pub fn each(d: &[u8]) { for x in d { print!("{x} "); } println!(); }
"#,
    );
}

/// `{:1$}` goes by the number of an argument that is not printed itself.
#[test]
fn a_width_that_is_given_is_not_printed() {
    told_apart(
        r#"
/// requires: n <= 65535
/// ensures: true
pub fn small(n: usize, x: u8) -> String { format!("{:>1$}{:<w$.3}", x, n, w = 4) }
/// ensures: true
pub fn narrow(n: u16, x: u8) -> String { format!("{:>1$}", x, n as usize) }
/// ensures: ret == "2-1=2/1"
pub fn by_number() -> String { let (a, b) = (1u8, 2u8); format!("{0}-{1}={}/{}", b, a) }
/// ensures: ret == "2-1=1/2"
pub fn by_number_cannot_prove_this() -> String {
    let (a, b) = (1u8, 2u8);
    format!("{0}-{1}={}/{}", b, a)
}
"#,
    );
}

/// What is wrong whatever a text is that is not described here is wrong. What is wrong only for
/// some texts is left open, for that text may never be written.
#[test]
fn a_text_that_is_not_described_hides_nothing_else() {
    let source = r#"
/// ensures: n < 7
pub fn dropped_cannot_prove_this(s: &str, n: u32) { let _ = format!("{s:?}"); }
/// ensures: n < 7
pub fn given_cannot_prove_this(s: &str, n: u32) -> String { format!("{s:?}{n:>9}") }
/// ensures: ret == (n < 7 && !ret)
pub fn after_it_cannot_prove_this(s: &str, n: u32) -> bool { let t = format!("{s:?}"); drop(t); n < 7 }
/// ensures: ret.len() <= isize::MAX as usize
pub fn no_longer_than_there_is(s: &str) -> String { format!("{s:?}") }
/// ensures: ret.len() > 1
pub fn how_long_is_not_known(s: &str) -> String { format!("{s:?}") }
/// ensures: ret < 100
pub fn asked_how_long_is_not_known(s: &str) -> usize { format!("{s:?}").len() }
/// ensures: true
pub fn a_panic_is_not_known(s: &str) { if format!("{s:?}").is_empty() { panic!() } }
/// ensures: n < 7
pub fn behind_it_is_not_known(s: &str, n: u32) { if !format!("{s:?}").is_empty() { loop {} } }
"#;
    sorted(source);
    let Some(outcomes) = verify_all_src(source) else { return };
    let why = pick(&outcomes, "given_cannot_prove_this").to_string();
    assert!(why.contains("n = ") && !why.contains("format"), "{why}");
}

/// What a `Box` or a `&dyn Debug` leads to is what prints itself.
#[test]
fn a_box_and_a_dyn_print_as_what_is_in_them() {
    let source = r#"
use std::fmt::{self, Debug, Display, Formatter};
pub struct A(pub u8);
impl Debug for A { fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result { f.write_str("ab") } }
impl Display for A {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        if self.0 == 77 { panic!() }
        f.write_str("abc")
    }
}
/// ensures: ret.len() == 2
pub fn a_debug(x: &A) -> String { let d: &dyn Debug = x; format!("{d:?}") }
/// ensures: ret.len() == 3
pub fn a_debug_cannot_prove_this(x: &A) -> String { let d: &dyn Debug = x; format!("{d:?}") }
/// requires: x.0 != 77
/// ensures: ret.len() == 3
pub fn a_display(x: &A) -> String { let d: &dyn Display = x; format!("{d}") }
/// ensures: ret.len() == 3
pub fn a_display_cannot_prove_this(x: &A) -> String { let d: &dyn Display = x; format!("{d}") }
/// requires: x.0 != 77
/// ensures: ret.len() == 3
pub fn a_box(x: &A) -> String { let d: Box<&A> = Box::new(x); d.to_string() }
/// ensures: ret.len() == 3
pub fn a_box_cannot_prove_this(x: Box<A>) -> String { format!("{x}") }
"#;
    told_apart(source);
}
