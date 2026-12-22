//! Discriminants, struct heads, and what a head must not swallow.

use crate::mir::spec::extract::extract;
use crate::mir::spec::layout::{StructHead, struct_head, struct_type_params};
use crate::mir::spec::tests::support::def;

/// An explicit discriminant sets the variant's value and the next continues
/// from it, not from the variant's position.
#[test]
fn an_explicit_discriminant_renumbers_the_rest() {
    let d = def("pub enum E { A, B = 3, C }\n");
    assert_eq!(d.index_of("A"), Some(0));
    assert_eq!(d.index_of("B"), Some(3));
    assert_eq!(d.index_of("C"), Some(4));
    // The tag has to hold `4`, which needs three bits, not the two a count of
    // three would give.
    assert_eq!(d.tag_width(), 3);
}

/// A hex, binary or octal literal is read at its own radix.
#[test]
fn a_radix_prefixed_discriminant_is_read() {
    let d = def("pub enum E { A = 0x10, B = 0b101, C = 0o7, D }\n");
    assert_eq!(d.index_of("A"), Some(16));
    assert_eq!(d.index_of("B"), Some(5));
    assert_eq!(d.index_of("C"), Some(7));
    assert_eq!(d.index_of("D"), Some(8));
}

/// A non-literal discriminant refuses the whole layout, so a contract naming
/// any variant of the enum is a refusal rather than a guess.
#[test]
fn an_unreadable_discriminant_refuses_the_whole_layout() {
    let specs = extract("pub enum E { A, B = 1 << 4, C }\n");
    assert!(!specs.enums.contains_key("E"), "the layout must not be recorded at all");
}

/// A struct variant still takes its discriminant, so a later variant's value
/// is right.
#[test]
fn a_struct_variant_still_takes_a_discriminant() {
    let d = def("pub enum E {\n    A,\n    Pair { x: u8 },\n    C,\n}\n");
    assert_eq!(d.index_of("A"), Some(0));
    assert_eq!(d.index_of("Pair"), Some(1));
    assert_eq!(d.index_of("C"), Some(2));
}

/// The domain assumed for a tag is the set of discriminants, so a gap is not
/// excluded.
#[test]
fn the_tag_domain_is_the_discriminants() {
    let d = def("pub enum E { A, B = 3, C }\n");
    assert_eq!(d.variants.iter().map(|(_, _, d)| *d).collect::<Vec<_>>(), vec![0, 3, 4]);
}

/// An unreadable discriminant on a *one-line* enum must not leave the enum
/// cursor open.
///
/// The one-line reader returns the variants when it can read them and, for an
/// unreadable discriminant, used to answer "a multi-line body follows". That
/// answer opened a cursor *after* the closing brace had already been seen, so
/// every following line -- including `///` contracts and the `fn` items they
/// belong to -- was consumed as enum contents. Those functions then had no
/// contract at all, so they were neither verified nor reported as skipped:
/// they silently left the check set.
#[test]
fn an_unreadable_one_line_enum_does_not_swallow_the_next_contract() {
    let src = "pub enum E { A, B = 1 << 4 }\n\n\
                   /// ensures: ret == 1\n\
                   pub fn f() -> u8 { 0 }\n";
    let specs = extract(src);
    assert!(!specs.enums.contains_key("E"), "the refused layout must not be recorded");
    assert!(
        specs.by_fn.contains_key("f"),
        "the contract after a refused enum must still be read, got: {:?}",
        specs.by_fn.keys().collect::<Vec<_>>()
    );
}

/// A one-line *struct* body must not swallow the functions after it either.
///
/// `struct_head` accepted any line containing `{` and opened a multi-line field
/// cursor, so `pub struct B { pub lo: u8 }` left the cursor open with the brace
/// already closed: every following line -- the `///` contracts and the `fn`
/// items -- was consumed as struct fields. Those functions then had no contract
/// at all, so they were neither verified nor reported as skipped; they silently
/// left the check set. The enum reader has distinguished an inline body from a
/// multi-line one all along; the struct reader did not.
#[test]
fn a_one_line_struct_does_not_swallow_the_next_contract() {
    let src = "pub struct B { pub lo: u8 }\n\n\
                   /// ensures: ret == 1\n\
                   pub fn f() -> u8 { 0 }\n";
    let specs = extract(src);
    assert!(
        specs.structs.contains_key("B"),
        "a one-line struct body must still be recorded, got: {:?}",
        specs.structs.keys().collect::<Vec<_>>()
    );
    assert_eq!(
        specs.structs["B"].fields.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>(),
        vec!["lo"],
        "the one-line body's field must be read out of the head line"
    );
    assert!(
        specs.by_fn.contains_key("f"),
        "the contract after a one-line struct must still be read, got: {:?}",
        specs.by_fn.keys().collect::<Vec<_>>()
    );
}

/// The same for the multi-line path: the refusal must close the cursor at the
/// brace, not at whatever `}` comes next.
#[test]
fn a_refused_multi_line_enum_does_not_swallow_the_next_contract() {
    let src = "pub enum E {\n    A,\n    B = 1 << 4,\n}\n\n\
                   /// ensures: ret == 1\n\
                   pub fn f() -> u8 { 0 }\n";
    let specs = extract(src);
    assert!(!specs.enums.contains_key("E"), "the refused layout must not be recorded");
    assert!(
        specs.by_fn.contains_key("f"),
        "the contract after a refused multi-line enum must still be read, got: {:?}",
        specs.by_fn.keys().collect::<Vec<_>>()
    );
}

/// A contract written above a struct must not attach to the next function.
///
/// `struct_head` and `enum_head` matched their line and `continue`d without
/// clearing the pending contract, so a doc comment above a struct -- which is
/// the struct's documentation, not a function's contract -- carried over to
/// the next `fn`. A leaked `requires` is a false proof when it is satisfiable:
/// `requires: x == 0` above a struct makes `ensures: ret == 0` for a body
/// returning `x` *verify*, because the check is only made for `x == 0`. The
/// same contract with no struct above it is correctly refuted.
#[test]
fn a_struct_head_reads_its_body_past_the_generics_and_the_where_clause() {
    // A paren in the generic list belongs to a *bound*, not to a tuple body.
    // Reading it as one gave the struct the bound's argument list as its fields,
    // and a field's type decides its width and sign -- a wrong value, not a
    // missing one.
    match struct_head("pub struct W<T: Fn(u8, u8)>(T, u8)") {
        Some(StructHead::Tuple { name, fields }) => {
            assert_eq!(name, "W");
            assert_eq!(
                fields,
                vec![("0".to_string(), "T".to_string()), ("1".to_string(), "u8".to_string())]
            );
        }
        other => panic!("expected a tuple struct, got {other:?}"),
    }
    // A `where` clause may hold a paren too, and the body still follows it.
    match struct_head("pub struct S<T> where T: Fn(u8) { f: T }") {
        Some(StructHead::Named { name, closed_inline, .. }) => {
            assert_eq!(name, "S");
            assert!(closed_inline);
        }
        other => panic!("expected a named struct, got {other:?}"),
    }
    // The plain shapes are unchanged.
    match struct_head("pub struct W(Box<dyn Fn(u8) -> u8>)") {
        Some(StructHead::Tuple { fields, .. }) => assert_eq!(fields.len(), 1),
        other => panic!("expected one tuple field, got {other:?}"),
    }
    assert!(matches!(struct_head("pub struct Guard;"), Some(StructHead::Unit { .. })));
    assert!(matches!(struct_head("pub struct Marker<T>;"), Some(StructHead::Unit { .. })));
    assert!(matches!(struct_head("pub struct S { f: fn(u8) }"), Some(StructHead::Named { .. })));
}

#[test]
fn a_struct_head_is_not_confused_by_a_name_comment_or_arrow() {
    // A multibyte name: `name_end` is a byte offset, so reading it as a char
    // index skipped the tuple opener and made the layout a *unit* struct -- no
    // fields, which hides a panicking field destructor from the drop check.
    match struct_head("pub struct Café(Inner)") {
        Some(StructHead::Tuple { name, fields }) => {
            assert_eq!(name, "Café");
            assert_eq!(fields, vec![("0".to_string(), "Inner".to_string())]);
        }
        other => panic!("expected a tuple struct, got {other:?}"),
    }
    // A `;` inside a comment is not a terminator.
    match struct_head("pub struct Outer /* note; see Inner */ { inner: Inner }") {
        Some(StructHead::Named { name, closed_inline, .. }) => {
            assert_eq!(name, "Outer");
            assert!(closed_inline);
        }
        other => panic!("expected a named struct, got {other:?}"),
    }
    // `->` is a token, not a `>`: a callable bound must not end the list early.
    match struct_head("pub struct W<F: Fn(Inner) -> u8>(Inner, F)") {
        Some(StructHead::Tuple { fields, .. }) => {
            assert_eq!(
                fields,
                vec![("0".to_string(), "Inner".to_string()), ("1".to_string(), "F".to_string())]
            );
        }
        other => panic!("expected a tuple struct, got {other:?}"),
    }
    // And a *field* returning a tuple is one field, not two.
    match struct_head("pub struct W(fn() -> (u8, u8))") {
        Some(StructHead::Tuple { fields, .. }) => assert_eq!(fields.len(), 1),
        other => panic!("expected one tuple field, got {other:?}"),
    }
    // Rust block comments *nest*: the `;` after the inner close is still comment
    // text, not a terminator.
    match struct_head("pub struct N /* a /* b */ ; */ { f: u8 }") {
        Some(StructHead::Named { closed_inline, .. }) => assert!(closed_inline),
        other => panic!("expected a named struct, got {other:?}"),
    }
    // A `//` inside a string in the *generic list* is data, not a comment: read
    // as one, it ended the line and the head had no body at all. (A `usize`
    // default, so the fixture is source stable Rust accepts.)
    match struct_head("pub struct B<const N: usize = { \"//\".len() }>(u8)") {
        Some(StructHead::Tuple { fields, .. }) => assert_eq!(fields.len(), 1),
        other => panic!("expected a tuple struct, got {other:?}"),
    }
    // A `{` inside a byte literal is data too, or the body looks unclosed and the
    // struct cursor swallows the contracts that follow it.
    match struct_head("pub struct T { c: [u8; b'{' as usize + 1] }") {
        Some(StructHead::Named { closed_inline, .. }) => assert!(closed_inline),
        other => panic!("expected a closed named struct, got {other:?}"),
    }
    // An escaped quote in a **byte string** must be honoured: read by the
    // hash-terminated path, `b"\""` ended early and the struct's `}` was lost.
    match struct_head("pub struct S { d: [u8; b\"\\\"\".len()] }") {
        Some(StructHead::Named { closed_inline, .. }) => assert!(closed_inline),
        other => panic!("expected a closed named struct, got {other:?}"),
    }
    // An *escaped* apostrophe must consume its whole escape, or the real closing
    // quote opens a fake literal and the `{` after it counts as code.
    match struct_head("pub struct E { c: [u8; ('\\''<'{') as usize] }") {
        Some(StructHead::Named { closed_inline, .. }) => assert!(closed_inline),
        other => panic!("expected a closed named struct, got {other:?}"),
    }
}

#[test]
fn a_head_that_cannot_be_read_refuses_the_params() {
    // A `//` comment between the name and the list cannot be stepped over on
    // one line, so whether the struct declares parameters is unknown. `None`
    // makes the binder refuse every enum tag seed for it, which is the safe
    // answer: guessing "no parameters" would let a parameter-typed field borrow
    // a same-named enum's tag domain.
    assert_eq!(struct_type_params("pub struct C // note"), None);
    // A block comment *is* steppable, so the list is still read.
    assert_eq!(
        struct_type_params("pub struct C /* p */ <Op, T> { x: u8 }"),
        Some(vec!["Op".to_string(), "T".to_string()])
    );
    // A plain struct has no parameters -- and that is a *known* empty list, not
    // an unknown head.
    assert_eq!(struct_type_params("pub struct C { x: u8 }"), Some(Vec::new()));
    // A `<` that belongs to a field type is not a parameter list.
    assert_eq!(struct_type_params("pub struct C { op: Op, m: PhantomData<Op> }"), Some(Vec::new()));
    // A const generic lives in the value namespace and shadows no type.
    assert_eq!(
        struct_type_params("pub struct C<T: Copy, const Mode: usize> { m: Mode }"),
        Some(vec!["T".to_string()])
    );
}

#[test]
fn a_contract_above_a_struct_does_not_attach_to_the_next_function() {
    let src = "/// requires: x == 0\n\
                   pub struct S { pub v: u8 }\n\
                   /// ensures: ret == 0\n\
                   pub fn f(x: u8) -> u8 { x }\n";
    let specs = extract(src);
    let c = specs.by_fn.get("f").expect("`f` must carry a contract");
    assert!(c.requires.is_empty(), "the struct's doc comment leaked into `f`: {:?}", c.requires);
    assert_eq!(c.ensures, vec!["ret == 0"], "the function's own `ensures` must survive");
}

/// The same leak through an enum head, which had the identical shape.
#[test]
fn a_contract_above_an_enum_does_not_attach_to_the_next_function() {
    let src = "/// requires: x == 0\n\
                   pub enum E { A, B }\n\
                   /// ensures: ret == 0\n\
                   pub fn f(x: u8) -> u8 { x }\n";
    let specs = extract(src);
    let c = specs.by_fn.get("f").expect("`f` must carry a contract");
    assert!(c.requires.is_empty(), "the enum's doc comment leaked into `f`: {:?}", c.requires);
    assert_eq!(c.ensures, vec!["ret == 0"]);
}

/// A trailing line comment on a variant line is not part of the variant.
///
/// `B = 3, // special` puts the comma *before* the comment, so trimming a
/// trailing comma off the raw line leaves `B = 3, // special` -- the comma is
/// no longer last. The discriminant reader then rejected the whole line and
/// the layout was dropped, taking every contract that named a variant with it.
#[test]
fn a_trailing_comment_on_a_variant_is_not_part_of_it() {
    let src = "pub enum E {\n    A,\n    B = 3, // special\n    C,\n}\n";
    let d = def(src);
    assert_eq!(d.index_of("A"), Some(0));
    assert_eq!(d.index_of("B"), Some(3));
    assert_eq!(d.index_of("C"), Some(4), "C follows B's explicit value, not its position");
}

/// A comment after an implicit variant must not change its numbering either.
#[test]
fn a_trailing_comment_on_an_implicit_variant_is_ignored() {
    let src = "pub enum E {\n    A, // first\n    B,\n}\n";
    let d = def(src);
    assert_eq!(d.index_of("A"), Some(0));
    assert_eq!(d.index_of("B"), Some(1));
}
