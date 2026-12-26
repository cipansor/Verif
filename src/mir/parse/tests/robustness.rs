//! Totality under mutated input, and string/template decoding.

use crate::mir::parse::constant::{
    Template, decode_format_template, join_format_pieces, parse_byte_str_literal, parse_str_literal,
};
use crate::mir::parse::ir::{Const, Operand};
use crate::mir::parse::place::parse_operands;
use crate::mir::parse::program::parse_program;
use crate::mir::parse::tests::shapes::DUMP;
use crate::mir::parse::{Ty, split_top_level};

/// The front end is total: no input, however mangled, may panic.
///
/// The parser reads text the crate did not write -- rustc's `-Zunpretty=mir`
/// output, or anything a caller hands [`parse_program`] directly -- so a panic
/// on a shape it did not expect is a crash in the caller's process, not a
/// refusal. The property is "returns, always", and the way to test it is to
/// feed it inputs that are *nearly* valid: a random token soup reaches few
/// parser states, but a valid dump with a few characters mutated reaches the
/// boundary between the states. Deterministic and seeded, so a failure is
/// reproducible, and cheap enough to sit in the ordinary unit suite.
///
/// It also asserts the reader is a *function*: the same text parses to the same
/// structure twice. That is what makes the survival above evidence rather than
/// a coincidence of allocation -- and it keeps the test from passing trivially
/// if `parse_program` were ever changed to return an empty program for
/// everything.
#[test]
fn no_input_panics_the_reader() {
    let seeds: [&str; 2] = [
        DUMP,
        "fn f(_1: u8, _2: u8) -> u8 {\n    debug a => _1;\n    let mut _0: u8;\n    \
             bb0: {\n        _0 = copy _1;\n        return;\n    }\n}\n",
    ];
    // Characters the reader reacts to, so a mutation lands on a real boundary
    // rather than in a comment.
    let pool: Vec<char> = "fn(){ }_0123456789:b->u8usizelet mutgoto returncopy move \
                               constdebugx=>;scopeSwitchIntotherwise[],requires:ensures:ret==&&<\
                               truefalseifelseu32.a\n \"'%!|^&/\\*+-"
        .chars()
        .collect();

    // The LCG the rest of the suite uses, so the inputs are reproducible.
    let mut state = 0x1234_5678_9ABC_DEF0u64;
    let mut next = move || {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        state
    };

    let mut saw_a_function = false;
    for _ in 0..20_000 {
        let mut b: Vec<char> = seeds[(next() % seeds.len() as u64) as usize].chars().collect();
        for _ in 0..1 + (next() % 12) {
            if b.is_empty() {
                break;
            }
            let i = (next() as usize) % b.len();
            match next() % 3 {
                0 => {
                    b.remove(i);
                }
                1 => b[i] = pool[(next() as usize) % pool.len()],
                _ => b.insert(i, pool[(next() as usize) % pool.len()]),
            }
        }
        let text: String = b.into_iter().collect();

        // The claim under test. A panic here is the failure, and the text is in
        // the message so the seed can be recovered.
        let first = std::panic::catch_unwind(|| parse_program(&text))
            .unwrap_or_else(|_| panic!("parse_program panicked on: {text:?}"));
        let second = parse_program(&text);
        assert_eq!(first, second, "parse_program is not a function on: {text:?}");

        // The contract reader reads the same text, so it gets the same
        // treatment. Only the panic property is asserted here; its own unit
        // tests pin what it parses.
        let _ = std::panic::catch_unwind(|| crate::mir::spec::extract(&text))
            .unwrap_or_else(|_| panic!("spec::extract panicked on: {text:?}"));

        saw_a_function |= !first.fns.is_empty();
    }
    // The corpus is meant to produce *some* real programs, not only refusals.
    // Without this the test could pass while the reader stopped recognising
    // anything at all.
    assert!(saw_a_function, "no mutation produced a parsed function");
}

/// A `str` literal is decoded; anything else is refused.
///
/// The refusal is the load-bearing half: a path constant
/// (`core::num::MAX`) reaching the string reader must not become a message,
/// and an escape the printer does not emit must not be silently dropped.
#[test]
fn a_string_literal_is_decoded_and_a_non_literal_is_refused() {
    assert_eq!(parse_str_literal(r#""zero""#).as_deref(), Some("zero"));
    assert_eq!(parse_str_literal(r#""a\"b\n""#).as_deref(), Some("a\"b\n"));
    assert_eq!(parse_str_literal(r#""\u{1f600}""#).as_deref(), Some("\u{1f600}"));
    assert_eq!(parse_str_literal("core::num::MAX"), None);
    assert_eq!(parse_str_literal(r#""\q""#), None, "an unknown escape is refused");
    assert_eq!(parse_str_literal("\"unterminated"), None);
}

/// A byte-string literal decodes to raw bytes, not to UTF-8 text.
#[test]
fn a_byte_string_literal_decodes_to_raw_bytes() {
    assert_eq!(
        parse_byte_str_literal(r#"b"\x04bad \xc0\x00""#).as_deref(),
        Some(&[0x04, b'b', b'a', b'd', b' ', 0xC0, 0x00,][..])
    );
    assert_eq!(parse_byte_str_literal("b\"\"").as_deref(), Some(&[][..]));
    assert_eq!(parse_byte_str_literal("\"not bytes\""), None);
}

/// The `new::<LEN, _>` byte template decodes to the same pieces `new_v1`
/// passes, and a malformed one is refused rather than guessed at.
#[test]
fn the_byte_template_decodes_to_the_same_pieces_as_new_v1() {
    // `panic!("bad {}", x)`, as stable prints it.
    let of = |pieces: &[&str], order: &[usize], is_plain| {
        let pieces = pieces.iter().map(|p| p.to_string()).collect();
        Some(Template { pieces, order: order.to_vec(), is_plain })
    };
    let one = decode_format_template(&[0x04, b'b', b'a', b'd', b' ', 0xC0, 0x00]);
    assert_eq!(one, of(&["bad ", ""], &[0], true));
    // `panic!("fmt {} and {}", x, y)`.
    let mut t = vec![0x04];
    t.extend_from_slice(b"fmt ");
    t.push(0xC0);
    t.push(0x05);
    t.extend_from_slice(b" and ");
    t.push(0xC0);
    t.push(0x00);
    assert_eq!(decode_format_template(&t), of(&["fmt ", " and ", ""], &[0, 1], true));
    // One with a width is not just what the argument is.
    let wide = decode_format_template(&[0xC2, 0x03, 0x00, 0x00]);
    assert_eq!(wide, of(&["", ""], &[0], false));
    // `{1}{}`: the one behind it is for the argument after that.
    let other = decode_format_template(&[0xC8, 0x01, 0x00, 0xC0, 0x00]);
    assert_eq!(other, of(&["", "", ""], &[1, 2], true));
    // A template that never terminates is refused.
    assert_eq!(decode_format_template(&[0x04, b'a']), None);
}

/// The placeholder count comes from the argument count, not the piece count.
///
/// `panic!("{} tail", x)` prints `["", " tail"]` with *one* argument, so a
/// join that put a `{}` in every gap would claim two placeholders and name a
/// message that is not the one in the source.
#[test]
fn the_placeholder_count_follows_the_argument_count() {
    let pieces = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<_>>();
    assert_eq!(join_format_pieces(&pieces(&["plain"]), 0), "plain");
    assert_eq!(join_format_pieces(&pieces(&["", " tail"]), 1), "{} tail");
    assert_eq!(join_format_pieces(&pieces(&["a", "b"]), 1), "a{}b");
    assert_eq!(join_format_pieces(&pieces(&["a", "b", "c"]), 2), "a{}b{}c");
    // A leading argument (`panic!("{}{}", x, y)`) is `["", "", ""]` with two
    // arguments, which the gap rule alone would render as three placeholders.
    assert_eq!(join_format_pieces(&pieces(&["", "", ""]), 2), "{}{}");
    assert_eq!(join_format_pieces(&pieces(&[]), 3), "");
}

/// What is in a literal is not punctuation, and a lifetime starts none.
#[test]
fn a_literal_is_read_whole() {
    let split = |s| split_top_level(s, ',');
    for (text, parts) in [
        ("copy _1, const ','", &["copy _1", "const ','"][..]),
        (r"const '\'', copy _1", &[r"const '\''", "copy _1"]),
        (r"const '\u{2c}', const b'(', copy _1", &[r"const '\u{2c}'", "const b'('", "copy _1"]),
        (r#"const "a\",b(", copy _1"#, &[r#"const "a\",b(""#, "copy _1"]),
        ("const '\u{1f600}', const ')'", &["const '\u{1f600}'", "const ')'"]),
        ("&'a u8, fn(u8) -> (u8, u8), &'b u8", &["&'a u8", "fn(u8) -> (u8, u8)", "&'b u8"]),
        ("&'a", &["&'a"]),
        ("'", &["'"]),
        ("\"open, _1", &["\"open", "_1"]),
    ] {
        assert_eq!(split(text), parts, "{text}");
    }
    let comma = Operand::Const(Const::UInt(u128::from(b','), Some(Ty::Char)));
    assert_eq!(parse_operands("copy _1, const ','").unwrap()[1..], [comma]);
}
