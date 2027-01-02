//! What is known of a `str` and a `String`, and what their methods do.

use crate::support::{none_is_proved, sorted, told_apart};

#[test]
fn a_text_is_utf_8() {
    told_apart(
        r#"
spec! { requires: s.len() == 1, ensures: ret < 0x80 }
pub fn one_byte(s: &str) -> u8 { s.as_bytes()[0] }
spec! { requires: s.len() == 1, ensures: ret < 0x80 }
pub fn of_a_slice_cannot_prove_this(s: &[u8]) -> u8 { s[0] }
spec! { requires: s.len() == 2, ensures: ret < 0xE0 }
pub fn two_bytes(s: &str) -> u8 { s.as_bytes()[0] }
spec! { requires: s.len() == 2, ensures: ret < 0x80 }
pub fn two_bytes_cannot_prove_this(s: &str) -> u8 { s.as_bytes()[0] }

spec! { requires: i < s.len(), ensures: ret != 0xC0 && ret != 0xC1 && ret < 0xF5 }
pub fn any_byte(s: &str, i: usize) -> u8 { s.as_bytes()[i] }
spec! { requires: i < s.len(), ensures: ret != 0xF4 }
pub fn any_byte_cannot_prove_this(s: &str, i: usize) -> u8 { s.as_bytes()[i] }

spec! { requires: s.len() > 0, ensures: ret < 0x80 || ret >= 0xC2 }
pub fn first(s: &String) -> u8 { s.as_bytes()[0] }
spec! { requires: s.len() > 0, ensures: ret < 0xC0 }
pub fn last(s: String) -> u8 { s.as_bytes()[s.len() - 1] }
spec! { requires: s.len() > 0, ensures: ret < 0x80 }
pub fn last_cannot_prove_this(s: String) -> u8 { s.as_bytes()[s.len() - 1] }

// The euro sign is `E2 82 AC`.
spec! {
    requires: s.len() > 3 && s.as_bytes()[0] == 0xE2 && s.as_bytes()[1] == 0x82,
    ensures: ret >= 0x80 && ret < 0xC0,
}
pub fn third(s: &str) -> u8 { s.as_bytes()[2] }
spec! {
    requires: s.len() > 3 && s.as_bytes()[0] == 0xE2 && s.as_bytes()[1] == 0x82,
    ensures: ret < 0x80,
}
pub fn third_cannot_prove_this(s: &str) -> u8 { s.as_bytes()[2] }

spec! { requires: i < s.len() && s.as_bytes()[i] >= 0xE0 }
pub fn the_rest_is_there(s: &str, i: usize) -> u8 { s.as_bytes()[i + 2] }
spec! { requires: i < s.len() && s.as_bytes()[i] >= 0xE0 }
pub fn the_rest_is_there_cannot_prove_this(s: &str, i: usize) -> u8 { s.as_bytes()[i + 3] }

spec! { ensures: ret == 0 || ret >= 200 }
pub fn in_a_slice(v: &[&str], i: usize) -> u8 {
    if i < v.len() && v[i].len() == 1 { 200 + v[i].as_bytes()[0] / 3 } else { 0 }
}
spec! { ensures: ret == 0 || ret >= 200 }
pub fn in_a_slice_cannot_prove_this(v: &[&str], i: usize) -> u8 {
    if i < v.len() && v[i].len() == 2 { 200 + v[i].as_bytes()[0] / 3 } else { 0 }
}
"#,
    );
}

#[test]
fn what_a_loop_leaves_of_a_string_is_utf_8() {
    told_apart(
        r#"
spec! { ensures: ret.is_none_or(|b| b < 0x80 || b > 0xC1) }
pub fn grown(n: u32, t: &str) -> Option<u8> {
    let mut s = String::new();
    for _ in 0..n { s.push_str(t); }
    s.as_bytes().first().copied()
}
spec! { ensures: ret.is_none_or(|b| b < 0x80) }
pub fn grown_cannot_prove_this(n: u32, t: &str) -> Option<u8> {
    let mut s = String::new();
    for _ in 0..n { s.push_str(t); }
    s.as_bytes().first().copied()
}
// These are not a text any more.
spec! { ensures: ret.is_none_or(|b| b < 0x80 || b > 0xC1) }
pub fn pushed_cannot_prove_this(n: u32, t: String) -> Option<u8> {
    let mut v = t.into_bytes();
    for _ in 0..n { v.push(0x80); }
    v.first().copied()
}
spec! { requires: t.len() > 0, ensures: ret != 0x80 }
pub fn written_cannot_prove_this(n: u32, t: String) -> u8 {
    let mut v = t.into_bytes();
    for _ in 0..n { v[0] = 0x80; }
    v[0]
}
spec! { requires: t.len() == 3, ensures: ret != 0x80 }
pub fn copied_cannot_prove_this(n: u32, t: &str) -> u8 {
    let mut v = [0; 3];
    v.copy_from_slice(t.as_bytes());
    for _ in 0..n { v = [v[1], v[2], v[0]]; }
    v[0]
}
"#,
    );
}

#[test]
fn a_text_is_cut_between_two_characters() {
    told_apart(
        r#"
spec! { ensures: true }
pub fn behind(s: &str) -> &str { match s.find('=') { Some(i) => &s[i + 1..], None => "" } }
spec! { ensures: true }
pub fn behind_two(s: &str) -> &str { match s.find('é') { Some(i) => &s[i + 2..], None => "" } }
spec! { ensures: true }
pub fn behind_two_cannot_prove_this(s: &str) -> &str {
    match s.find('é') { Some(i) => &s[i + 1..], None => "" }
}
spec! { ensures: true }
pub fn behind_any(s: &str, c: char) -> &str {
    match s.find(c) { Some(i) => &s[i + c.len_utf8()..], None => "" }
}
spec! { requires: s.len() > 0 }
pub fn the_first_away_cannot_prove_this(s: &str) -> &str { &s[1..] }
spec! { requires: s.len() > 0 && s.is_ascii(), ensures: ret.len() == s.len() - 1 }
pub fn the_first_away(s: &str) -> &str { &s[1..] }
spec! { ensures: ret.is_none() || ret.unwrap().len() == 2 }
pub fn asked_first(s: &str) -> Option<&str> { s.get(1..3) }
spec! { ensures: ret.is_some() == (s.len() >= 3) }
pub fn asked_first_cannot_prove_this(s: &str) -> Option<&str> { s.get(1..3) }

spec! { requires: i <= s.len(), ensures: true }
pub fn put_in_cannot_prove_this(s: &mut String, i: usize) { s.insert(i, 'x'); }
spec! { requires: s.is_char_boundary(i), ensures: s.len() == old(s.len()) + 1 }
pub fn put_in(s: &mut String, i: usize) { s.insert(i, 'x'); }
spec! { requires: i < s.len(), ensures: true }
pub fn taken_out_cannot_prove_this(s: &mut String, i: usize) -> char { s.remove(i) }
spec! {
    requires: i < s.len() && s.is_char_boundary(i),
    ensures: s.len() == old(s.len()) - ret.len_utf8(),
}
pub fn taken_out(s: &mut String, i: usize) -> char { s.remove(i) }

// To be UTF-8 is what whoever calls it has to see to.
spec! { requires: b.is_ascii() }
pub fn believed(b: &[u8]) -> &str { unsafe { std::str::from_utf8_unchecked(b) } }
spec! { ensures: true }
pub fn believed_cannot_prove_this(b: &[u8]) -> &str { unsafe { std::str::from_utf8_unchecked(b) } }
spec! { ensures: ret == (b[0] < 0x80), requires: b.len() == 1 }
pub fn asked(b: &[u8]) -> bool { std::str::from_utf8(b).is_ok() }
spec! { ensures: ret == (b[0] >= 0xC0 && b[1] >= 0x80), requires: b.len() == 2 }
pub fn asked_cannot_prove_this(b: &[u8]) -> bool { std::str::from_utf8(b).is_ok() }
"#,
    );
}

#[test]
fn the_characters_and_the_parts_of_a_text_are_gone_over() {
    told_apart(
        r#"
spec! { ensures: ret <= s.len() }
pub fn many(s: &str) -> usize { s.chars().count() }
spec! { ensures: ret == s.len() }
pub fn many_cannot_prove_this(s: &str) -> usize { s.chars().count() }
spec! { requires: s.chars().all(|c| c.is_ascii_lowercase()), ensures: ret == s.len() }
pub fn many_of_ascii(s: &str) -> usize { s.chars().count() }
spec! { ensures: ret == (s.chars().count() < 2) }
pub fn one_or_none_cannot_prove_this(s: &str) -> bool { s.len() < 2 }

spec! { ensures: ret <= s.len() }
pub fn last_space(s: &str) -> usize {
    let mut n = 0;
    spec! { invariant: n <= s.len() }
    for (i, c) in s.char_indices() { if c == ' ' { n = i; } }
    n
}
spec! { ensures: ret < s.len() }
pub fn last_space_cannot_prove_this(s: &str) -> usize {
    let mut n = 0;
    spec! { invariant: n <= s.len() }
    for (i, c) in s.char_indices() { if c == ' ' { n = i; } }
    n
}

spec! { ensures: ret.len() <= s.len() }
pub fn without_spaces(s: &str) -> &str { s.trim() }
spec! { ensures: ret.len() < s.len() || s.len() == 0 }
pub fn without_spaces_cannot_prove_this(s: &str) -> &str { s.trim() }

spec! { ensures: ret >= 1 }
pub fn fields(s: &str) -> usize { s.split(',').count() }
spec! { ensures: ret >= 1 }
pub fn words_cannot_prove_this(s: &str) -> usize { s.split_whitespace().count() }
spec! { ensures: ret == s.len() }
pub fn the_last_two(s: &str) -> usize {
    match s.rsplit_once(',') { Some((a, b)) => a.len() + b.len() + 1, None => s.len() }
}
spec! { requires: s.len() < 9, ensures: ret.len() == s.len() || !s.contains(',') }
pub fn the_last_field_cannot_prove_this(s: &str) -> &str { s.split(',').last().unwrap_or("") }
spec! { requires: s.len() < 9, ensures: ret.len() <= s.len() }
pub fn the_last_field(s: &str) -> &str { s.split(',').last().unwrap_or("") }
spec! { ensures: ret.is_none() || ret.unwrap().len() < s.len() }
pub fn a_field(s: &str) -> Option<&str> { s.split(',').nth(2) }
spec! { ensures: ret.is_none() || ret.unwrap().len() + 2 < s.len() }
pub fn a_field_cannot_prove_this(s: &str) -> Option<&str> { s.split(',').nth(2) }

// What cannot come to be is not known, and is not asked for either.
spec! { requires: s.len() == 1, ensures: ret == t.len() }
pub fn too_short(s: &str, t: &str) -> usize { s.split_once("a b").map_or(t, |(a, _)| a).len() }
spec! { requires: s.len() == 3, ensures: ret == t.len() }
pub fn too_short_cannot_prove_this(s: &str, t: &str) -> usize {
    s.split_once("a b").map_or(t, |(a, _)| a).len()
}
"#,
    );
}

#[test]
fn a_number_is_read_and_written() {
    told_apart(
        r#"
spec! { requires: s.len() == 1, ensures: ret.is_none() || ret.unwrap() <= 9 }
pub fn digit(s: &str) -> Option<u32> { s.parse().ok() }
spec! { requires: s.len() == 2, ensures: ret.is_none() || ret.unwrap() <= 9 }
pub fn digit_cannot_prove_this(s: &str) -> Option<u32> { s.parse().ok() }
spec! { ensures: !s.is_empty() || ret.is_none() }
pub fn of_nothing(s: &str) -> Option<i64> { s.parse().ok() }
spec! { ensures: ret == Some(17) }
pub fn with_a_sign() -> Option<u8> { "+0017".parse().ok() }
spec! { ensures: ret.is_some() }
pub fn below_zero_cannot_prove_this() -> Option<u8> { "-1".parse().ok() }
spec! { ensures: ret.is_some() }
pub fn too_large_cannot_prove_this() -> Option<u8> { "256".parse().ok() }
spec! { requires: s.len() == 3 && s.as_bytes()[0] == b'0', ensures: ret != Some(100) }
pub fn zeros_in_front(s: &str) -> Option<u8> { s.parse().ok() }

spec! { ensures: ret == Some(a) }
pub fn there_and_back(a: u8) -> Option<u8> { a.to_string().parse().ok() }
spec! { ensures: ret.len() >= 1 && ret.len() <= 3 }
pub fn length(a: u8) -> String { a.to_string() }
spec! { ensures: ret.len() <= 2 }
pub fn length_cannot_prove_this(a: u8) -> String { a.to_string() }
spec! { ensures: a >= 0 || ret.as_bytes()[0] == b'-' }
pub fn sign(a: i8) -> String { format!("{a}") }
spec! { ensures: a > 0 || ret.as_bytes()[0] == b'-' }
pub fn sign_cannot_prove_this(a: i8) -> String { format!("{a}") }
spec! { ensures: ret == x.to_string() }
pub fn either_way(x: u8) -> String { format!("{x}") }

spec! { ensures: ret.len() == a.len() + b.len() + 1 && ret.as_bytes()[a.len()] == b'-' }
pub fn joined(a: &str, b: &str) -> String { format!("{a}-{b}") }
spec! { ensures: ret.len() == a.len() + b.len() }
pub fn joined_cannot_prove_this(a: &str, b: &str) -> String { format!("{a}-{b}") }
"#,
    );
}

/// The functions of a text mean in a clause what they mean in the code.
#[test]
fn a_clause_can_ask_what_the_code_can() {
    told_apart(
        r#"
spec! { ensures: ret == s.contains(':') }
pub fn has(s: &str) -> bool { s.find(':').is_some() }
spec! { ensures: ret == s.contains(';') }
pub fn has_cannot_prove_this(s: &str) -> bool { s.find(':').is_some() }
spec! { ensures: ret == s.trim_start() }
pub fn front_cannot_prove_this(s: &str) -> &str { s.trim() }
spec! { requires: s.is_char_boundary(i), ensures: ret == &s[..i] }
pub fn part(s: &str, i: usize) -> &str { &s[..i] }
spec! { ensures: ret == s.chars().all(|c| c.is_ascii_digit()) }
pub fn digits(s: &str) -> bool { s.chars().all(|c| c.is_ascii_digit()) }
spec! { ensures: ret == s.chars().count() }
pub fn many(s: &str) -> usize { s.chars().count() }
spec! { ensures: ret == s.chars().count() }
pub fn many_cannot_prove_this(s: &str) -> usize { s.len() }
spec! { ensures: ret == s.starts_with('a') }
pub fn begins(s: &str) -> bool { s.chars().next() == Some('a') }
spec! { ensures: ret == s.split_once('=') }
pub fn split(s: &str) -> Option<(&str, &str)> { let i = s.find('=')?; Some((&s[..i], &s[i + 1..])) }
spec! { ensures: ret.is_none() || !ret.unwrap().1.contains('=') }
pub fn split_cannot_prove_this(s: &str) -> Option<(&str, &str)> { s.split_once('=') }
spec! { ensures: s.eq_ignore_ascii_case(ret) }
pub fn upper(s: &str) -> String { s.to_ascii_uppercase() }
spec! { ensures: ret == s }
pub fn upper_cannot_prove_this(s: &str) -> String { s.to_ascii_uppercase() }
"#,
    );
    // What `rustc` would refuse, and an index of a text among it.
    none_is_proved(
        r#"
spec! { ensures: s.len() == 0 || s[0] == s[0] }
pub fn a(s: &str) {}
spec! { ensures: s.first().is_none() || s.first().is_some() }
pub fn b(s: &str) {}
spec! { ensures: s.iter().all(|x| *x == *x) }
pub fn c(s: &str) {}
spec! { ensures: s.contains(97) || !s.contains(97) }
pub fn d(s: &str) {}
spec! { ensures: s.trim() == s.trim() }
pub fn e(s: &[u8]) {}
// It panics in a clause as in the code.
spec! { ensures: s[1..].len() + 1 == s.len() }
pub fn f(s: &str) {}
"#,
    );
}

/// What is said of characters of ASCII says it of every byte.
#[test]
fn a_text_of_ascii_has_a_byte_for_each_character() {
    told_apart(
        r#"
spec! { requires: s.chars().all(|c| c.is_ascii_digit()) && i < s.len(), ensures: ret <= 9 }
pub fn digit(s: &str, i: usize) -> u8 { s.as_bytes()[i] - b'0' }
spec! {
    requires: s.chars().all(|c| c.is_ascii_digit() || c == 'é') && i < s.len(),
    ensures: ret <= 9,
}
pub fn digit_cannot_prove_this(s: &str, i: usize) -> u8 { s.as_bytes()[i].wrapping_sub(b'0') }

spec! { ensures: true }
pub fn number(s: &str) -> u32 {
    if !s.chars().all(|c| c.is_ascii_digit()) { return 0; }
    let (mut n, mut i) = (0u32, 0);
    while i < s.len() {
        n = n.wrapping_mul(10).wrapping_add((s.as_bytes()[i] - b'0') as u32);
        i += 1;
    }
    n
}

spec! { ensures: ret == s.bytes().all(|c| c.is_ascii_digit()) }
pub fn either_way(s: &str) -> bool { s.chars().all(|c| c.is_ascii_digit()) }
spec! { requires: s.chars().all(|c| c.is_ascii()) && i <= s.len(), ensures: true }
pub fn cut(s: &str, i: usize) -> &str { &s[..i] }
spec! { requires: s.chars().all(|c| c != ' ') && i <= s.len(), ensures: true }
pub fn cut_cannot_prove_this(s: &str, i: usize) -> &str { &s[..i] }
// The first of these is one that goes on with a character in front of them.
spec! {
    requires: s.bytes().skip(1).all(|c| c < 192),
    ensures: s.len() < 2 || s.as_bytes()[1] < 128,
}
pub fn behind_the_first_cannot_prove_this(s: &str) {}
"#,
    );
}

/// There are hundreds of pairs of bytes here, and each two at one index are the same byte. An
/// input of more than a few bytes is found all the same.
#[test]
fn a_long_text_does_not_take_all_the_room() {
    told_apart(
        r#"
spec! { ensures: ret.is_none() || ret.unwrap() + 20 <= s.len() }
pub fn long(s: &str) -> Option<usize> { s.find("aaaaaaaaaaaaaaaaaaaa") }
spec! { ensures: ret.is_none() || ret.unwrap() + 21 <= s.len() }
pub fn long_cannot_prove_this(s: &str) -> Option<usize> { s.find("aaaaaaaaaaaaaaaaaaaa") }
"#,
    );
}

/// Bytes that were put into a buffer one by one, as a number is written, are a text when they
/// are UTF-8, and only where something was written.
#[test]
fn a_text_is_made_in_a_buffer_that_was_not_filled() {
    let of = |rest: &str| {
        format!(
            "use std::mem::MaybeUninit;
unsafe fn text(w: &[MaybeUninit<u8>]) -> &str {{
    unsafe {{ std::str::from_utf8_unchecked(&*(w as *const [MaybeUninit<u8>] as *const [u8])) }}
}}
{rest}"
        )
    };
    told_apart(&of("
/// ensures: ret.len() == 2 && ret.as_bytes()[1] == 98
pub fn at_the_end(buf: &mut [MaybeUninit<u8>; 4]) -> &str {
    buf[2].write(b'a');
    buf[3].write(b'b');
    unsafe { text(&buf[2..]) }
}

/// ensures: ret.len() == 2
pub fn no_text_cannot_prove_this(buf: &mut [MaybeUninit<u8>; 4]) -> &str {
    buf[2].write(b'a');
    buf[3].write(200);
    unsafe { text(&buf[2..]) }
}

/// requires: at <= 2
/// ensures: ret.len() == 2
pub fn somewhere(buf: &mut [MaybeUninit<u8>; 4], at: usize) -> &str {
    buf[at].write(b'a');
    buf[at + 1].write(b'b');
    unsafe { text(&buf[at..at + 2]) }
}

/// ensures: ret.len() >= 1 && ret.len() <= 3
pub fn a_number(buf: &mut [MaybeUninit<u8>; 3], mut n: u8) -> &str {
    let mut at = 3;
    loop {
        at -= 1;
        buf[at].write(b'0' + n % 10);
        n /= 10;
        if n == 0 {
            break;
        }
    }
    unsafe { text(&buf[at..]) }
}

/// ensures: ret.len() <= 2
pub fn a_number_cannot_prove_this(buf: &mut [MaybeUninit<u8>; 3], mut n: u8) -> &str {
    let mut at = 3;
    loop {
        at -= 1;
        buf[at].write(b'0' + n % 10);
        n /= 10;
        if n == 0 {
            break;
        }
    }
    unsafe { text(&buf[at..]) }
}
"));
    none_is_proved(&of("
/// ensures: true
pub fn one_too_many(buf: &mut [MaybeUninit<u8>; 4]) -> &str {
    buf[3].write(b'a');
    unsafe { text(&buf[2..]) }
}
/// ensures: true
pub fn all(buf: &[MaybeUninit<u8>]) -> &str { unsafe { text(buf) } }
"));
}

#[test]
fn a_character_is_written_into_a_buffer() {
    told_apart(
        r#"
/// ensures: ret == c.len_utf8()
pub fn a(c: char) -> usize { let mut b = [0u8; 4]; c.encode_utf8(&mut b).len() }
/// ensures: ret == 1
pub fn a_cannot_prove_this(c: char) -> usize { let mut b = [0u8; 4]; c.encode_utf8(&mut b).len() }
/// requires: b.len() >= 4
/// ensures: c >= '\u{80}' || b[0] == c as u8 && b[1] == old(b[1])
pub fn b(c: char, b: &mut [u8]) { c.encode_utf8(b); }
/// requires: b.len() >= 4
/// ensures: b[1] == old(b[1])
pub fn b_cannot_prove_this(c: char, b: &mut [u8]) { c.encode_utf8(b); }
/// ensures: true
pub fn c_cannot_prove_this(c: char, b: &mut [u8; 3]) { c.encode_utf8(b); }
/// requires: c < '\u{10000}'
/// ensures: b[3] == old(b[3])
pub fn d(c: char, b: &mut [u8; 4]) { c.encode_utf8(b); }
/// ensures: ret == Some(c)
pub fn e(c: char) -> Option<char> { let mut b = [0u8; 4]; c.encode_utf8(&mut b).chars().next() }
/// ensures: ret == Some('a')
pub fn e_cannot_prove_this(c: char) -> Option<char> { let mut b = [0u8; 4]; c.encode_utf8(&mut b).chars().next() }
/// ensures: ret == c.len_utf8()
pub fn f(c: char) -> usize { let mut b = [0; 4]; let s: &str = c.encode_utf8(&mut b); s.as_bytes().len() }
/// ensures: ret[4] == 7 && ret[0] == 7
pub fn g(c: char) -> [u8; 6] { let mut b = [7; 6]; if c < '\u{800}' { c.encode_utf8(&mut b[1..4]); } b }
/// ensures: ret[2] == 7
pub fn g_cannot_prove_this(c: char) -> [u8; 6] { let mut b = [7; 6]; if c < '\u{800}' { c.encode_utf8(&mut b[1..4]); } b }
"#,
    );
}

#[test]
fn a_string_is_written_to_like_any_writer() {
    sorted(
        r#"
use std::fmt::{Result, Write};
/// ensures: ret.len() == 2 && ret.as_bytes()[1] == b'x'
pub fn chars() -> String { let mut s = String::new(); s.write_char('a').unwrap(); s.write_char('x').unwrap(); s }
/// ensures: ret.len() == s.len() + n
pub fn text(s: &str, n: usize) -> String {
    let mut out = String::new();
    out.write_str(s).unwrap();
    for _ in 0..n { out.write_char('.').unwrap(); }
    out
}
/// ensures: 1 <= ret.len() && ret.len() <= 4
pub fn wide(c: char) -> String { let mut s = String::new(); s.write_char(c).unwrap(); s }
/// ensures: ret.len() == 1
pub fn wide_cannot_prove_this(c: char) -> String { let mut s = String::new(); s.write_char(c).unwrap(); s }
/// ensures: s.len() == old(s.len()) + 1
pub fn behind(s: &mut String) -> Result { s.write_char('q') }
/// ensures: s.len() == old(s.len())
pub fn behind_cannot_prove_this(s: &mut String) -> Result { s.write_char('q') }
pub fn error_cannot_prove_this(s: &mut String) { s.write_str("a").unwrap_err(); }
fn to<W: Write>(w: &mut W, c: char) -> Result { w.write_str("c: ")?; w.write_char(c) }
/// ensures: ret.len() >= 4
pub fn through(c: char) -> String { let mut s = String::new(); to(&mut s, c).unwrap(); s }
"#,
    );
}

/// Which number a text is that has more than 64 bits is not described, and neither is whether it is
/// one. What holds whatever it is is shown, and what does not is left open.
#[test]
fn a_number_of_128_bits_that_is_read_can_be_any() {
    sorted(
        r#"
pub fn read(s: &str) -> u128 { s.parse().unwrap_or(0) }
/// ensures: ret <= u128::MAX / 2
pub fn halved(s: &str) -> u128 { u128::from_str_radix(s, 16).map_or(0, |n| n / 2) }
pub fn more_is_not_known(s: &str) -> i128 { s.parse::<i128>().map_or(0, |n| n + 1) }
/// ensures: ret < 5
pub fn small_is_not_known(s: &str) -> u128 { s.parse().unwrap_or(0) }
/// ensures: s != "7" || ret == 7
pub fn seven_is_not_known(s: &str) -> u128 { s.parse().unwrap_or(0) }
pub fn unwrapped_is_not_known(s: &str) -> u128 { s.parse().unwrap() }
/// requires: radix < 50
pub fn in_radix_cannot_prove_this(s: &str, radix: u32) -> bool {
    u128::from_str_radix(s, radix).is_ok()
}
"#,
    );
}
