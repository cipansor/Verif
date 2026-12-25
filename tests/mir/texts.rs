//! What is known of a `str` and a `String`, and what their methods do.

use crate::support::told_apart;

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
