//! The little JSON the frontend needs: a string field of Cargo's own output.

use std::path::PathBuf;

/// The byte index of the `"` that closes the JSON string whose opening quote is just
/// before `start`, skipping `\X` escape pairs so an escaped quote (`\"`) does not end
/// the string early.
#[cfg(feature = "std")]
pub(super) fn json_string_end(bytes: &[u8], start: usize) -> Option<usize> {
    let mut k = start;
    while k < bytes.len() {
        match bytes[k] {
            b'\\' => k += 2,
            b'"' => return Some(k),
            _ => k += 1,
        }
    }
    None
}

/// After a key's closing quote at byte `from`, skip whitespace and `:`, then read the
/// JSON string value, decoding `\\`, `\"`, `\n`, `\t`, `\r`, `\/` and `\uXXXX`.
///
/// The decoded bytes are collected and validated as UTF-8 at the end: a non-ASCII
/// character is several bytes, and decoding each byte with `byte as char` would turn
/// `artefácts` into `artefÃ¡cts`, so the dependency search would look in the wrong
/// directory.
#[cfg(feature = "std")]
pub(super) fn read_json_string(bytes: &[u8], from: usize) -> Option<PathBuf> {
    let mut j = from;
    while j < bytes.len() && bytes[j].is_ascii_whitespace() {
        j += 1;
    }
    if j >= bytes.len() || bytes[j] != b':' {
        return None;
    }
    j += 1;
    while j < bytes.len() && bytes[j].is_ascii_whitespace() {
        j += 1;
    }
    if j >= bytes.len() || bytes[j] != b'"' {
        return None;
    }
    j += 1;
    let mut out: Vec<u8> = Vec::new();
    while j < bytes.len() {
        match bytes[j] {
            b'"' => return String::from_utf8(out).ok().map(PathBuf::from),
            b'\\' => {
                j += 1;
                if j < bytes.len() {
                    match bytes[j] {
                        b'n' => out.push(b'\n'),
                        b't' => out.push(b'\t'),
                        b'r' => out.push(b'\r'),
                        b'u' => {
                            if j + 4 < bytes.len() {
                                let hex = std::str::from_utf8(&bytes[j + 1..j + 5]).ok()?;
                                let cp = u32::from_str_radix(hex, 16).ok()?;
                                let ch = char::from_u32(cp)?;
                                let mut buf = [0u8; 4];
                                out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                                j += 4;
                            }
                        }
                        // `\"`, `\\`, `\/` decode to the escaped byte itself.
                        o => out.push(o),
                    }
                }
            }
            o => out.push(o),
        }
        j += 1;
    }
    None
}
