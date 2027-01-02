//! Paths, as a dump prints them: `a::b`, `Vec::<u8>::push`, `<S as Tr<u8>>::m::<T>`.

use crate::mir::parse::text::split_top_level;
use crate::mir::parse::ty::Ty;

/// What stands between the first `<` and the `>` that closes it.
pub(crate) fn angle_inner(s: &str) -> Option<&str> {
    let open = s.find('<')?;
    let mut depth = 0usize;
    for (i, c) in s[open..].char_indices() {
        match c {
            '<' => depth += 1,
            '>' if s[..open + i].ends_with('-') => {}
            '>' => {
                depth -= 1;
                if depth == 0 {
                    return Some(s[open + 1..open + i].trim());
                }
            }
            _ => {}
        }
    }
    None
}

/// The type arguments of a path, by position. Lifetimes are left out.
pub(crate) fn type_args(name: &str) -> Vec<Ty> {
    let inner = angle_inner(name).unwrap_or("");
    let args = split_top_level(inner, ',');
    args.iter().filter(|a| !a.starts_with('\'')).map(|a| Ty::parse(a)).collect()
}

/// A path without its arguments: `std::vec::Vec::<u8>` is `std::vec::Vec`.
pub(crate) fn type_head(name: &str) -> &str {
    let head = name.split('<').next().unwrap_or(name).trim();
    head.strip_suffix("::").unwrap_or(head)
}

/// A path without the arguments that are anywhere in it: `E::<u8>::A` is `E::A`.
pub(crate) fn without_arguments(path: &str) -> String {
    let (mut depth, mut before, mut kept) = (0, ' ', String::new());
    for c in path.trim().chars() {
        match c {
            '<' => depth += 1,
            '>' if before != '-' => depth -= 1,
            _ if depth == 0 => kept.push(c),
            _ => {}
        }
        before = c;
    }
    kept.trim_end_matches(':').replace("::::", "::")
}

/// The path of a standard library item below its crate: `std::vec::Vec` is
/// `vec::Vec`. `None` for a path that does not start in the standard library.
pub(crate) fn std_path(head: &str) -> Option<&str> {
    ["std::", "core::", "alloc::"].iter().find_map(|c| head.strip_prefix(c))
}

/// Whether the standard library has the type of this path, which is without the name of its crate,
/// by another name too. `rustc` prints that one.
pub(crate) fn is_std_alias(path: &str) -> bool {
    const MORE: [&str; 9] = [
        "LayoutErr",
        "LockResult",
        "PanicInfo",
        "ParseError",
        "RawFd",
        "RawHandle",
        "RawOsError",
        "RawSocket",
        "TryLockResult",
    ];
    let name = tail(path);
    let of_c = name.starts_with("c_") || name.ends_with("_t");
    path.starts_with("primitive::") || path.starts_with("simd::") || of_c || MORE.contains(&name)
}

/// Whether a path of the standard library, without the name of its crate, is another name of a
/// type that has none there, such as a number. What the numbers of C are hangs on the target.
pub(crate) fn can_stand_for(path: &str, ty: &str) -> bool {
    if let Some(name) = path.strip_prefix("primitive::") {
        return name == ty;
    }
    let of: &[&str] = match tail(path) {
        "c_char" => &["i8", "u8"],
        "c_schar" => &["i8"],
        "c_uchar" => &["u8"],
        "c_short" => &["i16"],
        "c_ushort" => &["u16"],
        "c_int" => &["i16", "i32"],
        "c_uint" => &["u16", "u32"],
        "c_long" => &["i32", "i64"],
        "c_ulong" => &["u32", "u64"],
        "c_longlong" => &["i64"],
        "c_ulonglong" => &["u64"],
        "c_float" => &["f32"],
        "c_double" => &["f32", "f64"],
        "RawFd" => &["i32"],
        "ParseError" => &["!"],
        _ => &[],
    };
    of.contains(&ty)
}

/// Whether two paths of the standard library, without the names of its crates, are of one type
/// that is in two modules of it.
pub(crate) fn is_one_of_std(a: &str, b: &str) -> bool {
    const TWICE: [(&str, &str); 9] = [
        ("collections::binary_heap::BinaryHeap", "collections::BinaryHeap"),
        ("collections::btree_map::BTreeMap", "collections::BTreeMap"),
        ("collections::btree_set::BTreeSet", "collections::BTreeSet"),
        ("collections::hash_map::DefaultHasher", "hash::DefaultHasher"),
        ("collections::hash_map::HashMap", "collections::HashMap"),
        ("collections::hash_map::RandomState", "hash::RandomState"),
        ("collections::hash_set::HashSet", "collections::HashSet"),
        ("collections::linked_list::LinkedList", "collections::LinkedList"),
        ("collections::vec_deque::VecDeque", "collections::VecDeque"),
    ];
    let one = |p: &str| TWICE.iter().find(|(of, _)| *of == p).map(|(_, by)| *by);
    one(a).unwrap_or(a) == one(b).unwrap_or(b)
}

/// Whether `path` ends with the whole segments of `suffix`, and is longer.
pub(crate) fn is_path_suffix(path: &str, suffix: &str) -> bool {
    let rest = path.strip_suffix(suffix);
    !suffix.is_empty() && rest.is_some_and(|r| r.ends_with("::"))
}

/// The last segment of a plain path.
pub(crate) fn tail(path: &str) -> &str {
    path.rsplit("::").next().unwrap_or(path)
}

/// Split a path at its last `::` outside brackets. A turbofish stays with the segment
/// it belongs to: `Vec::<u8>::push` splits before `push`.
pub(crate) fn split_last(path: &str) -> (&str, &str) {
    let mut at = None;
    for (i, end) in ends_of_segments(path) {
        // `::<impl u8>` with more after it is a segment of its own; `::<u8>` is arguments, and
        // so is an `impl Tr` at the end.
        let is_impl = path[i..].starts_with("::<impl ") && end < path.len();
        if !path[i..].starts_with("::<") || is_impl {
            at = Some(i);
        }
    }
    match at {
        Some(i) => (&path[..i], &path[i + 2..]),
        None => ("", path),
    }
}

/// Split `core::num::<impl u8>`, in which a method can be, at the `impl`: the module and the type.
pub(crate) fn split_impl(path: &str) -> Option<(&str, &str)> {
    let last = ends_of_segments(path).last().copied();
    let (module, block) = last.map_or(("", path), |(i, _)| (&path[..i], &path[i + 2..]));
    Some((module, block.strip_prefix("<impl ")?.strip_suffix('>')?))
}

/// Each `::` of a path that is outside of brackets, with where what comes after it ends.
fn ends_of_segments(path: &str) -> Vec<(usize, usize)> {
    let b = path.as_bytes();
    let (mut depth, mut all, mut i) = (0i32, Vec::<(usize, usize)>::new(), 0);
    while i < b.len() {
        match b[i] {
            b'<' | b'(' | b'[' | b'{' => depth += 1,
            b'>' if i > 0 && b[i - 1] == b'-' => {}
            b'>' | b')' | b']' | b'}' => depth -= 1,
            b':' if depth == 0 && b.get(i + 1) == Some(&b':') => {
                all.last_mut().into_iter().for_each(|(_, end)| *end = i);
                all.push((i, path.len()));
                i += 1;
            }
            _ => {}
        }
        i += 1;
    }
    all
}

/// Split `T as Trait` at the ` as ` outside every bracket.
pub(crate) fn split_as(s: &str) -> (&str, Option<&str>) {
    let mut depth = 0i32;
    let b = s.as_bytes();
    for i in 0..b.len() {
        match b[i] {
            b'<' | b'(' | b'[' | b'{' => depth += 1,
            b'>' if i > 0 && b[i - 1] == b'-' => {}
            b'>' | b')' | b']' | b'}' => depth -= 1,
            b' ' if depth == 0 && s[i..].starts_with(" as ") => {
                return (&s[..i], Some(&s[i + 4..]));
            }
            _ => {}
        }
    }
    (s, None)
}

/// A printed path or type with each parameter in it replaced by what `known` says it is.
///
/// A parameter stands alone: `T` in `m::T`, in `T::<u8>` after `as `, and inside a
/// closure's `{…}` is some other name. `impl Tr`, the type of an argument written so, is
/// a parameter spelt with two words. What `known` gives for `{}` is put after a closure's
/// type, so that the closures of two instances of one function are two types.
pub(crate) fn substitute_text(text: &str, known: &dyn Fn(&str) -> Option<Ty>) -> String {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = String::new();
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        if c == '{' {
            let end = rest.find('}').map_or(rest.len(), |i| i + 1);
            out.push_str(&rest[..end]);
            if let (true, Some(tag)) = (rest.starts_with("{closure@"), known("{}")) {
                out.push_str(&tag.label());
            }
            rest = &rest[end..];
            continue;
        }
        if !word(c) {
            out.push(c);
            rest = &rest[c.len_utf8()..];
            continue;
        }
        if rest.starts_with("impl ") {
            // It runs to the bracket or ` as ` that ends the type.
            let len = impl_type_len(rest);
            // `core::num::<impl u8>::pow` is in an `impl`, and `f::<impl Tr>` is given a type.
            let goes_on = rest[len..].strip_prefix(">::").is_some_and(|t| t.starts_with(word));
            let is_a_block = out.ends_with("::<") && goes_on;
            if let Some(ty) = known(&rest[..len]).filter(|_| !is_a_block) {
                out.push_str(&ty.label());
                rest = &rest[len..];
                continue;
            }
        }
        let len = rest.find(|c| !word(c)).unwrap_or(rest.len());
        let name = &rest[..len];
        let alone = !out.ends_with("::") && !out.ends_with(" as ") && !out.ends_with('\'');
        match known(name).filter(|_| alone) {
            Some(ty) => out.push_str(&ty.label()),
            None => out.push_str(name),
        }
        rest = &rest[len..];
    }
    out
}

/// Every `impl Tr` a type is made of, outermost first.
pub(crate) fn impl_types(ty: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut from = 0;
    while let Some(i) = ty[from..].find("impl ").map(|i| from + i) {
        let whole = ty[..i].chars().next_back().is_none_or(|c| !(c.is_alphanumeric() || c == '_'));
        let len = if whole { impl_type_len(&ty[i..]) } else { "impl ".len() };
        if whole {
            out.push(&ty[i..i + len]);
        }
        from = i + len;
    }
    out
}

/// How much of `s`, which starts with `impl `, is the type.
pub(crate) fn impl_type_len(s: &str) -> usize {
    let mut depth = 0i32;
    for (i, c) in s.char_indices() {
        match c {
            '<' | '(' | '[' => depth += 1,
            '>' if s[..i].ends_with('-') => {}
            '>' | ')' | ']' | ',' | ';' if depth == 0 => return i,
            '>' | ')' | ']' => depth -= 1,
            ' ' if depth == 0 && s[i..].starts_with(" as ") => return i,
            _ => {}
        }
    }
    s.len()
}

/// A text with each `<impl at FILE:L:C: L:C>` of a name in it shortened to the file's name
/// and the line, which is where a reader finds it, and does not change when the crate is in
/// another directory.
pub(crate) fn readable(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find("<impl at ") {
        out.push_str(&rest[..i]);
        let after = &rest[i + "<impl at ".len()..];
        let Some(end) = after.find('>') else { break };
        // From the right, since a path can have a colon of its own.
        let start = after[..end].split(": ").next().unwrap_or_default();
        let mut parts = start.rsplitn(3, ':').skip(1);
        let (line, file) = (parts.next().unwrap_or_default(), parts.next().unwrap_or(start));
        let file = file.rsplit(['/', '\\']).next().unwrap_or(file);
        out.push_str(&format!("<impl at {file}:{line}>"));
        rest = &after[end + 1..];
    }
    out.push_str(rest);
    out
}

/// What everybody calls by its name alone.
const BY_NAME: [&str; 51] = [
    "Add",
    "AddAssign",
    "AsMut",
    "AsRef",
    "BitAnd",
    "BitAndAssign",
    "BitOr",
    "BitOrAssign",
    "BitXor",
    "BitXorAssign",
    "Box",
    "BuildHasher",
    "Clone",
    "Debug",
    "Default",
    "Deref",
    "DerefMut",
    "Display",
    "Div",
    "DivAssign",
    "DoubleEndedIterator",
    "Drop",
    "Eq",
    "Extend",
    "Fn",
    "FnMut",
    "FnOnce",
    "From",
    "FromStr",
    "Hash",
    "Hasher",
    "Index",
    "IndexMut",
    "Into",
    "IntoIterator",
    "Iterator",
    "Mul",
    "Neg",
    "Not",
    "Option",
    "Ord",
    "PartialEq",
    "PartialOrd",
    "Rem",
    "Result",
    "Shl",
    "Shr",
    "String",
    "Sub",
    "Vec",
    "Write",
];

/// A text of a report without the paths of what everybody calls by its name alone:
/// `<T as Clone>::clone`.
pub(crate) fn said(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find("std::") {
        let is_start = !rest[..i].ends_with(|c: char| c.is_alphanumeric() || "_:".contains(c));
        let end = rest[i..].find(|c: char| !(c.is_alphanumeric() || "_:".contains(c)));
        let path = &rest[i..end.map_or(rest.len(), |end| i + end)];
        // `std::vec::Vec::<u8>`
        let of = path.trim_end_matches(':');
        out.push_str(&rest[..i]);
        out.push_str(if is_start && BY_NAME.contains(&tail(of)) { tail(of) } else { of });
        out.push_str(&path[of.len()..]);
        rest = &rest[i + path.len()..];
    }
    out.push_str(rest);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_everybody_knows_is_said_without_its_path() {
        for (from, to) in [
            ("<T as std::clone::Clone>::clone", "<T as Clone>::clone"),
            (
                "<my_std::ops::Add as std::ops::Add<std::io::Error>>::add",
                "<my_std::ops::Add as Add<std::io::Error>>::add",
            ),
            ("std::vec::Vec::<std::string::String>::push", "Vec::<String>::push"),
            ("std::mem::take::<a::std::ops::Mul>", "std::mem::take::<a::std::ops::Mul>"),
        ] {
            assert_eq!(said(from), to);
        }
    }

    #[test]
    fn a_parameter_is_replaced_where_it_stands_alone() {
        let known = |n: &str| match n {
            "T" => Some(Ty::Other("m::S<u8>".into())),
            "N" => Some(Ty::Other("4".into())),
            "Self" => Some(Ty::U8),
            "impl Tr<T>" => Some(Ty::U16),
            _ => None,
        };
        for (from, to) in [
            ("<T as Tr>::m::<N>", "<m::S<u8> as Tr>::m::<4>"),
            ("<T as T>::m", "<m::S<u8> as T>::m"),
            ("m::T::new", "m::T::new"),
            ("Vec::<T>::push", "Vec::<m::S<u8>>::push"),
            ("<Self as Tr<T>>::a", "<u8 as Tr<m::S<u8>>>::a"),
            ("{closure@T.rs:1:2: 3:4}", "{closure@T.rs:1:2: 3:4}"),
            ("<impl Tr<T> as Tr<T>>::b", "<u16 as Tr<m::S<u8>>>::b"),
            ("core::num::<impl u8>::pow", "core::num::<impl u8>::pow"),
            ("f::<impl Tr<T>>", "f::<u16>"),
            ("m::f::<impl Tr<T>, T>", "m::f::<u16, m::S<u8>>"),
            ("m::<impl Tr<T>>::f", "m::<impl Tr<m::S<u8>>>::f"),
            ("TT", "TT"),
        ] {
            assert_eq!(substitute_text(from, &known), to);
        }
        assert_eq!(Ty::parse("&mut [T; N]").substitute(&known), Ty::parse("&mut [m::S<u8>; 4]"));
    }

    #[test]
    fn a_path_splits_at_its_last_segment() {
        assert_eq!(split_last("Vec::<u8>::push"), ("Vec::<u8>", "push"));
        assert_eq!(split_last("a::f::<u8>"), ("a", "f::<u8>"));
        assert_eq!(split_last("core::num::<impl u8>::pow"), ("core::num::<impl u8>", "pow"));
        assert_eq!(split_last("f"), ("", "f"));
        assert_eq!(split_last("a::f::<impl Tr<u8>>"), ("a", "f::<impl Tr<u8>>"));
        assert_eq!(split_last("f::<impl Fn() -> u8, u8>"), ("", "f::<impl Fn() -> u8, u8>"));
        assert_eq!(split_last("<impl u8>::pow"), ("<impl u8>", "pow"));
        assert_eq!(split_impl("core::num::<impl u8>"), Some(("core::num", "u8")));
        assert_eq!(split_impl("<impl m::S<u8>>"), Some(("", "m::S<u8>")));
        assert_eq!((split_impl("core::num"), split_impl("a::<u8>")), (None, None));
        assert!(is_path_suffix("a::b::c", "b::c") && !is_path_suffix("a::bc", "c"));
        assert!(!is_path_suffix("a", "a"));
    }

    #[test]
    fn an_impl_is_shown_by_its_file_and_line() {
        for (from, to) in [
            ("m::<impl at /a/b/src/m.rs:66:1: 66:43>::len", "m::<impl at m.rs:66>::len"),
            (
                "`<impl at C:\\x\\y.rs:7:1: 9:2>::f` and `<impl at z.rs:1:1: 1:9>::g`",
                "`<impl at y.rs:7>::f` and `<impl at z.rs:1>::g`",
            ),
            ("<S as T>::f", "<S as T>::f"),
        ] {
            assert_eq!(readable(from), to);
        }
    }
}
