//! Impl headers, imports and attributes.

use crate::mir::spec::attrs::{is_cfg_use, split_leading_attrs, strip_visibility};
use crate::mir::spec::extract::{extract, split_clauses};
use crate::mir::spec::imports::{is_use_start, module_imports};
use crate::mir::spec::scopes::{impl_trait, line_scopes};

/// The trait an `impl` block implements is read from its header, and an
/// inherent `impl` has none.
///
/// This is what separates a local `impl From<u8> for u16` from the standard
/// library's when both own `u16` and both spell their method `from`. The path
/// is kept whole (`std::convert::From`), because a bare `From` is *not* a
/// suffix of the qualified path a call prints for the library trait, and that
/// non-match is the guard. See [`Specs::impl_traits`].
#[test]
fn impl_trait_reads_the_trait_and_refuses_an_inherent_impl() {
    assert_eq!(impl_trait("impl From<u8> for u16 {"), Some("From".to_string()));
    assert_eq!(
        impl_trait("impl std::convert::From<u8> for u16 {"),
        Some("std::convert::From".to_string())
    );
    assert_eq!(impl_trait("impl core::cmp::Ord for Foo {"), Some("core::cmp::Ord".to_string()));
    // An `impl<T>` parameter list is skipped, as for the owner.
    assert_eq!(impl_trait("impl<T> From<T> for Wrapper<T> {"), Some("From".to_string()));
    // `unsafe impl` still names its trait.
    assert_eq!(impl_trait("unsafe impl Send for Foo {}"), Some("Send".to_string()));
    // An inherent impl has no trait.
    assert_eq!(impl_trait("impl u16 {"), None);
    assert_eq!(impl_trait("impl<T> Wrapper<T> {"), None);
    // A nested type argument does not end the path early.
    assert_eq!(impl_trait("impl Convert<Option<u8>> for Foo {"), Some("Convert".to_string()));
}

/// The `impl_traits` map is keyed by the `impl` keyword's location -- the same
/// key as `impl_owners` -- and qualifies the trait with its enclosing module.
///
/// A call prints a module-local trait with its module (`<u16 as m::From<u8>>::from`),
/// so the recorded path must carry that module too, or the guard would refuse a
/// legitimate local impl. A crate-root impl keeps its bare path.
#[test]
fn impl_traits_are_keyed_by_location_and_module_qualified() {
    let src = "mod m {\n    pub trait From<T> { fn from(t: T) -> Self; }\n    \
                   impl From<u8> for u16 { fn from(_t: u8) -> u16 { 7 } }\n}\n\
                   struct Wrapper(u8);\n\
                   impl Wrapper { fn make() -> Wrapper { Wrapper(0) } }\n";
    let specs = extract(src);
    // `impl From` is on line 3; the module `m` prefixes it.
    assert_eq!(specs.impl_traits.get(&(3, 5)), Some(&"m::From".to_string()));
    assert_eq!(specs.impl_owners.get(&(3, 5)), Some(&"u16".to_string()));
    // The inherent `impl Wrapper` on line 6 has an owner but no trait.
    assert_eq!(specs.impl_owners.get(&(6, 1)), Some(&"Wrapper".to_string()));
    assert_eq!(specs.impl_traits.get(&(6, 1)), None);
}

/// `split_leading_attrs` peels every leading attribute and reports a `#[cfg]`
/// among them, so a same-line attribute cannot hide the item behind it.
#[test]
fn leading_attributes_are_peeled_and_a_cfg_is_reported() {
    // No attribute: the line is returned unchanged and no `cfg` is seen.
    assert_eq!(split_leading_attrs("use a::B;"), ("use a::B;", false));
    // A bare attribute on its own line is peeled.
    assert_eq!(split_leading_attrs("#[cfg(any())] use a::B;"), ("use a::B;", true));
    // Two attributes: the `cfg` is reported even when it is not the first.
    assert_eq!(split_leading_attrs("#[allow(unused)] #[cfg(test)] use a::B;"), ("use a::B;", true));
    // A non-`cfg` attribute is peeled but not reported.
    assert_eq!(split_leading_attrs("#[allow(dead_code)] use a::B;"), ("use a::B;", false));
    // The body's own brackets nest, so the attribute ends at its own `]`.
    assert_eq!(
        split_leading_attrs("#[cfg(all(unix, target_os = \"linux\"))] use a::B;"),
        ("use a::B;", true)
    );
    // `cfg_attr` is a `cfg`-family attribute, so it is reported too.
    assert_eq!(split_leading_attrs("#[cfg_attr(x, allow(y))] use a::B;"), ("use a::B;", true));
}

/// `is_use_start` sees a `use` behind a same-line attribute, and `strip_visibility`
/// reads the visibility that follows one.
#[test]
fn a_use_behind_a_same_line_attribute_is_still_an_import() {
    assert!(is_use_start("#[cfg(all())] use std::convert::From;"));
    assert!(is_use_start("#[allow(unused)] pub(crate) use a::B;"));
    assert!(!is_use_start("#[allow(unused)] let x = 1;"));
    // A visibility behind a same-line attribute is stripped as before.
    assert_eq!(strip_visibility("#[allow(x)] pub(crate) use a::B;"), "use a::B;");
}

/// A `#[cfg]`-conditional import never displaces an unconditional binding, but a
/// later unconditional one still wins over an earlier conditional.
#[test]
fn a_cfg_import_does_not_displace_a_live_binding() {
    // Two modules at the same depth: line 1 `m`, and the crate root for the rest.
    let lines: Vec<&str> = vec![
        "mod m {",
        "    use std::convert::From as Conv;",
        "    #[cfg(any())]",
        "    use crate::Other as Conv;",
        "}",
        "struct Other;",
        "use crate::Other as Root;",
    ];
    let scopes = line_scopes(&lines.join("\n"));
    let imports = module_imports(&scopes, &lines);
    // The module `m` keeps `Conv` bound to the standard trait: the disabled
    // conditional did not overwrite the live unconditional binding.
    let m = &imports[1];
    assert_eq!(m.get("Conv"), Some(&"std::convert::From".to_string()));
    // The crate-root `Root` import is read as usual.
    assert_eq!(imports[6].get("Root"), Some(&"crate::Other".to_string()));
}

/// A conditional binding that is the *only* one still binds, and a later
/// unconditional binding replaces an earlier conditional one.
#[test]
fn a_conditional_binding_is_held_below_an_unconditional_one() {
    let lines: Vec<&str> = vec![
        "mod m {",
        "    #[cfg(all())] use std::convert::From as Conv;",
        "    pub struct Local;",
        "}",
    ];
    let scopes = line_scopes(&lines.join("\n"));
    let imports = module_imports(&scopes, &lines);
    // Only a conditional binding: it is applied, so the impl it names resolves.
    assert_eq!(imports[1].get("Conv"), Some(&"std::convert::From".to_string()));

    let lines: Vec<&str> = vec![
        "mod m {",
        "    #[cfg(any())] use crate::Other as Conv;",
        "    use std::convert::From as Conv;",
        "}",
    ];
    let scopes = line_scopes(&lines.join("\n"));
    let imports = module_imports(&scopes, &lines);
    // The unconditional binding comes later and replaces the conditional one.
    assert_eq!(imports[1].get("Conv"), Some(&"std::convert::From".to_string()));
}

/// `is_cfg_use` reads a `#[cfg]` that spans lines, and does not read an
/// attribute belonging to a different item.
#[test]
fn a_multiline_cfg_attribute_is_seen_above_a_use() {
    // A one-line `#[cfg]` above the `use` is seen (the pre-existing case).
    let lines: Vec<&str> = vec!["#[cfg(any())]", "use a::B as C;"];
    assert!(is_cfg_use(&lines, 1));

    // A `#[cfg]` that wraps: the line above the `use` is its closing `)]`, so a
    // one-line look misses it. The whole attribute must be read.
    let lines: Vec<&str> = vec!["#[cfg(all(", "    any(),", "))]", "use a::B as C;"];
    assert!(is_cfg_use(&lines, 3), "a multi-line cfg must still be seen");

    // A non-`cfg` attribute above the `use` is not a condition.
    let lines: Vec<&str> = vec!["#[allow(unused)]", "use a::B as C;"];
    assert!(!is_cfg_use(&lines, 1));

    // A non-attribute line (an earlier item's text) ends the block: the `#[cfg]`
    // above it belongs to that item, not to this `use`.
    let lines: Vec<&str> = vec!["#[cfg(any())]", "struct X;", "use a::B as C;"];
    assert!(!is_cfg_use(&lines, 2), "a non-attribute line ends the attribute block");

    // A blank line also ends the block.
    let lines: Vec<&str> = vec!["#[cfg(any())]", "", "use a::B as C;"];
    assert!(!is_cfg_use(&lines, 2), "a blank line ends the attribute block");

    // Two attributes, the `cfg` second, the first spanning a line: both belong to
    // the `use`, so the condition is seen.
    let lines: Vec<&str> = vec!["#[allow(", "    unused,", ")]", "#[cfg(any())]", "use a::B as C;"];
    assert!(is_cfg_use(&lines, 4), "a cfg below another attribute is still this item's");
}

/// A delimiter inside a quoted string or char literal is not a delimiter.
///
/// `#[doc = "("]` carries an unmatched `(` in a string. Counting it as a delimiter
/// makes the reader run past the attribute's real end, so a `#[cfg]` above it is
/// not read and a *disabled* import looks live -- the alias it displaces is the
/// lost proof this reader prevents. The reader must skip string and character
/// literal contents (honouring escapes) while matching `#[…]`.
#[test]
fn a_delimiter_inside_a_quoted_attribute_is_not_a_delimiter() {
    // A `#[cfg]` followed by a `#[doc = "("]`: the `(` is in a string, so the
    // attribute run still ends at the `]` and the condition is read.
    let lines: Vec<&str> = vec!["#[cfg(any())]", "#[doc = \"(\"]", "use a::B as C;"];
    assert!(is_cfg_use(&lines, 2), "an unmatched `(` in a string must not hide the cfg");

    // The same with the bracket characters that would otherwise close the run.
    let lines: Vec<&str> = vec!["#[cfg(any())]", "#[doc = \"]\"]", "use a::B as C;"];
    assert!(is_cfg_use(&lines, 2), "a `]` in a string must not close the attribute early");

    // An escaped quote does not end the string, so the `(` after it is still text.
    let lines: Vec<&str> = vec!["#[cfg(any())]", "#[doc = \"\\\"(\"]", "use a::B as C;"];
    assert!(is_cfg_use(&lines, 2), "an escaped quote must not end the string");

    // A char literal holding a delimiter is text too.
    let lines: Vec<&str> = vec!["#[cfg(any())]", "#[doc = ')']", "use a::B as C;"];
    assert!(is_cfg_use(&lines, 2), "a `)` in a char literal must not close the attribute");

    // A `cfg` whose own argument is a string containing a delimiter is still a
    // condition, and the run still ends where the attribute does.
    let lines: Vec<&str> = vec!["#[cfg(feature = \"(\")]", "#[doc = \")\"]", "use a::B as C;"];
    assert!(is_cfg_use(&lines, 2), "a quoted `(` in a cfg argument must not unbalance it");

    // A lifetime in an attribute is not an unclosed char literal: it must not make
    // the run unreadable, so the non-`cfg` case stays `false` and does not panic.
    let lines: Vec<&str> = vec!["#[allow('a)]", "use a::B as C;"];
    assert!(!is_cfg_use(&lines, 1), "a lifetime must not open a char literal");
}

/// A raw string's contents are opaque: a `\` does not escape, so the `"` that
/// follows it still closes the string.
///
/// `r"\"` is the two bytes `\` and `"`; the `"` ends the literal. Read as an
/// ordinary string, the `\` would escape it, the literal would swallow the rest
/// of the line, and the `#[cfg]` above would go unread -- a disabled import
/// would then displace a live alias, the lost proof this reader prevents. The
/// raw-string form carries an optional `b`/`c` prefix and any number of `#`
/// delimiters.
#[test]
fn a_raw_string_attribute_is_read_opaque() {
    // The reported shape: a raw string whose last character is a backslash.
    let lines: Vec<&str> = vec!["#[cfg(any())]", "#[doc = r\"\\\"]", "use a::B as C;"];
    assert!(is_cfg_use(&lines, 2), "a trailing backslash in a raw string must not hide the cfg");

    // A `#`-delimited raw string, whose contents may hold a bare `"`.
    let lines: Vec<&str> = vec!["#[cfg(any())]", "#[doc = r#\"a \" b\"#]", "use a::B as C;"];
    assert!(is_cfg_use(&lines, 2), "a raw string with hashes must be read whole");

    // A byte raw string, with the `b` prefix.
    let lines: Vec<&str> = vec!["#[cfg(any())]", "#[doc = br\"(\"]", "use a::B as C;"];
    assert!(is_cfg_use(&lines, 2), "a byte raw string must be read whole");

    // A raw string holding a delimiter that would otherwise unbalance the run.
    let lines: Vec<&str> = vec!["#[cfg(any())]", "#[doc = r\")\"]", "use a::B as C;"];
    assert!(is_cfg_use(&lines, 2), "a `)` inside a raw string must not close the attribute");
}

/// A comment is not code: a quote inside one does not open a string, and a
/// bracket inside one does not close the attribute.
///
/// Rust discards comments before parsing attributes, so a `"` in a comment is
/// not a string and a `]` in one is not the close. Counting them makes the
/// reader miss the attribute's real end and lose a following `#[cfg]` -- a
/// disabled import would displace a live alias, the lost proof this reader
/// prevents.
#[test]
fn a_comment_inside_an_attribute_is_not_code() {
    // A line comment with a quote, inside a multi-line `cfg`.
    let lines: Vec<&str> = vec!["#[cfg(any( // \" note", "))]", "use a::B as C;"];
    assert!(is_cfg_use(&lines, 2), "a quote in a line comment must not open a string");

    // A line comment with a closing bracket.
    let lines: Vec<&str> = vec!["#[cfg(any() // ]", ")]", "use a::B as C;"];
    assert!(is_cfg_use(&lines, 2), "a `]` in a line comment must not close the attribute");

    // A block comment with a quote, on one line.
    let lines: Vec<&str> = vec!["#[cfg(any())]", "#[doc = /* \" */ \"x\"]", "use a::B as C;"];
    assert!(is_cfg_use(&lines, 2), "a quote in a block comment must not open a string");

    // A block comment spanning lines.
    let lines: Vec<&str> = vec!["#[cfg(any())]", "#[doc = /* \"", "*/ \"x\"]", "use a::B as C;"];
    assert!(is_cfg_use(&lines, 3), "a multi-line block comment must be skipped whole");
}

/// A quoted attribute on the `use`'s own line does not hide the `use`.
///
/// [`split_leading_attrs`] peels leading attributes to reach the `use` behind
/// them. A `(` inside a string in the attribute is not a delimiter, so counting
/// it runs the attribute past its real end and the `use` is never found -- the
/// import is lost. The same scanner [`read_attr_run`] uses is applied here.
#[test]
fn a_quoted_attribute_on_the_use_line_does_not_hide_it() {
    // A same-line doc attribute with an unmatched `(` in a string.
    assert_eq!(split_leading_attrs("#[doc = \"(\"] use a::B;"), ("use a::B;", false));
    assert!(is_use_start("#[doc = \"(\"] use a::B;"));

    // The same with a raw string and a trailing backslash.
    assert_eq!(split_leading_attrs("#[doc = r\"\\\"] use a::B;"), ("use a::B;", false));

    // A `cfg` attribute before a quoted one is still seen, and the `use` found.
    assert_eq!(split_leading_attrs("#[cfg(any())] #[doc = \")\"] use a::B;"), ("use a::B;", true));
}

/// A comment between two tokens separates them; deleting it joins them.
///
/// `ret == n/**/as/**/u8` is the cast `n as u8` in Rust, because a comment is a
/// token separator. The block reader skipped comments whole, so the clause came
/// out as `ret == nasu8` -- an identifier nobody wrote. A function that also
/// takes an argument named `nasu8` then *verified* that postcondition, which is
/// the false-proof direction: the source says the result is `n as u8`, and the
/// tool checked it against a different variable.
///
/// The line-comment case is pinned too, since it shares the fix, and a comment
/// at the *start* of a clause must not make the clause look non-empty.
#[test]
fn a_comment_separates_tokens_rather_than_joining_them() {
    let cases = [
        ("ensures: ret == n/**/as/**/u8", vec!["ensures: ret == n as u8"]),
        ("ensures: ret == n/*c*/+/*c*/1", vec!["ensures: ret == n + 1"]),
        // A line comment ends at the newline, which stays as the separator, so
        // the clause continues on the next line instead of joining `n` to `+`.
        ("ensures: ret == n // trailing\n  + 1", vec!["ensures: ret == n \n  + 1"]),
        // Two clauses split on the comma even when a comment sits on it.
        ("requires: n/*c*/> 0, ensures: ret == n", vec!["requires: n > 0", "ensures: ret == n"]),
        // A leading comment must not make an otherwise empty clause non-empty.
        ("/*c*/", Vec::new()),
    ];
    for (text, want) in cases {
        let (got, _) = split_clauses(text, &vec![0usize; text.len()]);
        let got: Vec<&str> = got.iter().map(|(_, t)| t.as_str()).collect();
        assert_eq!(got, want, "clause split of {text:?}");
    }
}

/// A comment *before* the colon is whitespace, and Rust's matcher allows it.
///
/// The matcher is `$($clause:ident : $body:expr,)*`, so `requires/**/: true` is a
/// precondition. The separator fix turns the comment into a space, giving
/// `requires : true`, and `take_clause` matched the literal `requires:` -- so the
/// clause was refused as unknown and the function was *skipped*, a lost proof on
/// valid syntax. Every supported keyword is checked, because the split is shared
/// and a fix for one is a fix for all.
#[test]
fn a_comment_before_the_colon_does_not_drop_the_clause() {
    for (text, want) in [
        ("requires/**/: true", "requires : true"),
        ("ensures/**/: ret == n", "ensures : ret == n"),
        ("invariant/**/: i <= n", "invariant : i <= n"),
        ("decreases/**/: n", "decreases : n"),
        ("variant/**/: n - i", "variant : n - i"),
        ("unwind/**/: 4", "unwind : 4"),
    ] {
        let (got, _) = split_clauses(text, &vec![0usize; text.len()]);
        assert_eq!(got.first().map(|(_, t)| t.as_str()), Some(want), "split of {text:?}");
    }
    // End to end: a block whose clauses carry a comment before the colon is read,
    // not refused. A `spec!` block with an unknown clause would be reported, so
    // the absence of `unknown` is the evidence the keywords were recognised.
    let src = "spec! {\n    requires/**/: n > 0,\n    ensures/**/: ret == n,\n}\npub fn f(n: u8) -> u8 { n }\n";
    let specs = extract(src);
    let c = specs.by_fn.get("f").expect("f must carry a contract");
    assert!(c.unknown.is_empty(), "no clause should be unknown: {:?}", c.unknown);
    assert_eq!(c.requires, vec!["n > 0".to_string()]);
    assert_eq!(c.ensures, vec!["ret == n".to_string()]);
    // The loop clauses take the same path, and each has its own arm in
    // `take_clause`; a fix that split only the first four would leave a loop
    // contract dropped. `unwind` parses its body as an integer, so a comment
    // before its colon also exercises the split-then-parse order.
    let loop_src = "spec! {\n    invariant/**/: i <= n,\n    variant/**/: n - i,\n    unwind/**/: 4,\n}\npub fn g(n: u8) -> u8 { let mut i = 0u8; while i < n { i += 1; } i }\n";
    let lspecs = extract(loop_src);
    let lc = lspecs.by_fn.get("g").expect("g must carry a contract");
    assert!(lc.unknown.is_empty(), "no loop clause should be unknown: {:?}", lc.unknown);
    assert_eq!(lc.invariants, vec!["i <= n".to_string()]);
    assert_eq!(lc.variant, Some("n - i".to_string()));
    assert_eq!(lc.unwind, Some(4));
}

/// A non-ASCII identifier is read as the character that was written.
///
/// `split_clauses` walks bytes, and `byte as char` reads one byte as Latin-1, so
/// `µ` (0xC2 0xB5) became `Âµ` -- a *different* identifier. A contract naming `µ`
/// was therefore checked against a variable nobody declared, and a function with
/// an argument of the mangled spelling verified it. Rust accepts non-ASCII
/// identifiers, so this is a shape a real crate can write.
#[test]
fn a_non_ascii_identifier_is_not_mangled() {
    for (text, want) in [
        ("ensures: ret == µ", "ensures: ret == µ"),
        ("requires: 日本 > 0", "requires: 日本 > 0"),
        // A multi-byte character next to a comment and a comma: the separator
        // fix and the decode must not interfere.
        ("requires: µ/*c*/> 0, ensures: ret == µ", "requires: µ > 0"),
    ] {
        let (got, _) = split_clauses(text, &vec![0usize; text.len()]);
        assert_eq!(got.first().map(|(_, t)| t.as_str()), Some(want), "clause of {text:?}");
    }
}
