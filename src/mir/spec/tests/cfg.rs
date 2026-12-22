//! `#[cfg]` on variants, and comments and strings that must not hide code.

use crate::mir::spec::attrs::CfgSet;
use crate::mir::spec::const_scope::crate_level_consts;
use crate::mir::spec::extract::extract_with_cfgs;
use crate::mir::spec::scopes::line_scopes;

/// A `#[cfg]`-gated variant is present only when its predicate holds, so a
/// `match` over the remaining variants is exhaustive and the tag domain is the
/// one rustc compiled. Both directions matter: keeping a disabled variant makes
/// an exhaustive `match` look able to fall through to `unreachable`, and dropping
/// an enabled one shifts every later implicit discriminant.
#[test]
fn a_cfg_gated_variant_is_present_only_when_its_feature_is_on() {
    let src = "pub enum P { A(u8), B, #[cfg(feature = \"extra\")] C(String) }\n";
    let on = ["--cfg".to_string(), "feature=\"extra\"".to_string()];
    let off = ["--cfg".to_string(), "feature=\"std\"".to_string()];
    let names = |cfgs: &[String]| -> Vec<String> {
        let specs = extract_with_cfgs(src, cfgs);
        specs
            .enums
            .get("P")
            .expect("P is a declared enum")
            .variants
            .iter()
            .map(|(n, _, _)| n.clone())
            .collect()
    };
    assert_eq!(names(&off), ["A", "B"], "a disabled variant is not part of the type");
    assert_eq!(names(&on), ["A", "B", "C"], "an enabled variant is");
    // Nothing known about the crate's cfgs: `extra` cannot be decided, so these
    // tags may not be rustc's and the layout is *refused* rather than guessed --
    // the rule the multi-line reader applies. A contract naming a variant is then
    // a refusal, never a check against another variant's arm.
    let specs = extract_with_cfgs(src, &[]);
    assert!(
        !specs.enums.contains_key("P"),
        "an undecidable predicate on a kept inline variant must refuse the layout"
    );
}

/// A disabled variant in the *middle* of an enum must not shift the ones after
/// it: rustc numbers only the variants that exist, so `C` is discriminant 1 when
/// `B` is cfg'd out.
#[test]
fn a_cfg_gated_variant_does_not_shift_the_discriminants_after_it() {
    let src = "pub enum P {\n    A,\n    #[cfg(feature = \"extra\")]\n    B,\n    C,\n}\n";
    let off = ["--cfg".to_string(), "feature=\"std\"".to_string()];
    let specs = extract_with_cfgs(src, &off);
    let def = specs.enums.get("P").expect("P is a declared enum");
    assert_eq!(def.variants, vec![("A".to_string(), vec![], 0), ("C".to_string(), vec![], 1)]);
}

/// An attribute that shares a line with its variant decorates **that** variant.
///
/// The reader kept a `#[cfg]` verdict pending for the *next* line, so a
/// same-line attribute decorated the variant *after* it instead: with `A`,
/// `#[cfg(feature = "extra")] B`, `C`, `D` and `extra` off, `C` was dropped as
/// well and `D` took discriminant 1 -- so a precondition selecting `D` sent
/// execution down `C`'s arm, a false proof. rustc numbers `A`, `C`, `D` as
/// 0, 1, 2.
#[test]
fn a_same_line_cfg_applies_to_its_own_variant() {
    let src = "pub enum P {\n    A,\n    #[cfg(feature = \"extra\")] B,\n    C,\n    D,\n}\n";
    let off = ["--cfg".to_string(), "feature=\"std\"".to_string()];
    let def = |cfgs: &[String]| {
        let specs = extract_with_cfgs(src, cfgs);
        specs.enums.get("P").expect("P is a declared enum").variants.clone()
    };
    assert_eq!(
        def(&off),
        vec![
            ("A".to_string(), vec![], 0),
            ("C".to_string(), vec![], 1),
            ("D".to_string(), vec![], 2),
        ],
        "the attribute decorates `B`, not the variant after it"
    );
    // With the feature on, the gated variant is present and nothing shifts.
    let on = ["--cfg".to_string(), "feature=\"extra\"".to_string()];
    assert_eq!(def(&on).len(), 4, "`extra` keeps `B`");
}

/// Two attributes, one per line, both decorate the variant below them.
///
/// The verdict is *conjunctive*: `#[cfg(feature = "a")]` then
/// `#[cfg(feature = "b")]` then `B` drops `B` when either is off. Overwriting
/// the pending verdict with the second attribute's would keep a variant rustc
/// excluded, which widens the tag domain (a lost proof) -- and dropping the
/// wrong one shifts the tags (a false one).
#[test]
fn two_cfg_attributes_on_separate_lines_are_conjunctive() {
    let src = "pub enum P {\n    A,\n    #[cfg(feature = \"a\")]\n    #[cfg(feature = \"b\")]\n    B,\n    C,\n}\n";
    let a_on_b_off = ["--cfg".to_string(), "feature=\"a\"".to_string()];
    let specs = extract_with_cfgs(src, &a_on_b_off);
    let def = specs.enums.get("P").expect("P is a declared enum");
    assert_eq!(
        def.variants,
        vec![("A".to_string(), vec![], 0), ("C".to_string(), vec![], 1)],
        "`b` is off, so `B` is absent and `C` takes discriminant 1"
    );
    // The other direction: the *first* attribute is false and the second is
    // true. A reader that let the last attribute overwrite the pending verdict
    // would keep `B` here and shift `C` to 2.
    let a_off_b_on = ["--cfg".to_string(), "feature=\"b\"".to_string()];
    let specs = extract_with_cfgs(src, &a_off_b_on);
    let def = specs.enums.get("P").expect("P is a declared enum");
    assert_eq!(
        def.variants,
        vec![("A".to_string(), vec![], 0), ("C".to_string(), vec![], 1)],
        "`a` is off, so `B` is absent -- a true second attribute must not revive it"
    );
}

/// A variant gated on a `cfg` this reader cannot evaluate (`target_os`) may or
/// may not be in the compiled enum, and the tags it would assign are then a
/// guess. The layout is dropped instead: a contract naming a variant becomes a
/// refusal, never a check against another variant's arm.
#[test]
fn an_undecidable_variant_cfg_refuses_the_layout() {
    let src = "pub enum P {\n    A,\n    #[cfg(target_os = \"windows\")]\n    B,\n    C,\n}\n";
    let specs = extract_with_cfgs(src, &[]);
    assert!(
        !specs.enums.contains_key("P"),
        "a variant whose cfg cannot be decided must not produce a layout"
    );
}

/// A quoted value's own text survives comment stripping: `feature = "a//b"` is
/// one value, not `a`. Collapsing it to `a` would keep a variant rustc excluded.
#[test]
fn a_quoted_cfg_value_is_not_cut_at_a_comment_marker() {
    let src = "pub enum V {\n    A,\n    #[cfg(feature = \"a//b\")]\n    B,\n    C,\n}\n";
    let off = extract_with_cfgs(src, &["--cfg".to_string(), "feature=\"a\"".to_string()]);
    let def = off.enums.get("V").expect("the predicate is decidable");
    assert_eq!(
        def.variants,
        vec![("A".to_string(), vec![], 0), ("C".to_string(), vec![], 1)],
        "`a` is not `a//b`, so `B` is absent"
    );
    let on = extract_with_cfgs(src, &["--cfg".to_string(), "feature=\"a//b\"".to_string()]);
    let def = on.enums.get("V").expect("the predicate is decidable");
    assert_eq!(
        def.variants,
        vec![
            ("A".to_string(), vec![], 0),
            ("B".to_string(), vec![], 1),
            ("C".to_string(), vec![], 2),
        ],
        "the quoted value keeps its markers, so `B` is present"
    );
}

/// A `char` literal spelled `'"'` is not a string opener: the comment after it
/// must still be masked, or its braces count and a contract-only `const` below
/// drops out of the table.
#[test]
fn a_quote_char_literal_does_not_expose_a_comment() {
    let src = "const QUOTE: char = '\"'; /* closing delimiter: } */\nconst LIMIT: u8 = 3;\n";
    let consts = crate_level_consts(src);
    assert!(consts.contains("LIMIT"), "the comment's brace is not depth: {consts:?}");
    assert!(consts.contains("QUOTE"));
}

/// The raw-string helpers index bytes and the stripper indexes chars, so a
/// non-ASCII raw doc string used to copy extra source -- leaving the comment
/// after it unmasked, which dropped the variant behind it and shifted the tags.
#[test]
fn a_unicode_raw_doc_string_does_not_shift_the_tags() {
    let src = "pub enum E { #[doc = r\"日本語\"] /* note */ A, B, C }\n";
    let specs = extract_with_cfgs(src, &[]);
    let got: Vec<(String, u64)> = specs
        .enums
        .get("E")
        .expect("three declarations")
        .variants
        .iter()
        .map(|(n, _, d)| (n.clone(), *d))
        .collect();
    assert_eq!(got, vec![("A".to_string(), 0), ("B".to_string(), 1), ("C".to_string(), 2),]);
}

/// A `fn` header inside a comment is not an item, so it must not become the
/// enclosing scope of the functions after it (a contract would be keyed to a
/// module that does not exist).
#[test]
fn a_commented_fn_header_does_not_open_a_scope() {
    let src = "/*\nfn nope() {\n*/\npub fn real() {}\n";
    let scopes = line_scopes(src);
    let at = src.lines().position(|l| l.contains("real")).expect("line");
    assert!(
        scopes[at].path.is_empty(),
        "the commented `fn nope` is not a scope: {:?}",
        scopes[at].path
    );
}

/// A `{` inside a block comment must not count toward the brace depth: a
/// declaration below it would otherwise be read as nested, and a `const` named
/// only by a contract would drop out of the table (a lost proof).
#[test]
fn a_comment_brace_does_not_hide_a_crate_const() {
    let src = "/*\n{\n*/\nconst LIMIT: u8 = 3;\n";
    let consts = crate_level_consts(src);
    assert!(consts.contains("LIMIT"), "the comment's brace is not depth: {consts:?}");
}

/// A raw doc string is not a string with a quote in it: `r#"… "//" …"#` keeps
/// its markers, so the variants behind it are still read.
#[test]
fn a_raw_doc_string_does_not_hide_the_variants_behind_it() {
    let src = "pub enum Z { A, #[doc = r#\"Use \"//\" for comments\"#] B, C }\n";
    let specs = extract_with_cfgs(src, &[]);
    let got: Vec<(String, u64)> = specs
        .enums
        .get("Z")
        .expect("three declarations")
        .variants
        .iter()
        .map(|(n, _, d)| (n.clone(), *d))
        .collect();
    assert_eq!(got, vec![("A".to_string(), 0), ("B".to_string(), 1), ("C".to_string(), 2),]);
}

/// A comment before a *compiler-controlled* `cfg` must refuse the inline layout:
/// `windows` cannot be decided from a `--cfg` list, so keeping `Win` would number
/// `B` as 2 where rustc numbers it 1.
#[test]
fn a_comment_before_a_compiler_controlled_cfg_refuses_the_inline_layout() {
    let src = "pub enum E { A, /* Windows-only */ #[cfg(windows)] Win, B, C }\n";
    let std_only = ["--cfg".to_string(), "feature=\"std\"".to_string()];
    let specs = extract_with_cfgs(src, &std_only);
    assert!(!specs.enums.contains_key("E"), "an undecidable tag must refuse the layout");
}

/// A line that starts inside a comment and closes it is not a skipped line: the
/// enum cursor must see it, or it stays in comment mode and swallows the enum's
/// `}` and every function after it (whose contracts then go unchecked).
#[test]
fn a_nested_comment_closer_inside_an_enum_keeps_the_layout() {
    let src = "pub enum E {\n    #[doc = \"First\"] /* outer\n    /* inner */ */ A,\n    B,\n}\n";
    let specs = extract_with_cfgs(src, &[]);
    let got: Vec<(String, u64)> = specs
        .enums
        .get("E")
        .expect("E is a declared enum")
        .variants
        .iter()
        .map(|(n, _, d)| (n.clone(), *d))
        .collect();
    assert_eq!(got, vec![("A".to_string(), 0), ("B".to_string(), 1)]);
}

/// A block comment that spans lines used to *hang* the frontend: the pre-pass
/// that maps each line to its scope set the line to `""` and looped when the
/// comment had no closer on it. A hang reports no verdict at all, which this
/// crate treats as worse than a refusal, so the test asserts the layout.
#[test]
fn a_block_comment_spanning_lines_terminates() {
    let src = "pub enum Y {\n    /* note\n    cont */\n    A,\n    B,\n}\n";
    let specs = extract_with_cfgs(src, &[]);
    let def = specs.enums.get("Y").expect("Y is a declared enum");
    assert_eq!(
        def.variants,
        vec![("A".to_string(), vec![], 0), ("B".to_string(), vec![], 1)],
        "the comment contributes no variant"
    );
}

/// A trailing block comment is not part of the declaration: `A, /* note */` is
/// variant `A`. The checks strip comments but the parser used to see the raw
/// line and drop the variant, numbering the rest consecutively.
#[test]
fn a_trailing_block_comment_keeps_its_variant() {
    let src = "pub enum E {\n    A, /* first option */\n    B,\n    C,\n}\n";
    let specs = extract_with_cfgs(src, &[]);
    let def = specs.enums.get("E").expect("three declarations");
    assert_eq!(
        def.variants,
        vec![
            ("A".to_string(), vec![], 0),
            ("B".to_string(), vec![], 1),
            ("C".to_string(), vec![], 2),
        ],
        "`A` keeps tag 0 and `B` tag 1"
    );
}

/// Rust nests block comments, so only the outermost closer ends one. Ending at
/// the inner closer read `) */` as code, which closed a disabled declaration
/// early and left its payload as a phantom variant.
/// The line that closes a block comment can carry code, and that code can open
/// a multi-line string. Discarding the whole line lost the opener, so the string's
/// *closing* quote read as an opener and every later contract vanished -- the
/// function was dropped from the check set rather than refuted.
#[test]
fn a_multiline_string_after_a_comment_closer_does_not_hide_a_later_contract() {
    let src = "/* Template description\n*/ const TEMPLATE: &str = \"\nhello\n\";\n/// ensures: ret == 1\npub fn check() -> u8 { 0 }\n";
    let specs = extract_with_cfgs(src, &[]);
    assert!(
        specs.by_fn.contains_key("check"),
        "the contract after the literal is read: {:?}",
        specs.by_fn.keys().collect::<Vec<_>>()
    );
}

/// Rust nests block comments, so a leading comment closes at its *matching*
/// `*/`. Closing at the inner one left `option */ A,` for the enum cursor,
/// which read no variant there and shifted every later tag -- so a contract
/// naming `B` was checked against rustc's `A` arm (a false proof).
#[test]
fn a_nested_leading_comment_does_not_shift_enum_tags() {
    let src = "pub enum E {\n    /* Default /* rationale */ option */ A,\n    B,\n    C,\n}\n";
    let specs = extract_with_cfgs(src, &[]);
    let got: Vec<(String, u64)> = specs
        .enums
        .get("E")
        .expect("three variants")
        .variants
        .iter()
        .map(|(n, _, d)| (n.clone(), *d))
        .collect();
    assert_eq!(
        got,
        vec![("A".to_string(), 0), ("B".to_string(), 1), ("C".to_string(), 2)],
        "the nested comment ends at its matching closer"
    );
}

/// A quote inside a block comment is comment text: it must not open a string,
/// because the line that clears the comment is then skipped as "inside a
/// literal" and every contract below is lost -- the function is dropped from
/// the check set rather than refuted.
#[test]
fn a_quote_inside_a_comment_does_not_hide_a_later_contract() {
    let src =
        "/*\nA double quote looks like \"\n*/\n/// ensures: ret == 1\npub fn f() -> u8 { 0 }\n";
    let specs = extract_with_cfgs(src, &[]);
    assert!(
        specs.by_fn.contains_key("f"),
        "the contract after the comment is read: {:?}",
        specs.by_fn.keys().collect::<Vec<_>>()
    );
}

/// A `{` inside a leading comment is not the `spec!` opener. Taking it as one
/// made the macro's own closer return the depth only to one, so the block ran on
/// to the enclosing module's `}` and swallowed every contract inside it.
#[test]
fn a_comment_brace_does_not_swallow_a_spec_block() {
    let src = "mod m {\n\
             \x20   /* opening brace: { */ spec! {\n\
             \x20       ensures: ret == 0,\n\
             \x20   }\n\
             \x20   pub fn first() -> u8 { 0 }\n\
             \n\
             \x20   /// ensures: ret == 1\n\
             \x20   pub fn second() -> u8 { 0 }\n\
             }\n";
    let specs = extract_with_cfgs(src, &[]);
    assert!(
        specs.by_fn.contains_key("m::first"),
        "the comment's brace is not the opener: {:?}",
        specs.by_fn.keys().collect::<Vec<_>>()
    );
    assert!(
        specs.by_fn.get("m::second").is_some_and(|c| c.ensures == vec!["ret == 1".to_string()]),
        "the contract after the block is its own: {:?}",
        specs.by_fn.keys().collect::<Vec<_>>()
    );
}

#[test]
fn a_nested_block_comment_does_not_end_early() {
    let src = "pub enum X {\n    A,\n    #[cfg(feature = \"extra\")]\n    Extra(/* ( /* nested */ ) */\n        u8,\n    ),\n    C,\n}\n";
    let std_only = ["--cfg".to_string(), "feature=\"std\"".to_string()];
    let specs = extract_with_cfgs(src, &std_only);
    let def = specs.enums.get("X").expect("X is a declared enum");
    assert_eq!(
        def.variants,
        vec![("A".to_string(), vec![], 0), ("C".to_string(), vec![], 1)],
        "`Extra` and its payload contribute no tag"
    );
}

/// A `}` inside a block comment must not close a struct variant's brace, or the
/// field separator below it counts as a variant separator and the layout is
/// dropped although every declaration is on its own line.
#[test]
fn a_block_comment_in_a_struct_variant_does_not_split_it() {
    let src = "pub enum W {\n    Token { /* closing delimiter is `}` */ pos: u8, len: u8 },\n    End,\n}\n";
    let specs = extract_with_cfgs(src, &[]);
    let def = specs.enums.get("W").expect("one declaration per line");
    let got: Vec<(&str, usize, u64)> =
        def.variants.iter().map(|(n, p, d)| (n.as_str(), p.len(), *d)).collect();
    // The tags are what a `match` compares, so they are the assertion; a struct
    // variant's *named fields* are not collected as payloads at all (a separate,
    // pre-existing completeness gap), which is why the count is 0 for both.
    assert_eq!(
        got,
        vec![("Token", 0, 0), ("End", 0, 1)],
        "the comment's brace is not code: two declarations, tags 0 and 1"
    );
}

/// A comment inside a `#[cfg]` attribute is not part of the predicate: leaving
/// it in made `feature = "extra"` look unknown, so the variant was dropped and
/// every later tag shifted -- a wrong arm, not a weaker proof.
#[test]
fn a_comment_inside_a_cfg_does_not_change_the_predicate() {
    let src =
        "pub enum R {\n    A,\n    #[cfg(feature = \"extra\" /* note */)]\n    B,\n    C,\n}\n";
    let std_only = ["--cfg".to_string(), "feature=\"std\"".to_string()];
    let specs = extract_with_cfgs(src, &std_only);
    let def = specs.enums.get("R").expect("the predicate is decidable");
    assert_eq!(
        def.variants,
        vec![("A".to_string(), vec![], 0), ("C".to_string(), vec![], 1)],
        "the comment is not part of `feature = \"extra\"`"
    );
}

/// Two variants on one line are read as one declaration, so the second would be
/// silently omitted and every later tag would shift. The layout is refused.
#[test]
fn two_variants_on_one_line_refuse_the_layout() {
    let src = "pub enum S {\n    A, B,\n    C,\n}\n";
    let specs = extract_with_cfgs(src, &[]);
    assert!(
        !specs.enums.contains_key("S"),
        "a line holding two declarations must not produce a layout"
    );
}

/// A delimiter inside a trailing comment is not a delimiter: `Open, // '('` is a
/// complete unit variant, and counting that parenthesis dropped the whole layout.
#[test]
fn a_trailing_comment_does_not_hide_a_variant() {
    let src = "pub enum T {\n    Open, // '('\n    Close,\n}\n";
    let specs = extract_with_cfgs(src, &[]);
    let def = specs.enums.get("T").expect("T is a declared enum");
    assert_eq!(
        def.variants,
        vec![("Open".to_string(), vec![], 0), ("Close".to_string(), vec![], 1)],
        "a comment's parenthesis must not make `Open` look wrapped"
    );
}

/// A decided `false` dominates an undecidable predicate on the same variant: rustc
/// drops the variant whatever the other attribute says, so the layout is still
/// usable. Marking it undecidable dropped every enum that mixes the two.
#[test]
fn a_decided_false_attribute_dominates_an_unknown_one() {
    let src = "pub enum Q {\n    A,\n    #[cfg(feature = \"extra\")]\n    #[cfg(target_os = \"windows\")]\n    B,\n    C,\n}\n";
    let std_only = ["--cfg".to_string(), "feature=\"std\"".to_string()];
    let specs = extract_with_cfgs(src, &std_only);
    let def = specs.enums.get("Q").expect("`extra` is off, so `B` is gone");
    assert_eq!(
        def.variants,
        vec![("A".to_string(), vec![], 0), ("C".to_string(), vec![], 1)],
        "a decided-false attribute wins over an unknown one"
    );
}

/// A disabled tuple variant's *payload* is printed on the following lines, and
/// `u8,` reads exactly like a unit variant. Consuming only the header made it a
/// phantom tag, which shifted every later discriminant.
#[test]
fn a_wrapped_disabled_variant_does_not_shift_later_tags() {
    let src = "pub enum P {\n    A,\n    #[cfg(feature = \"extra\")]\n    B(\n        u8,\n    ),\n    C,\n    D,\n}\n";
    let std_only = ["--cfg".to_string(), "feature=\"std\"".to_string()];
    let specs = extract_with_cfgs(src, &std_only);
    let def = specs.enums.get("P").expect("P is a declared enum");
    assert_eq!(
        def.variants,
        vec![
            ("A".to_string(), vec![], 0),
            ("C".to_string(), vec![], 1),
            ("D".to_string(), vec![], 2),
        ],
        "`B`'s wrapped payload must not become a variant"
    );
}

/// `not`/`any`/`all` compose three-valued: a decided `any`/`all` wins even when
/// another disjunct names a `cfg` this reader cannot evaluate (`unix`, a build
/// script's own flag), and only `feature` is decided from the flag set.
#[test]
fn cfg_predicates_are_three_valued() {
    let set = CfgSet::from_rustc_args(&["--cfg".to_string(), "feature=\"std\"".to_string()]);
    assert_eq!(set.eval("feature = \"std\""), Some(true));
    assert_eq!(set.eval("feature = \"extra\""), Some(false));
    assert_eq!(set.eval("not(feature = \"extra\")"), Some(true));
    assert_eq!(set.eval("any(feature = \"extra\", unix)"), None);
    assert_eq!(set.eval("any(feature = \"std\", unix)"), Some(true));
    assert_eq!(set.eval("all(feature = \"extra\", unix)"), Some(false));
    assert_eq!(set.eval("unix"), None, "a compiler-supplied cfg is not in the set");
    assert_eq!(set.eval("target_os = \"linux\""), None);
}
