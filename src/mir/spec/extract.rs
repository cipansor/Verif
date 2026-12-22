//! The scanner: contracts, layouts and impl tables out of one source text.

use crate::mir::parse::{Ty, split_top_level};
use crate::mir::spec::attrs::{CfgSet, bracket_depth, leading_cfg_preds, split_leading_attrs};
use crate::mir::spec::clause::take_clause;
use crate::mir::spec::const_scope::{const_generic_params, crate_level_consts};
use crate::mir::spec::contract::FnContract;
use crate::mir::spec::imports::module_imports;
use crate::mir::spec::layout::{
    EnumDef, EnumHead, StructDef, StructHead, VariantLine, body_extent, enum_head, enum_key_of,
    enum_variant, push_variant, struct_field, struct_head, struct_type_params,
};
use crate::mir::spec::lexer::{
    StrOpen, is_char_literal_start_bytes, mask_leading_comments, mask_open_comment,
    raw_string_start, skip_char, skip_raw_string, skip_string, str_state, strip_comments,
    strip_comments_with, top_level_commas,
};
use crate::mir::spec::scopes::{
    declared_traits, impl_header, impl_keyword_col, impl_owner, impl_parts, impl_trait,
    impl_trait_args, line_scopes, qualify_trait,
};
use crate::mir::spec::signature::{fn_has_body, fn_name, fn_signature_full};
use crate::mir::spec::specs::{ImplBlock, Specs};
use std::collections::{BTreeMap, BTreeSet};

/// Read every contract from a single source string, keyed by the `mod`-qualified
/// path rustc prints for each function. For a multi-file crate use [`extract_crate`](crate::mir::spec::extract_crate),
/// which inlines external `mod` declarations first.
pub fn extract(source: &str) -> Specs {
    extract_with_cfgs(source, &[])
}

/// [`extract`], told which `cfg`s the crate is compiled with.
///
/// The set decides `#[cfg]`-gated enum variants (see [`extract_crate_with_cfgs`](crate::mir::spec::extract_crate_with_cfgs) for
/// why both directions of getting that wrong are wrong verdicts). An empty set means
/// nothing is known, and every item is kept exactly as written.
pub fn extract_with_cfgs(source: &str, cfgs: &[String]) -> Specs {
    let cfgs = CfgSet::from_rustc_args(cfgs);
    let mut specs = Specs::default();
    let mut seen_contract_keys: BTreeSet<String> = BTreeSet::new();
    let mut pending = FnContract::default();
    let mut in_block_comment = false;
    // The string state carried across lines: a `/*` inside a multi-line literal is
    // not a comment, and a line that begins inside one is not code.
    let mut str_open = StrOpen::Code;
    // Which `const` items are declared at the crate root, before any brace opens.
    // The dump cannot tell a crate-level `const` from a function-local one, so a
    // contract that names a crate-level constant the body never uses would
    // otherwise lose its definition and go unreadable. See
    // [`Specs::crate_consts`].
    specs.crate_consts = crate_level_consts(source);
    // Which names are `const` generic parameters, so the parser can ignore their
    // bare uses when telling a crate-level `const` from a function-local one. See
    // [`const_generic_params`].
    specs.const_generics = const_generic_params(source);

    // Which `impl` block each line is inside, and the owner type of each. rustc
    // names a method's definition by the location of the `impl` keyword, so the
    // owner type -- the only thing that distinguishes `A::value` from `B::value`
    // -- has to be read here, from the same source the contract text comes from.
    // See [`Specs::impl_owners`].
    let scopes = line_scopes(source);
    let enclosing: Vec<Option<(usize, usize)>> = scopes.iter().map(|s| s.impl_loc).collect();
    let scope_path: Vec<Vec<String>> = scopes.iter().map(|s| s.path.clone()).collect();
    let lines: Vec<&str> = source.lines().collect();
    let imports = module_imports(&scopes, &lines);
    for (idx, raw) in lines.iter().enumerate() {
        if let Some(col) = impl_keyword_col(raw) {
            // The header can wrap over several lines, so the whole header through
            // its body-opening `{` is what names the owner and the trait. Reading
            // only the `impl` keyword's own line loses a trait declared as
            // `impl Trait\n    for Foo {` -- a refused projected call, a lost
            // proof. See [`impl_header`].
            let header = impl_header(&lines, idx);
            if let Some(owner) = impl_owner(&header) {
                specs.impl_owners.insert((idx + 1, col), owner);
            }
            if let Some((params, ty)) = impl_parts(&header) {
                let module = scope_path[idx].join("::");
                specs.impls.insert((idx + 1, col), ImplBlock { params, ty, module });
            }
            if let Some(tr) = impl_trait(&header) {
                // Qualify the trait the way a call prints it: resolve a module
                // import first (`use std::convert::From;` makes the bare `From`
                // the library trait), then prefix the enclosing module for a
                // module-local trait. A path that already names a crate
                // (`std::convert::From`, `core::…`, `crate::…`) is kept as
                // written. See [`qualify_trait`].
                let qualified = qualify_trait(&tr, &scope_path[idx], &imports[idx]);
                specs.impl_traits.insert((idx + 1, col), qualified);
            }
            if let Some(args) = impl_trait_args(&header) {
                specs.impl_trait_args.insert((idx + 1, col), args);
            }
        }
    }
    // The traits the crate declares, so the executor can tell a *bare* call name
    // (`<u16 as Trait>::m`) that names this crate's crate-root trait from the
    // collision where the same bare name could be an unrelated module trait that
    // rustc shortened. See [`Specs::declared_traits`].
    specs.declared_traits = declared_traits(&scopes, &lines);

    // Struct layouts, read in the same pass. The MIR dump names a struct
    // (`_1: &Config`) but never prints its fields, so a contract like
    // `c.lo <= c.hi` has no way to learn that `lo` is field 0 of width 8 unless
    // the layout is read here.
    let mut cur_struct: Option<(String, StructDef)> = None;
    // Enum layouts, read in the same pass. An enum body is a list of variants
    // rather than a list of fields, so it needs its own cursor; a struct and an
    // enum cannot be open at once, so the two cursors never interleave.
    let mut cur_enum: Option<(String, EnumDef)> = None;
    // Set when a variant's `#[cfg]` predicate cannot be decided from the flags this
    // reader was given (`target_os`, a build script's own cfg). rustc decided it by
    // its own configuration, so the tags this reader would assign can differ from
    // the ones the compiled `match` compares against -- a wrong arm, not a weaker
    // proof. The layout is dropped rather than guessed.
    let mut enum_undecidable = false;
    // Bracket depth of a variant declaration that wraps across lines. A disabled
    // variant's payload is still *printed*, so consuming only its header leaves
    // `u8,` and `),` to be read as variants -- and `u8,` looks exactly like a unit
    // variant, so it became a phantom tag and shifted every later discriminant.
    let mut variant_depth: i32 = 0;
    // An open block comment inside an enum body, carried across lines: a comment can
    // open after a variant's attribute and close on a later line, and reading the
    // continuation as code made its first word a phantom variant.
    let mut enum_comment_depth: u32 = 0;
    // An undecidable `#[cfg]` seen on an attribute-only line, carried to the variant
    // below it. `cfg_pending` cannot hold it: `None` there means "no constraint".
    let mut cfg_pending_unknown = false;
    // A `#[cfg]`-gated variant whose predicate is false: the next variant line is
    // dropped. `None` means "no constraint" (no attribute, or an undecidable one).
    let mut cfg_pending: Option<bool> = None;
    // Struct names whose qualified key was recorded, so the bare-name
    // back-insertion can be deferred to the end and skipped when two structs
    // share a bare name. See `Specs::structs` and `Specs::struct_of`.
    let mut struct_paths: BTreeMap<String, String> = BTreeMap::new();
    let mut struct_name_counts: BTreeMap<String, u32> = BTreeMap::new();
    // The same keying for enums, and for the same reason: two modules that each
    // declare `Op` must not share one layout, or a field's tag domain can be the
    // *other* module's variants and exclude real arms -- a wrong arm, hence a
    // false proof. `Specs::enums` was keyed by the bare name alone, so the later
    // declaration silently overwrote the earlier one.
    let mut enum_paths: BTreeMap<String, String> = BTreeMap::new();
    let mut enum_name_counts: BTreeMap<String, u32> = BTreeMap::new();
    // A struct whose body carries a field-level attribute (`#[cfg(...)] spare: T`).
    // The layout reader cannot evaluate an arbitrary `cfg`, and MIR field indices
    // describe the *compiled* struct, in which a disabled field does not exist. A
    // layout that kept it would seed each later field's tag from the wrong index,
    // so such a struct's layout is dropped: a contract naming its fields is then
    // refused rather than checked against another field.
    let mut struct_attr_field = false;
    // Last line index consumed by a multi-line `spec! { … }` block, so the loop
    // below does not re-read its contents as ordinary lines.
    let mut skip_through: Option<usize> = None;

    for (lineno, raw_line) in source.lines().enumerate() {
        // A multi-line `spec! { … }` block is read whole by one iteration, so the
        // lines it spans are skipped here rather than re-examined -- otherwise a
        // clause inside it would also be seen as an ordinary line and the block's
        // own closing brace as an item boundary.
        if skip_through.is_some_and(|end| lineno <= end) {
            continue;
        }
        // A line inside a block comment is *comment text*: its quotes and braces
        // mean nothing, and it must not open an item or be read as a clause. The
        // comment is masked rather than dropped, because the line that *closes* it
        // can carry code -- and that code can open a multi-line string, whose opener
        // would otherwise be lost and whose closing quote would read as an opener.
        let mut view = std::borrow::Cow::Borrowed(raw_line);
        if in_block_comment {
            match mask_open_comment(raw_line) {
                Some(masked) => {
                    in_block_comment = false;
                    view = std::borrow::Cow::Owned(masked);
                }
                None => continue,
            }
        }
        if str_open != StrOpen::Code {
            // A line inside a multi-line literal is not code.
            str_open = str_state(&view, str_open);
            continue;
        }
        // A comment that closes on this line hides nothing: `/* note */ pub fn f()`
        // is one declaration, and `f` keeps the contract written above it.
        let masked_leading = mask_leading_comments(&view);
        if masked_leading.trim_start().starts_with("/*") {
            // An opener that does not close on this line: the state above owns the
            // rest of it, and the rest of *this* line is comment text.
            in_block_comment = true;
            continue;
        }
        // The literal state is read from the *masked* text, so a quote inside a
        // comment cannot open a string.
        str_open = str_state(&masked_leading, str_open);
        let line = masked_leading.trim();
        // Inside an enum body: read variants until the closing brace.
        //
        // The cursor owns comment state for its own lines: a line that starts with
        // `/*` can *close* the comment opened on an earlier line, so a filter above it
        // skipped that line, left the cursor in comment mode, and every later line --
        // the enum's own `}` and the functions after it -- was discarded as comment
        // text. The file-level filter therefore sits *after* this branch.
        if cur_enum.is_some() {
            let masked;
            let line: &str = if enum_comment_depth > 0 || line.contains("/*") {
                masked = strip_comments_with(line, &mut enum_comment_depth);
                masked.trim()
            } else {
                line
            };
            if line.is_empty() {
                continue;
            }
            if line.starts_with('}') {
                let (key, def) = cur_enum.take().unwrap();
                // A variant whose cfg could not be decided means the tags this
                // reader would assign may not be the ones rustc compiled, so the
                // layout is dropped: a contract naming a variant is then refused
                // instead of being checked against another variant's arm.
                if !enum_undecidable {
                    specs.enums.insert(key, def);
                }
                enum_undecidable = false;
                enum_comment_depth = 0;
                in_block_comment = false;
                continue;
            }
            // A variant declaration that wrapped across lines is still open: the
            // rest of it is a payload, never a variant of its own.
            if variant_depth > 0 {
                variant_depth += bracket_depth(line);
                continue;
            }
            // A `#[cfg]`-gated variant is present only when its predicate holds, and
            // an attribute may share a line with the variant it decorates
            // (`#[cfg(feature = "x")] B,`). The verdict therefore belongs to the
            // variant *below the attributes* -- the one on this line when there is
            // one -- and a verdict left pending by an attribute-only line above is
            // *conjunctive* with this line's.
            //
            // Letting a same-line attribute set a pending verdict leaked it onto the
            // next variant: with `A`, `#[cfg(feature = "extra")] B`, `C`, `D` and
            // `extra` off, rustc numbers `A`, `C`, `D` as 0, 1, 2, while this reader
            // dropped `C` as well and bound `D` to 1 -- so a precondition selecting
            // `D` sent execution down `C`'s arm, a false proof.
            let mut dead = cfg_pending == Some(false);
            // An undecidable predicate only makes the layout untrustworthy when the
            // variant is *kept*: `#[cfg(feature = "extra")] #[cfg(target_os = "x")]`
            // is absent on every target when `extra` is off, so a decided `false`
            // dominates an unknown one (the same rule `all(...)` follows).
            let mut unknown_here = false;
            for p in leading_cfg_preds(line) {
                match cfgs.eval(&p) {
                    Some(false) => dead = true,
                    // A predicate this reader cannot decide -- `target_os = "windows"`
                    // is not a `feature`, and rustc excluded or kept the variant by
                    // the *compiler's* configuration, which the reader does not have.
                    // Guessing either way is a wrong tag: keeping a variant rustc
                    // dropped shifts every later discriminant, so a contract naming
                    // `C` would run `D`'s arm. The layout is refused instead.
                    None => unknown_here = true,
                    Some(true) => {}
                }
            }
            let variant_line = split_leading_attrs(line).0;
            // Attributes alone, a blank line or a comment: the verdict carries to the
            // variant below. `line.starts_with('#')` is covered by the empty
            // remainder, so a `#[derive]` line no longer consumes a pending verdict.
            if variant_line.is_empty() || variant_line.starts_with("//") {
                cfg_pending = if dead { Some(false) } else { None };
                // A decided `false` makes the variant absent whatever else it says,
                // so the unknown only carries when nothing has disabled it.
                cfg_pending_unknown =
                    if dead { false } else { cfg_pending_unknown || unknown_here };
                continue;
            }
            // The variant on this line consumes the verdict, whichever way it went.
            cfg_pending = None;
            let unknown = unknown_here || cfg_pending_unknown;
            cfg_pending_unknown = false;
            if dead {
                // The declaration may continue on the following lines; its payload
                // must be consumed with it, or `u8,` is read as a variant.
                variant_depth = bracket_depth(variant_line);
                continue;
            }
            // The variant is kept, so an undecidable predicate on it means this
            // reader's tags may not be the compiled ones.
            if unknown {
                enum_undecidable = true;
            }
            // Two declarations on one line: `enum_variant` reads the first and the
            // second is omitted, which shifts every later tag.
            if top_level_commas(variant_line) > 0 {
                enum_undecidable = true;
                continue;
            }
            // An *enabled* variant whose declaration wraps: this reader would have to
            // join the payload to parse it, and a partial read is a phantom variant.
            // The layout is refused instead -- a contract naming a variant is then a
            // refusal, never a check against the wrong arm.
            if bracket_depth(variant_line) > 0 {
                enum_undecidable = true;
                variant_depth = bracket_depth(variant_line);
                continue;
            }
            // The checks above read a comment-free view of the line, so the parser
            // must too: `A, /* note */` is variant `A`, and handing the raw text to
            // a parser that strips only line comments dropped it, which numbered the
            // remaining variants consecutively and shifted every later tag.
            let decl = strip_comments(variant_line);
            match enum_variant(&decl) {
                VariantLine::Variant { name: vname, payload, explicit } => {
                    if let Some((_, def)) = cur_enum.as_mut() {
                        push_variant(def, vname, payload, explicit);
                    }
                }
                VariantLine::NotAVariant => {}
                // An explicit discriminant this reader cannot evaluate: the whole
                // layout is refused, because dropping the variant would shift
                // every later discriminant and guessing one would put a contract
                // on the wrong tag. Removing the enum makes a contract naming any
                // of its variants a refusal, which is the safe direction.
                VariantLine::UnreadableDiscriminant => {
                    cur_enum = None;
                }
            }
            continue;
        }
        // Outside an enum body, a comment is not code. This must sit *after* the
        // cursor above: the cursor owns its own comment state, and a filter here
        // would skip the very line that closes a comment the cursor is carrying.
        // Inside a struct body: read fields until the closing brace.
        if cur_struct.is_some() {
            if line.starts_with('}') {
                let (name, mut def) = cur_struct.take().unwrap();
                // A body with a field-level attribute is not a layout this reader
                // can trust: see `struct_attr_field`.
                if !struct_attr_field {
                    // The key, not the bare name: `enum_in_scope` resolves a field's
                    // enum through the *declaring* module, and an empty key skipped
                    // that lookup for every multi-line struct.
                    def.key = name.clone();
                    specs.structs.insert(name, def);
                }
                struct_attr_field = false;
                continue;
            }
            // An attribute applies to the field below it, and it may share a line
            // with the *previous* field's trailing comma (`prefix: u8, #[cfg(any())]`
            // then `optional: u8,`). So the test is "does this body line carry an
            // attribute", not "does it start with one" -- and it runs on the line
            // with its comment removed, because a comment that merely *mentions*
            // `#[cfg]` is not an attribute and treating it as one discarded the whole
            // layout. A layout with a field attribute is dropped rather than
            // trusted: rustc removes a disabled field *before* numbering the MIR
            // fields, so keeping it binds every later field to the wrong index.
            let code_only = line.split("//").next().unwrap_or("");
            if code_only.contains("#[") {
                struct_attr_field = true;
            }
            if let Some((fname, fty)) = struct_field(line) {
                if let Some((_, def)) = cur_struct.as_mut() {
                    def.fields.push((fname, Ty::parse(&fty)));
                }
            }
            continue;
        }
        if let Some(head) = struct_head(line) {
            // A doc comment above a struct documents the struct, not a function.
            // The pending contract is dropped here for the same reason the
            // catch-all below drops it: a contract must attach to the item it was
            // written above. Carrying it to the next `fn` was a false proof when
            // the leaked `requires` was satisfiable.
            pending = FnContract::default();
            // The layout is keyed by the struct's *module-qualified* source path
            // (`m::Outer`), and the bare name is back-inserted at the end only
            // when it is unique crate-wide. Two modules that each declare `Outer`
            // must not share one layout: the drop-glue check would otherwise read
            // whichever was recorded last, and if that one is glue-free a
            // panicking field destructor vanishes from the proof.
            struct_attr_field = false;
            let scope = scope_path.get(lineno).cloned().unwrap_or_default();
            let key_of = |name: &str| -> String {
                if scope.is_empty() {
                    name.to_string()
                } else {
                    let mut p = scope.clone();
                    p.push(name.to_string());
                    p.join("::")
                }
            };
            let params = struct_type_params(line);
            match head {
                // A tuple struct carries its fields in the head, numbered by
                // position, so there is no body to cursor over.
                StructHead::Tuple { name, fields } => {
                    let mut def = StructDef::default();
                    for (fname, fty) in fields {
                        def.fields.push((fname, Ty::parse(&fty)));
                    }
                    let key = key_of(&name);
                    *struct_name_counts.entry(name.clone()).or_insert(0) += 1;
                    if key != name {
                        struct_paths.insert(name, key.clone());
                    }
                    def.key = key.clone();
                    def.params = params.clone();
                    specs.structs.insert(key, def);
                }
                // A unit struct (`struct Guard;`) is a zero-field layout: the
                // drop-glue check must find no fields rather than refuse the type
                // as an unknown container, and a contract naming `.0` on it is
                // still an "unknown field" refusal because there is no field 0.
                StructHead::Unit { name } => {
                    let key = key_of(&name);
                    *struct_name_counts.entry(name.clone()).or_insert(0) += 1;
                    if key != name {
                        struct_paths.insert(name, key.clone());
                    }
                    specs.structs.insert(
                        key.clone(),
                        StructDef { key, params: params.clone(), ..Default::default() },
                    );
                }
                StructHead::Named { name, closed_inline, open } => {
                    // A one-line body is complete already; opening a cursor would run
                    // past the closing brace and consume every following line -- contracts
                    // and functions included -- as fields, so the functions would silently
                    // disappear from the spec table. Read the fields out of the head line
                    // instead, exactly as the enum path reads an `Inline` body.
                    if closed_inline {
                        let t = line
                            .trim_start_matches("pub(crate) ")
                            .trim_start_matches("pub ")
                            .trim();
                        let tc: Vec<char> = t.chars().collect();
                        let mut def = StructDef::default();
                        // The body's own brace, not the first one on the line: a
                        // comment before the body may contain `{`.
                        if let Some(close) = body_extent(&tc, open) {
                            let inner: String = tc[open + 1..close].iter().collect();
                            for f in split_top_level(&inner, ',') {
                                if let Some((fname, fty)) = struct_field(&f) {
                                    def.fields.push((fname, Ty::parse(&fty)));
                                }
                            }
                        }
                        let key = key_of(&name);
                        *struct_name_counts.entry(name.clone()).or_insert(0) += 1;
                        if key != name {
                            struct_paths.insert(name, key.clone());
                        }
                        def.key = key.clone();
                        def.params = params.clone();
                        specs.structs.insert(key, def);
                    } else {
                        let key = key_of(&name);
                        *struct_name_counts.entry(name.clone()).or_insert(0) += 1;
                        if key != name {
                            struct_paths.insert(name, key.clone());
                        }
                        cur_struct =
                            Some((key, StructDef { params: params.clone(), ..Default::default() }));
                    }
                }
            }
            continue;
        }
        if let Some((name, head)) = enum_head(line, &cfgs) {
            // Same as the struct head: a doc comment above an enum is the enum's,
            // not a function's, so the pending contract is dropped rather than
            // carried to the next `fn`.
            pending = FnContract::default();
            match head {
                // A one-line body is complete already; it needs no cursor.
                EnumHead::Inline(variants) => {
                    let key = enum_key_of(&name, lineno, &scope_path);
                    *enum_name_counts.entry(name.clone()).or_insert(0) += 1;
                    if key != name {
                        enum_paths.insert(name, key.clone());
                    }
                    specs.enums.insert(key, EnumDef { variants });
                }
                EnumHead::MultiLine => {
                    let key = enum_key_of(&name, lineno, &scope_path);
                    *enum_name_counts.entry(name.clone()).or_insert(0) += 1;
                    if key != name {
                        enum_paths.insert(name.clone(), key.clone());
                    }
                    cur_enum = Some((key, EnumDef::default()));
                    enum_undecidable = false;
                    variant_depth = 0;
                    cfg_pending_unknown = false;
                    // A comment still open from before the enum body belongs to the
                    // body's state now, so the cursor masks the rest of it too.
                    enum_comment_depth = u32::from(in_block_comment);
                }
                // The body was refused *and* closed on this line. Opening a
                // cursor here would run past the brace and consume every
                // following line -- contracts included -- as enum contents, so
                // the layout is dropped and the cursor stays shut.
                EnumHead::Refused => {}
            }
            continue;
        }
        // Inner doc comments (`//!`) and ordinary comments are not contracts.
        if line.starts_with("//!") || line.starts_with("//") && !line.starts_with("///") {
            continue;
        }
        // A `spec! { requires: …, ensures: … }` block writes the clauses *inside
        // the code* instead of in a doc comment. It is read here, from the source
        // text, exactly like a `///` line -- the frontend never compiles it, and
        // the macro expands to nothing, so the artifact carries no trace.
        //
        // The block must be *closed* before it is believed. An unterminated one is
        // recorded as an unknown clause and the function is refused: reading a
        // partial block would attach half a contract to the next `fn`, which is the
        // silent-loss shape the clause checks exist to close.
        if in_code_block_start(line) {
            let (clauses, consumed) = in_code_block(&lines, lineno);
            if consumed == 0 {
                pending.unknown.push((
                    lineno + 1,
                    "unterminated `spec! { … }` block; the contract is not read".to_string(),
                ));
            } else {
                for (offset, text) in &clauses {
                    take_clause(&mut pending, text, lineno + 1 + offset, true);
                }
                skip_through = Some(lineno + consumed - 1);
            }
            continue;
        }
        // A `verif! { … }` block is *not* a contract block. It was accepted in an
        // earlier draft, and dropping the acceptance silently would leave the
        // function below with no contract at all -- verified against `true`, which
        // is the silent-loss shape the clause checks exist to close. So it is
        // *refused by name*: the block is consumed (so its tokens are not read as
        // prose) and the function is skipped with a reason that spells the fix.
        if is_legacy_verif_block(line) {
            let (_, consumed) = in_code_block(&lines, lineno);
            pending.unknown.push((
                lineno + 1,
                "`verif! { … }` is not a contract block; write `spec! { … }` (or \
                 `verif::spec! { … }`) so the block is read as clauses"
                    .to_string(),
            ));
            if consumed > 0 {
                skip_through = Some(lineno + consumed - 1);
            }
            continue;
        }
        // A `some_other_crate::spec! { … }` block is *not* this crate's macro, and
        // the reader cannot resolve the path to prove otherwise. Refused by name,
        // for the same reason as `verif!` above: reading an unrelated macro's tokens
        // as clauses would attach a contract the source never stated.
        if is_foreign_spec_block(line) {
            let (_, consumed) = in_code_block(&lines, lineno);
            pending.unknown.push((
                lineno + 1,
                "a `*::spec! { … }` block that is not `verif::spec!` cannot be read as \
                 a contract; write `spec! { … }` or `verif::spec! { … }`"
                    .to_string(),
            ));
            if consumed > 0 {
                skip_through = Some(lineno + consumed - 1);
            }
            continue;
        }
        if let Some(rest) = line.strip_prefix("///") {
            take_clause(&mut pending, rest.trim(), lineno + 1, false);
            continue;
        }
        // A function item: attach whatever is pending and start fresh. A
        // function with no contract is not recorded, so the set of entries is
        // exactly "the functions that carry a claim" rather than "every function
        // in the file".
        if let Some(name) = fn_name(line) {
            if !pending.requires.is_empty()
                || !pending.ensures.is_empty()
                || !pending.invariants.is_empty()
                || !pending.decreases.is_empty()
                || pending.variant.is_some()
                || pending.unwind.is_some()
                // A function carrying *only* a clause the frontend does not take
                // is still recorded, so it can be refused rather than dropped:
                // dropping it would leave the function unverified with no
                // mention, which is the same silent-loss shape `unknown` exists
                // to close.
                || !pending.unknown.is_empty()
            {
                pending.line = lineno + 1;
                let (params, ret, slots) = fn_signature_full(line);
                pending.params = params;
                pending.ret = ret;
                pending.slots = slots;
                // A method's contract is keyed by its `impl`'s location, so two
                // `impl` blocks that each declare `value` keep separate entries
                // instead of one overwriting the other.
                //
                // Anything else is keyed by its *full source path* -- the enclosing
                // `mod`/`trait`/`fn` names and its own. rustc names a definition by
                // the shortest crate-unique path suffix (`T::value` for a trait
                // default, `a::f` for a free function in `a`, `f::g` for a function
                // nested in `f`), and a bare key would (a) collide for two `mod`s
                // that each declare `f`, one silently overwriting the other (a lost
                // proof), and (b) never match a MIR name that carries the path, so
                // the contract would be dropped and the body checked against no
                // postcondition (a false proof). [`Specs::resolve`] matches the
                // full path, then a unique suffix of it.
                match enclosing.get(lineno).copied().flatten() {
                    Some(loc) => {
                        specs.by_method.insert((loc.0, loc.1, name), std::mem::take(&mut pending));
                    }
                    None => {
                        let mut path = scope_path.get(lineno).cloned().unwrap_or_default();
                        path.push(name);
                        let key = path.join("::");
                        // A *declaration* inside a `trait` (`fn f(&self) -> u8;`) is
                        // not a function: rustc emits no MIR for it, so keeping it in
                        // `by_fn` reports it `missing` forever and, worse, lets its
                        // key suffix-match an unrelated free function of the same
                        // name -- a false proof that the trait's promise was
                        // discharged. It goes to `by_trait`, where each `impl` of the
                        // trait inherits it. A trait *default* has a body, is real
                        // MIR, and stays in `by_fn` under the `T::value` key rustc
                        // prints for it.
                        let in_trait = !scopes[lineno].trait_path.is_empty();
                        if in_trait && !fn_has_body(&lines, lineno) {
                            specs.by_trait.insert(key, std::mem::take(&mut pending));
                        } else {
                            if !fn_has_body(&lines, lineno) {
                                specs.bodyless.insert(key.clone());
                            }
                            // A second declaration of the same qualified path is a
                            // `#[cfg]`-alternative (Rust compiles exactly one). Mark it
                            // ambiguous so `contract_for_fn` refuses rather than applying
                            // the inactive module's claim.
                            if !seen_contract_keys.insert(key.clone()) {
                                specs.ambiguous.insert(key.clone());
                            }
                            specs.by_fn.insert(key, std::mem::take(&mut pending));
                        }
                    }
                }
            }
            pending = FnContract::default();
            continue;
        }
        // Any other non-comment, non-blank line ends a doc block without a
        // function, so pending contracts are dropped rather than carried over to
        // an unrelated function further down the file.
        if !line.is_empty() && !line.starts_with('#') {
            pending = FnContract::default();
        }
    }
    // Back-insert a bare key for every struct whose bare name is unique
    // crate-wide, so a lookup by the bare tail still resolves. When two structs
    // share a bare name the bare key is *not* created: a bare-tail lookup then
    // misses, and the caller reports the layout as not modelled rather than
    // reading whichever of the two happened to be inserted last (the false proof
    // this keying exists to prevent).
    for (bare, count) in &enum_name_counts {
        if *count != 1 {
            continue;
        }
        if specs.enums.contains_key(bare) {
            continue;
        }
        if let Some(qualified) = enum_paths.get(bare) {
            if let Some(def) = specs.enums.get(qualified).cloned() {
                specs.enums.insert(bare.clone(), def);
            }
        }
    }
    for (bare, count) in &struct_name_counts {
        if *count != 1 {
            continue;
        }
        if specs.structs.contains_key(bare) {
            continue;
        }
        if let Some(qualified) = struct_paths.get(bare) {
            if let Some(def) = specs.structs.get(qualified).cloned() {
                specs.structs.insert(bare.clone(), def);
            }
        }
    }
    specs
}

/// Does this line open an in-code contract block, `spec! { … }`?
///
/// The block is *data for the verifier*, not Rust that runs: the `spec!` macro
/// expands to nothing, so the clauses are inert at runtime and carry no symbols
/// into the artifact. Writing them here rather than in a `///` comment is the
/// difference between a contract a reader can edit only in prose and one that
/// sits next to the code it constrains -- and, more practically, a `spec!` block
/// is *checked to be syntactically valid Rust*, where a doc comment is not.
///
/// Only `spec!` is accepted, and the reason is a soundness one rather than a
/// naming preference. An earlier draft also accepted a bare `verif! { … }`, to
/// keep blocks written that way readable. But `verif` is a plausible name for a
/// *user's own* macro -- a test harness, an assertion helper -- and a macro the
/// crate did not define cannot promise to expand to nothing. Reading its
/// argument as a contract means an unrelated macro's token soup is parsed as
/// `requires:` / `ensures:` and attached to the next `fn`, which is a contract
/// the source never stated. Worse, it is the *false-proof* direction: a body of
/// `{ requires: n == 0, ensures: ret == 0 }` passed to a no-op user macro pinned
/// the precondition and **proved** a function the user never constrained. The
/// documented spelling is `spec!`; a qualified `verif::spec!` is still accepted,
/// because that path can only name this crate's macro.
///
/// **Only this crate's own paths are accepted, and that is a soundness rule, not a
/// naming preference.** The frontend reads source *text*; it cannot resolve a macro,
/// so it cannot tell a re-export of `verif::spec` from an unrelated macro that happens
/// to be called `spec`. An earlier version accepted any head ending in `::spec`, which
/// read `my_macros::spec! { requires: …, ensures: … }` as a contract -- the same
/// false-proof shape the bare `verif!` refusal exists to close, one spelling over. A
/// crate that re-exports the macro can write `verif::spec!` at the use site; losing
/// that convenience is a *lost* proof, which is the direction this crate always takes
/// over a wrong one.
fn spec_block_head(line: &str) -> Option<&str> {
    let brace = line.find('{')?;
    let head = line[..brace].trim_end();
    let head = head.strip_suffix('!').unwrap_or(head).trim_end();
    if head == "spec" || head.ends_with("::spec") { Some(head) } else { None }
}

/// Does this line open a `spec! { … }` block naming *this* crate's macro?
///
/// The accepted spellings are the bare `spec!` and the crate's own qualified path,
/// `verif::spec!` (with the edition-2018 absolute form `::verif::spec!`). Anything
/// else is refused by `is_foreign_spec_block` rather than read as clauses.
fn in_code_block_start(line: &str) -> bool {
    matches!(spec_block_head(line), Some("spec") | Some("verif::spec") | Some("::verif::spec"))
}

/// Does this line open a `*::spec! { … }` block that is *not* this crate's macro?
///
/// It is refused by name for the reason `in_code_block_start` gives: the frontend
/// cannot resolve the path, so it cannot know the macro expands to nothing, and
/// reading its argument as clauses would attach a contract the source never stated.
/// The caller consumes the block so its tokens do not fall through as prose, and
/// records a reason that names the fix -- a silent drop would leave the function
/// verified against `true`.
fn is_foreign_spec_block(line: &str) -> bool {
    matches!(
        spec_block_head(line),
        Some(h) if !matches!(h, "spec" | "verif::spec" | "::verif::spec")
    )
}

/// Does this line open a bare `verif! { … }` block, the spelling an earlier draft
/// accepted as a contract?
///
/// It is *not* read as a contract any more -- see `in_code_block_start` for why a
/// macro the crate does not define cannot be trusted to be a contract. The
/// question is kept as its own predicate because the caller must still *consume*
/// the block and refuse the function, rather than let the tokens fall through as
/// prose and leave the function silently unverified.
fn is_legacy_verif_block(line: &str) -> bool {
    let Some(brace) = line.find('{') else {
        return false;
    };
    let head = line[..brace].trim_end();
    let head = head.strip_suffix('!').unwrap_or(head).trim_end();
    head == "verif"
}

/// Read a `spec! { … }` block starting at `start`, returning its clauses as
/// `(line offset, clause text)` and how many lines the block spans.
///
/// Clauses are separated by top-level commas, which is the macro's own grammar:
///
/// ```text
/// spec! {
///     requires: n <= 200,
///     ensures: ret == n + 1,
/// }
/// ```
///
/// `consumed == 0` means the block never closed: the caller records that as a
/// refusal rather than reading a partial contract.
///
/// The split mirrors `macro_rules!`'s matcher on purpose. A clause body may span
/// lines (`$body:expr` allows it), so splitting per line would cut a body in half
/// -- and a truncated `ensures` is a *weaker* postcondition, which is a false
/// proof rather than a refusal. Reading the grammar the macro declares is what
/// keeps the two from diverging.
fn in_code_block(lines: &[&str], start: usize) -> (Vec<(usize, String)>, usize) {
    // The block is read as **one text**, scanned lexically, rather than per line
    // with `split_once('}')`. Three findings made the per-line version wrong, and
    // all three were silent:
    //
    // * a `}` inside a character literal (`ensures: ret == '}'`) closed the block
    //   early, truncating the clause inside the literal;
    // * a `//` comment after a clause comma was carried into the *next* clause, so
    //   that clause began with `//` and was dropped -- and a dropped `ensures:` is
    //   a false proof, not a lost one;
    // * a `}` inside a string or a block comment did the same as the char case.
    //
    // One scan fixes all three, because the same quote/comment/nesting state that
    // finds the closing brace also finds the clause commas. Two scans would be two
    // chances for them to disagree about where the block ends.
    let mut text = String::new();
    let mut origins: Vec<usize> = Vec::new();
    let mut first = true;
    let mut consumed = 0usize;
    let mut closed = false;
    'lines: for (offset, raw) in lines[start..].iter().enumerate() {
        // A `{` inside a leading comment is not the block's opener, and the macro
        // reader looks for its *first* `{`: the comment is masked (same length, same
        // offsets) so the opener found is the macro's own.
        let head =
            if first { mask_leading_comments(raw) } else { std::borrow::Cow::Borrowed(*raw) };
        let body = if first {
            first = false;
            match head.split_once('{') {
                Some((_, rest)) => rest,
                None => continue,
            }
        } else {
            *raw
        };
        for ch in body.chars() {
            text.push(ch);
            origins.push(offset);
        }
        text.push('\n');
        origins.push(offset);
        consumed = offset + 1;
        // A `}` on this line may be inside a literal or a comment, so the closing
        // brace is decided by the scan, not by the line's text.
        if let Some(at) = block_close_offset(&text) {
            text.truncate(at);
            origins.truncate(at);
            closed = true;
            break 'lines;
        }
    }
    if !closed {
        return (Vec::new(), 0);
    }
    let (clauses, _) = split_clauses(&text, &origins);
    (clauses, consumed)
}

/// Replace a comment with one space, so the tokens on either side stay separate.
///
/// Only added when the piece already has content and does not end in whitespace, so
/// adjacent comments do not accumulate spaces and a leading comment does not make an
/// otherwise empty clause look non-empty.
fn push_separator(piece: &mut String, piece_start: Option<usize>) {
    if piece_start.is_some() && !piece.ends_with(char::is_whitespace) {
        piece.push(' ');
    }
}

/// Split a closed block's text into `(line offset, clause text)` pairs.
///
/// Top-level commas separate clauses -- the macro's grammar is
/// `$($clause:ident : $body:expr,)*` -- while a comma inside parentheses, brackets,
/// braces, a string, a char literal or a comment does not.
///
/// A comment is *replaced by a space*, never deleted. It is not content -- carrying
/// it into the clause made the next clause begin with `//`, so `take_clause` saw no
/// keyword and dropped it, a false proof when the dropped clause was the `ensures:`
/// -- but it *is* a token separator in Rust: `n/**/as` is the cast `n as`, and
/// deleting it glued the neighbours into the single identifier `nasu8`, a name nobody
/// wrote that a body returning an argument of that name could satisfy. The newline
/// ending a `//` comment is itself a separator and is kept.
pub(super) fn split_clauses(text: &str, origins: &[usize]) -> (Vec<(usize, String)>, usize) {
    let bytes = text.as_bytes();
    let mut clauses: Vec<(usize, String)> = Vec::new();
    let mut depth = 0i32;
    // A turbofish's angle brackets nest like parentheses for the *comma* rule:
    // `max::<u8, u8>(1, 2)` has a comma inside `<>` that is not a clause separator.
    // Counting only `()[]{}` split that clause at the generic comma, so the body
    // became `ret == core::cmp::max::<u8` -- a truncated expression, which is a
    // weaker (or malformed) postcondition and therefore a false-proof shape.
    //
    // Only a `::<` opens the count, never a bare `<`: a comparison `a < b` is an
    // operator and must not start a generic list. Once inside, `<`/`>` balance so a
    // nested `Vec<u8>` counts, and a `>` that is half of `->` does not close it (a
    // `fn(u8) -> u8` is a legal generic argument).
    let mut angle = 0i32;
    let mut piece = String::new();
    let mut piece_start: Option<usize> = None;
    let mut i = 0usize;
    while i < bytes.len() {
        let ch = bytes[i];
        // Comments and literals are consumed whole, so a comma or brace inside one
        // is never a delimiter. Each branch skips to just past its construct.
        match ch {
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
                // A comment is a *token separator* in Rust: `n/**/as` is `n as`, and
                // `ret == n/**/as/**/u8` is the cast `n as u8`. Deleting the comment
                // instead of replacing it glued the neighbouring tokens into one
                // identifier (`nasu8`), so the clause named a variable nobody wrote
                // -- and a function with an argument of that name verified a
                // postcondition the source never states. One space preserves the
                // separation without changing what the clause means.
                push_separator(&mut piece, piece_start);
                continue;
            }
            b'/' if bytes.get(i + 1) == Some(&b'*') => {
                let mut d = 1u32;
                i += 2;
                while i < bytes.len() && d > 0 {
                    if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
                        d += 1;
                        i += 2;
                    } else if bytes[i] == b'*' && bytes.get(i + 1) == Some(&b'/') {
                        d -= 1;
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                push_separator(&mut piece, piece_start);
                continue;
            }
            b'"' => {
                if piece_start.is_none() {
                    piece_start = origins.get(i).copied();
                }
                let end = skip_string(bytes, i);
                piece.push_str(&text[i..end]);
                i = end;
                continue;
            }
            b'\'' if is_char_literal_start_bytes(bytes, i) => {
                if piece_start.is_none() {
                    piece_start = origins.get(i).copied();
                }
                let end = skip_char(bytes, i);
                piece.push_str(&text[i..end]);
                i = end;
                continue;
            }
            b'r' | b'b' | b'c' => {
                if let Some((hashes, after)) = raw_string_start(bytes, i) {
                    if piece_start.is_none() {
                        piece_start = origins.get(i).copied();
                    }
                    let end = skip_raw_string(bytes, after, hashes);
                    piece.push_str(&text[i..end]);
                    i = end;
                    continue;
                }
                if piece_start.is_none() && !ch.is_ascii_whitespace() {
                    piece_start = origins.get(i).copied();
                }
                piece.push(ch as char);
                i += 1;
                continue;
            }
            _ => {}
        }
        match ch {
            b'<' if angle > 0 || is_turbofish_open(bytes, i) => {
                angle += 1;
                if piece_start.is_none() {
                    piece_start = origins.get(i).copied();
                }
                piece.push('<');
            }
            b'>' if angle > 0 && bytes.get(i.wrapping_sub(1)) != Some(&b'-') => {
                angle -= 1;
                piece.push('>');
            }
            b'(' | b'[' | b'{' => {
                depth += 1;
                if piece_start.is_none() {
                    piece_start = origins.get(i).copied();
                }
                piece.push(ch as char);
            }
            b')' | b']' | b'}' => {
                depth -= 1;
                piece.push(ch as char);
            }
            b',' if depth == 0 && angle == 0 => {
                let t = piece.trim();
                if !t.is_empty() {
                    clauses.push((piece_start.unwrap_or(0), t.to_string()));
                }
                piece.clear();
                piece_start = None;
            }
            _ => {
                if ch.is_ascii() {
                    if piece_start.is_none() && !(ch as char).is_whitespace() {
                        piece_start = origins.get(i).copied();
                    }
                    piece.push(ch as char);
                } else {
                    // A non-ASCII byte is the start of a multi-byte UTF-8 character,
                    // and every identifier Rust accepts may contain one (`µ`, `日本`).
                    // `ch as char` reads one byte as Latin-1, so `µ` (0xC2 0xB5) became
                    // `Âµ` -- a *different identifier* than the one written, which is a
                    // false proof when a contract names it and an argument of the
                    // mangled spelling exists. Decode the whole character instead.
                    let ch = text[i..].chars().next().unwrap_or('\u{fffd}');
                    if piece_start.is_none() && !ch.is_whitespace() {
                        piece_start = origins.get(i).copied();
                    }
                    piece.push(ch);
                    i += ch.len_utf8();
                    continue;
                }
            }
        }
        i += 1;
    }
    let t = piece.trim();
    if !t.is_empty() {
        clauses.push((piece_start.unwrap_or(0), t.to_string()));
    }
    (clauses, 0)
}

/// Is the `<` at `i` the opening of a turbofish (`::<`)?
///
/// Whitespace between the `::` and the `<` is allowed, because a clause body is an
/// expression a person wrote and rustfmt is not always run. A bare `<` is never a
/// generic opener here: `a < b` is a comparison, and treating it as one would make
/// every relational clause need a closing `>` it does not have.
fn is_turbofish_open(bytes: &[u8], i: usize) -> bool {
    let mut j = i;
    while j > 0 && bytes[j - 1].is_ascii_whitespace() {
        j -= 1;
    }
    j >= 2 && bytes[j - 1] == b':' && bytes[j - 2] == b':'
}

/// The byte offset of the block's closing `}`, ignoring braces inside literals and
/// comments. `None` while the block is still open.
///
/// The scan is the same one [`split_clauses`] runs, so the two cannot disagree about
/// where the block ends. The offset -- not a bare `bool` -- is what keeps the closing
/// brace *out* of the last clause: returning only "closed" left `ret == n + 1 }` as
/// the final clause body, which is a different expression from the one written.
fn block_close_offset(text: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut depth = 0i32;
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            b'/' if bytes.get(i + 1) == Some(&b'*') => {
                let mut d = 1u32;
                i += 2;
                while i < bytes.len() && d > 0 {
                    if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
                        d += 1;
                        i += 2;
                    } else if bytes[i] == b'*' && bytes.get(i + 1) == Some(&b'/') {
                        d -= 1;
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                continue;
            }
            b'"' => {
                i = skip_string(bytes, i);
                continue;
            }
            b'\'' if is_char_literal_start_bytes(bytes, i) => {
                i = skip_char(bytes, i);
                continue;
            }
            b'r' | b'b' | b'c' => {
                if let Some((hashes, after)) = raw_string_start(bytes, i) {
                    i = skip_raw_string(bytes, after, hashes);
                    continue;
                }
                i += 1;
                continue;
            }
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth < 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// The body of clause `keyword`, when `keyword` is exactly that identifier and a
/// colon followed it.
///
/// `keyword` and `rest` come from splitting the clause text at its first colon, so
/// `rest` is `Some` exactly when a colon was present. The keyword must be a bare
/// identifier equal to `want` -- not merely a prefix -- so `requires_extra: x` is not
/// read as a `requires:` clause.
pub(super) fn body_after<'a>(keyword: &str, rest: Option<&'a str>, want: &str) -> Option<&'a str> {
    if keyword == want { rest } else { None }
}
