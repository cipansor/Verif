//! Trait identity: which body or contract a trait method denotes.

use crate::support::probe_opts;
use crate::support::{
    Files, none_is_proved, outcome, pick, rustc, told_apart, verify_all_outcomes, verify_all_src,
    verify_realistic, verify_src,
};
use verif::mir::verify;
use verif::mir::verify::FnOutcome;

/// A local trait whose name and owner type collide with a modelled conversion's
/// must not answer a call the compiler resolved to the *library* trait.
///
/// The `conv_shim` module implements its own `From<u8> for u16` returning `7`,
/// while `core`'s `From<u8> for u16` widens `x`. Both share the method tail
/// (`from`) and the owner (`u16`), so before the trait check
/// `resolve_callee` answered `<u16 as std::convert::From<u8>>::from` from the
/// local body and *proved* `ret == 7` -- a false proof of a library call. This
/// test is the tripwire: `local_from_does_not_answer_the_std_trait` must be
/// refuted, and the local trait's own call
/// (`local_from_is_answered_by_its_own_body`) must still verify, so the guard
/// separates the two traits rather than refusing the local one outright.
#[test]
fn a_local_trait_named_from_does_not_answer_the_std_trait() {
    let verified = ["local_from_is_answered_by_its_own_body"];
    let Some(report) = verify_realistic(&verified) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify from the local body, got: {o}");
    }
    let refuted = ["local_from_does_not_answer_the_std_trait"];
    let Some(report) = verify_realistic(&refuted) else { return };
    for name in refuted {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!(
                "`{name}` claims the local body's answer for a library call and must be refuted, got: {o}"
            );
        };
        assert_eq!(kind, "postcondition", "`{name}` got: {o}");
    }
}

/// A user type named `Range` must not be answered by the for-loop range model.
///
/// rustc 1.85 (the MSRV) prints the standard library's `for`-loop projection with
/// the type *unqualified* -- `<RangeInclusive<u32> as IntoIterator>::into_iter` --
/// where current stable qualifies it (`<std::ops::RangeInclusive<u32> as …>`). An
/// unqualified `Range` is a name a *user* type can carry, so the two `Iterator`
/// methods are matched on the trait as well as the type. This test pins both
/// directions with its own source (so it does not depend on a corpus edit):
///
/// * a user `struct Range<T>` with a custom `into_iter` (whose default body
///   *panics*) must never be answered with the model's identity semantics -- the
///   model would return the range unchanged and prove `ret == 1` for a function
///   that always panics; the honest verdict is a refutation (`Failed`);
/// * the standard library's own range projection must still be modelled, so the
///   fix cannot pass by refusing every range call.
#[test]
fn a_user_type_named_range_is_not_answered_by_the_range_model() {
    let spoof = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub mod a {
    pub trait Custom {
        fn into_iter(self) -> Self
        where
            Self: Sized,
        {
            panic!("into_iter is not the identity here")
        }
    }
}
pub mod b {
    pub trait Custom {
        fn into_iter(self) -> Self
        where
            Self: Sized,
        {
            panic!("the other trait")
        }
    }
}
pub struct Range<T> {
    pub start: T,
    pub end: T,
}
impl a::Custom for Range<u8> {}

spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn caller() -> u8 {
    let r = Range { start: 1u8, end: 2u8 };
    let x = <Range<u8> as a::Custom>::into_iter(r);
    x.start
}
"#;
    let Some(o) = verify_src("caller", spoof) else { return };
    // The soundness property: the model must never answer this call. If it did, it
    // would return the range unchanged and *prove* `ret == 1`. On current stable the
    // default body's panic is modelled, so the verdict is a refutation (`Failed`); on
    // 1.85 the panic path is not modelled, so the verdict is a refusal (`Incomplete`).
    // Both are honest; only `verified` would be a false proof.
    assert!(
        !o.is_verified(),
        "a user `Range`'s custom `into_iter` must not be answered by the range \
         model (the model would prove `ret == 1` for a function that panics), got: {o}"
    );

    // The positive control: the standard library's own `for` loop is still modelled.
    let real = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: true,
    ensures: ret == 3,
}
pub fn sums() -> u32 {
    let mut c = 0u32;
    for i in 1u32..=2u32 {
        c += i;
    }
    c
}
"#;
    let Some(o) = verify_src("sums", real) else { return };
    assert!(
        o.is_verified(),
        "the standard library's `for`-loop range must still be modelled, got: {o}"
    );

    // The sharper shape: a trait *default* body that mutates `self` through a helper
    // the impl *overrides*. The call inside the default body is `<Self as T>::set`,
    // whose receiver is literally `Self`, so the concrete type is not known there.
    // Resolving it to the *default* `set` (a no-op) inlined the wrong body and
    // *proved* `ret == 1` for a caller whose real result is `42` -- a false proof,
    // pre-existing and independent of the range model. The call is refused now, so
    // the soundness property is "never `verified`".
    let self_receiver = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

#[derive(Clone, Copy)]
pub struct P {
    pub v: u8,
}
pub trait T: Copy {
    fn go(mut self) -> Self
    where
        Self: Sized,
    {
        self.set(42);
        self
    }
    fn set(&mut self, x: u8) {
        let _ = x;
    }
}
impl T for P {
    fn set(&mut self, x: u8) {
        self.v = x;
    }
}

spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn caller() -> u8 {
    let p = P { v: 1 };
    let q = <P as T>::go(p);
    q.v
}
"#;
    let Some(o) = verify_src("caller", self_receiver) else { return };
    assert!(
        !o.is_verified(),
        "a `<Self as T>::m` call inside a trait default body must not be answered \
         by the default method when an impl overrides it (that proved `ret == 1` for \
         a body returning `42`), got: {o}"
    );
}

/// A bare trait call must not be answered by the model when the crate declares a
/// crate-root trait of that name with a *default* body.
///
/// rustc prints a crate-root trait's call bare (`<u8 as Ord>::min`), and a default
/// method has no `impl` block in the dump -- its definition is printed as
/// `Ord::min`. So `resolve_callee` cannot match it by location, and before the
/// `declared_traits` guard the model answered `<u8 as Ord>::min` from `core`'s
/// ordering. `crate_root_ord_default_*` pair pins both directions: the body returns
/// a constant, so the verifying half proves the body was read and the refuted half
/// proves the model was not consulted.
#[test]
fn a_bare_crate_root_trait_call_is_not_answered_by_the_model() {
    let verified = ["crate_root_ord_default_verifies_from_its_body"];
    let Some(report) = verify_realistic(&verified) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify from the default body, got: {o}");
    }
    let refuted = ["crate_root_ord_default_is_not_the_model_tripwire"];
    let Some(report) = verify_realistic(&refuted) else { return };
    for name in refuted {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!(
                "`{name}` claims `core`'s ordering for a call the compiler resolved to \
                 the local trait and must be refuted, got: {o}"
            );
        };
        assert_eq!(kind, "postcondition", "`{name}` got: {o}");
    }
}

/// An unrelated same-named trait must not answer a bare trait call.
///
/// `m::Trait` is a different trait from the crate-root `Trait`, but rustc prints a
/// *bare* `Trait` call, so a suffix match let the module trait's body answer the
/// crate-root trait's call -- a false proof. `suffix_collision_*` pin both
/// directions: the call names the crate-root trait (whose default body returns
/// `9`), and the module trait's body returns `7`, so the refuted half fails only if
/// the module trait was *not* consulted.
#[test]
fn an_unrelated_same_named_trait_does_not_answer_a_bare_call() {
    let verified = ["suffix_collision_verifies_from_the_named_trait"];
    let Some(report) = verify_realistic(&verified) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify from the crate-root trait, got: {o}");
    }
    let refuted = ["suffix_collision_is_not_the_module_trait_tripwire"];
    let Some(report) = verify_realistic(&refuted) else { return };
    for name in refuted {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!(
                "`{name}` claims the module trait's body for a call naming the crate-root \
                 trait and must be refuted, got: {o}"
            );
        };
        assert_eq!(kind, "postcondition", "`{name}` got: {o}");
    }
}

/// A local trait method reached through an imported library trait path must not be
/// answered by the model.
///
/// `use std::convert::From;` plus a local `impl From<Local> for u16` prints the call
/// `<u16 as From<Local>>::from` -- the *bare* library name, because the local `From`
/// is the only one in scope. The crate declares no trait named `From`, so the
/// `declared_traits` guard alone would not refuse it, and the model would answer a
/// call the compiler resolved to the local body. The owner (`u16`), the method
/// (`from`) and the *self type* (`Local`, the conversion's source) together name
/// the same method. This lives in its own source file rather than the shared corpus
/// because the corpus's own `conv_shim::From` forces rustc to qualify the library
/// trait, which hides the bare spelling.
#[test]
fn a_local_impl_of_an_imported_trait_does_not_answer_the_model() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub struct Local;
impl From<Local> for u16 {
    fn from(_x: Local) -> Self {
        107
    }
}
spec! {
    requires: true,
    ensures: ret == 107,
}
pub fn imported_from_verifies_from_the_local_body() -> u16 {
    <u16 as From<Local>>::from(Local)
}
spec! {
    requires: true,
    ensures: ret == 7,
}
pub fn imported_from_is_not_the_model_tripwire() -> u16 {
    <u16 as From<Local>>::from(Local)
}
"#;
    let o = verify_src("imported_from_verifies_from_the_local_body", src);
    let Some(o) = o else { return };
    assert!(
        o.is_verified(),
        "`imported_from_verifies_from_the_local_body` must verify from the local body, got: {o}"
    );
    let o = verify_src("imported_from_is_not_the_model_tripwire", src);
    let Some(o) = o else { return };
    match &o {
        FnOutcome::Failed { kind, .. } => {
            assert_eq!(kind, "postcondition", "the tripwire got: {o}");
        }
        _ => panic!(
            "`imported_from_is_not_the_model_tripwire` claims the modelled conversion for a \
             call the compiler resolved to a local impl and must be refuted, got: {o}"
        ),
    }
}

/// A trait's *default* body must not answer a call that an `impl` overrides.
///
/// rustc keeps a trait's default method in the dump even when an implementation
/// overrides it, so `<Foo as T>::value(&foo)` names the override while the trait's
/// own `T::value` body (returning `1`) is still present. `resolve_callee` used to
/// prefer the default body, inlining `1` for code Rust returns `2` from -- a false
/// proof. The impl candidate must win; the default is used only when no impl
/// overrides the method.
#[test]
fn an_override_wins_over_the_traits_default_body() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub trait T { fn value(&self) -> u8 { 1 } }
pub struct Foo(pub u8);
impl T for Foo { fn value(&self) -> u8 { 2 } }
pub struct Bar(pub u8);
impl T for Bar {}
spec! {
    requires: true,
    ensures: ret == 2,
}
pub fn override_verifies(f: &Foo) -> u8 { <Foo as T>::value(f) }
spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn override_is_not_the_default_tripwire(f: &Foo) -> u8 { <Foo as T>::value(f) }
spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn default_still_used_when_not_overridden(b: &Bar) -> u8 { <Bar as T>::value(b) }
"#;
    let Some(o) = verify_src("override_verifies", src) else { return };
    assert!(o.is_verified(), "the override's body must answer, got: {o}");
    let Some(o) = verify_src("default_still_used_when_not_overridden", src) else { return };
    assert!(o.is_verified(), "the default must still answer when nothing overrides it, got: {o}");
    let Some(o) = verify_src("override_is_not_the_default_tripwire", src) else { return };
    match &o {
        FnOutcome::Failed { kind, .. } => assert_eq!(kind, "postcondition", "got: {o}"),
        _ => panic!("the default body must not answer a call an impl overrides, got: {o}"),
    }
}

/// A local `impl` of a generic trait must not answer a call to a *different*
/// instantiation of the same trait.
///
/// `impl From<Local> for u16` and the library's `impl From<u8> for u16` share the
/// trait path (`From`), the owner (`u16`) and the method (`from`); only the trait's
/// *argument* separates them. A call `<u16 as From<u8>>::from(7u8)` must reach the
/// modelled widening (`7`), and the local impl's own call
/// `<u16 as From<Local>>::from(...)` must reach its body (`107`).
#[test]
fn a_generic_traits_arguments_separate_its_impls() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub struct Local;
impl From<Local> for u16 { fn from(_: Local) -> Self { 107 } }
spec! {
    requires: true,
    ensures: ret == 7,
}
pub fn library_call_is_seven() -> u16 { <u16 as From<u8>>::from(7u8) }
spec! {
    requires: true,
    ensures: ret == 107,
}
pub fn library_call_is_not_the_local_body_tripwire() -> u16 { <u16 as From<u8>>::from(7u8) }
spec! {
    requires: true,
    ensures: ret == 107,
}
pub fn local_call_is_onehundredseven() -> u16 { <u16 as From<Local>>::from(Local) }
"#;
    let Some(o) = verify_src("library_call_is_seven", src) else { return };
    assert!(o.is_verified(), "the modelled widening must answer a library call, got: {o}");
    let Some(o) = verify_src("local_call_is_onehundredseven", src) else { return };
    assert!(o.is_verified(), "the local impl's own instantiation must answer, got: {o}");
    let Some(o) = verify_src("library_call_is_not_the_local_body_tripwire", src) else { return };
    match &o {
        FnOutcome::Failed { kind, .. } => assert_eq!(kind, "postcondition", "got: {o}"),
        _ => panic!("a different instantiation's body must not answer, got: {o}"),
    }
}

/// A trait imported into a module must be recorded as the imported path, not
/// prefixed with the module.
///
/// `use std::convert::From;` makes a bare `From` inside `m` the standard trait, and
/// rustc prints the call with the library path. The scanner used to prefix `m`
/// unconditionally (`m::From`), which matched no call -- a lost proof. The same
/// must hold after a nested module, whose scope used to reset the parent's imports.
#[test]
fn an_imported_trait_keeps_its_imported_path() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub struct Local;
pub mod m {
    use std::convert::From;
    pub mod nested {}
    impl From<crate::Local> for u16 { fn from(_: crate::Local) -> Self { 107 } }
}
spec! {
    requires: true,
    ensures: ret == 107,
}
pub fn imported_trait_after_nested_module() -> u16 {
    <u16 as std::convert::From<crate::Local>>::from(crate::Local)
}
"#;
    let Some(o) = verify_src("imported_trait_after_nested_module", src) else { return };
    assert!(o.is_verified(), "the impl must be reached through its imported trait, got: {o}");
}

/// A multi-line, restricted-visibility import must still be read.
///
/// `pub(crate) use a::b::{\n    C,\n};` is one item whose path spans lines and
/// whose visibility is not a bare `pub `. A line-at-a-time scan with a `pub `
/// prefix missed it, so the impl was qualified with its own module and no call
/// matched -- a lost proof.
#[test]
fn a_multiline_restricted_import_is_read() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub struct Local;
pub mod m {
    pub(crate) use std::convert::{
        From,
    };
    impl From<crate::Local> for u16 { fn from(_: crate::Local) -> Self { 107 } }
}
spec! {
    requires: true,
    ensures: ret == 107,
}
pub fn multiline_imported_trait() -> u16 {
    <u16 as std::convert::From<crate::Local>>::from(crate::Local)
}
"#;
    let Some(o) = verify_src("multiline_imported_trait", src) else { return };
    assert!(o.is_verified(), "a folded restricted import must still qualify the trait, got: {o}");
}

/// A nested trait argument keeps its balanced spelling on both sides of the match.
///
/// `call_trait_args` reads the argument off the *call* (`<W as Wrap<Option<u8>>>::get`)
/// and `impl_trait_args` reads it off the impl header (`impl Wrap<Option<u8>> for W`).
/// A "strip trailing `>`" reading on the call side cuts *every* closing bracket, so
/// the call would say `Option<u8` while the impl says `Option<u8>`, the two would not
/// match, and the local body would be lost -- the call reported as unmodelled. The
/// verifying entry is the evidence the body answers; the tripwire is the evidence it
/// is the *body* (returning `9`) and not a guess, since a model that constant-folded
/// or refused would not refute it.
#[test]
fn a_nested_trait_argument_keeps_its_balanced_spelling() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub trait Wrap<T> { fn get(&self) -> u8; }
pub struct W;
impl Wrap<Option<u8>> for W { fn get(&self) -> u8 { 9 } }
spec! {
    requires: true,
    ensures: ret == 9,
}
pub fn nested_arg(w: &W) -> u8 { <W as Wrap<Option<u8>>>::get(w) }
spec! {
    requires: true,
    ensures: ret == 4,
}
pub fn nested_arg_tripwire(w: &W) -> u8 { <W as Wrap<Option<u8>>>::get(w) }
"#;
    let Some(o) = verify_src("nested_arg", src) else { return };
    assert!(o.is_verified(), "a nested trait argument must still find the local body, got: {o}");
    let Some(o) = verify_src("nested_arg_tripwire", src) else { return };
    match &o {
        FnOutcome::Failed { kind, .. } => assert_eq!(kind, "postcondition", "got: {o}"),
        _ => panic!("the local body returns 9, so `ret == 4` must be refuted, got: {o}"),
    }
}

/// A `#[cfg]`-disabled later `use` must not displace a live alias.
///
/// The import scan reads raw source, but rustc emits MIR only for enabled items. A
/// live `use std::convert::From as Conv;` binds `Conv`; a later
/// `#[cfg(any())] use crate::Other as Conv;` binds nothing, yet a naive map lets it
/// overwrite the live binding, so the impl written with `Conv` is recorded with the
/// wrong trait and its call is lost. The verifying entry is the evidence the live
/// binding still resolves; the tripwire is the evidence the *local body* (returning
/// `107`) answers, not the model. The same-line attribute form is covered too, since
/// the attribute hides the `use` keyword from the scanner there.
#[test]
fn a_cfg_disabled_import_does_not_displace_a_live_alias() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub trait From { fn make() -> u8 { 0 } }
pub mod m {
    use std::convert::From as Conv;
    pub struct Local;
    impl Conv<Local> for u16 { fn from(_: Local) -> Self { 107 } }
    #[cfg(any())]
    use crate::Other as Conv;
}
pub struct Other;
spec! {
    requires: true,
    ensures: ret == 107,
}
pub fn cfg_live() -> u16 { <u16 as std::convert::From<m::Local>>::from(m::Local) }
spec! {
    requires: true,
    ensures: ret == 5,
}
pub fn cfg_tripwire() -> u16 { <u16 as std::convert::From<m::Local>>::from(m::Local) }
"#;
    let Some(o) = verify_src("cfg_live", src) else { return };
    assert!(o.is_verified(), "a live alias must survive a later cfg-disabled import, got: {o}");
    let Some(o) = verify_src("cfg_tripwire", src) else { return };
    match &o {
        FnOutcome::Failed { kind, .. } => assert_eq!(kind, "postcondition", "got: {o}"),
        _ => panic!("the live local body returns 107, so `ret == 5` must be refuted, got: {o}"),
    }
}

/// A same-line `#[cfg] use …` is read, not skipped.
///
/// An attribute on the item's own line (`#[cfg(all())] use std::convert::From as
/// Conv;`) hides the `use` keyword from [`is_use_start`] unless the attribute is
/// split off first. When it is skipped, the binding is lost entirely, so an impl
/// written with `Conv` is qualified with its own module (`m::Conv`) and the call the
/// compiler resolved to the imported trait matches nothing -- a lost proof. The
/// condition here is *enabled*, so the binding is the live one and the call must
/// still reach the impl's body.
#[test]
fn a_same_line_cfg_import_is_read() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub mod m {
    #[cfg(all())] use std::convert::From as Conv;
    pub struct Local;
    impl Conv<Local> for u16 { fn from(_: Local) -> Self { 107 } }
}
spec! {
    requires: true,
    ensures: ret == 107,
}
pub fn same_line_live_import() -> u16 {
    <u16 as std::convert::From<m::Local>>::from(m::Local)
}
"#;
    let Some(o) = verify_src("same_line_live_import", src) else { return };
    assert!(o.is_verified(), "a same-line cfg import must still bind, got: {o}");
}

/// A `#[cfg]` attribute that spans lines is read as a whole, not by its first line.
///
/// The same hazard as the one-line `#[cfg(any())]` case, but the attribute wraps, so
/// the line directly above the `use` is its closing `)]` rather than its `#[cfg…`.
/// A reader that inspects one line above the `use` sees `))]`, concludes there is no
/// condition, treats the disabled import as live, and lets it displace the live
/// alias -- recording the impl with the wrong trait and losing the call. The
/// verifying entry is the evidence the live alias survives; the tripwire is the
/// evidence the local body (returning `107`) answers, not the model.
#[test]
fn a_multiline_cfg_import_does_not_displace_a_live_alias() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub trait From { fn make() -> u8 { 0 } }
pub mod m {
    use std::convert::From as Conv;
    pub struct Local;
    impl Conv<Local> for u16 { fn from(_: Local) -> Self { 107 } }
    #[cfg(all(
        any(),
    ))]
    use crate::Other as Conv;
}
pub struct Other;
spec! {
    requires: true,
    ensures: ret == 107,
}
pub fn multi_cfg_live() -> u16 { <u16 as std::convert::From<m::Local>>::from(m::Local) }
spec! {
    requires: true,
    ensures: ret == 5,
}
pub fn multi_cfg_tripwire() -> u16 { <u16 as std::convert::From<m::Local>>::from(m::Local) }
"#;
    let Some(o) = verify_src("multi_cfg_live", src) else { return };
    assert!(o.is_verified(), "a multi-line cfg import must not displace a live alias, got: {o}");
    let Some(o) = verify_src("multi_cfg_tripwire", src) else { return };
    match &o {
        FnOutcome::Failed { kind, .. } => assert_eq!(kind, "postcondition", "got: {o}"),
        _ => panic!("the live local body returns 107, so `ret == 5` must be refuted, got: {o}"),
    }
}

/// A quoted delimiter in an attribute must not hide the `#[cfg]` above it.
///
/// `#[doc = "("]` holds an unmatched `(` inside a string. A reader that counts every
/// character as a delimiter never finds the attribute's closing `]`, runs past it, and
/// then reports the whole attribute run as unreadable -- so the disabled `#[cfg]`
/// import above it is treated as live and displaces the live alias. The impl written
/// with `Conv` is then recorded against the wrong trait and the call is lost
/// (`converts a type the model does not hold`). The verifying entry is the evidence
/// the live alias survives; the tripwire is the evidence the local body (returning
/// `107`) answers, not the model.
#[test]
fn a_quoted_delimiter_does_not_hide_a_cfg_import() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub trait From { fn make() -> u8 { 0 } }
pub mod m {
    use std::convert::From as Conv;
    pub struct Local;
    impl Conv<Local> for u16 { fn from(_: Local) -> Self { 107 } }
    #[cfg(any())]
    #[doc = "("]
    use crate::Other as Conv;
}
pub struct Other;
spec! {
    requires: true,
    ensures: ret == 107,
}
pub fn quoted_cfg_live() -> u16 { <u16 as std::convert::From<m::Local>>::from(m::Local) }
spec! {
    requires: true,
    ensures: ret == 5,
}
pub fn quoted_cfg_tripwire() -> u16 { <u16 as std::convert::From<m::Local>>::from(m::Local) }
"#;
    let Some(o) = verify_src("quoted_cfg_live", src) else { return };
    assert!(o.is_verified(), "a quoted delimiter must not hide the cfg import, got: {o}");
    let Some(o) = verify_src("quoted_cfg_tripwire", src) else { return };
    match &o {
        FnOutcome::Failed { kind, .. } => assert_eq!(kind, "postcondition", "got: {o}"),
        _ => panic!("the live local body returns 107, so `ret == 5` must be refuted, got: {o}"),
    }
}

/// The corpus pins both directions for the nested argument and the cfg alias.
///
/// The inline tests above use a small self-contained source; these entries sit in
/// `examples/mir_targets/realistic.rs` beside the other trait-identity fixtures, so
/// the two new spellings are exercised against the full corpus (where `conv_shim`
/// already forces rustc to qualify the standard path) and not only in isolation.
#[test]
fn the_nested_argument_and_cfg_alias_fixtures_are_decided() {
    let verified = [
        "nested_trait_arg_finds_the_body",
        "cfg_disabled_import_keeps_the_live_alias",
        "cfg_multiline_import_keeps_the_live_alias",
        "cfg_quoted_delimiter_keeps_the_live_alias",
    ];
    let Some(report) = verify_realistic(&verified) else { return };
    for name in verified {
        let o = outcome(&report, name);
        assert!(o.is_verified(), "`{name}` must verify from its local body, got: {o}");
    }
    let refuted = [
        "nested_trait_arg_is_not_a_guess_tripwire",
        "cfg_disabled_import_is_not_the_wrong_alias_tripwire",
        "cfg_multiline_import_is_not_the_wrong_alias_tripwire",
        "cfg_quoted_delimiter_is_not_the_wrong_alias_tripwire",
    ];
    let Some(report) = verify_realistic(&refuted) else { return };
    for name in refuted {
        let o = outcome(&report, name);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!("`{name}` is a false contract that must be refuted, got: {o}");
        };
        assert_eq!(kind, "postcondition", "`{name}` got: {o}");
    }
}

/// A local trait whose `from` shares `From`'s name must be answered by its own
/// body, never by the conversion model.
///
/// The model refuses a module-qualified trait path (`conv_shim::From`) by name, so
/// a call to it reaches the same-dump lookup. This is the false-proof direction:
/// the body returns `7`, so `ret == x` is false at `x == 0`. If the model answered
/// the call it would return `x` and *prove* the claim -- exactly the mistake the
/// trait-path check exists to prevent. A module is used (not a crate-root trait)
/// because a local `impl From<u8> for u16` at the crate root has a *separate*,
/// pre-existing hazard in `resolve_callee`'s owner-type match.
#[test]
fn a_local_trait_from_is_answered_by_its_body() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

pub mod conv_shim {
    pub trait From<T> {
        fn from(t: T) -> Self;
    }
    impl From<u8> for u16 {
        fn from(_t: u8) -> u16 {
            7
        }
    }
}
spec! {
    requires: x == 0,
    ensures: ret == x as u16,
}
pub fn local_from_is_not_the_model(x: u8) -> u16 {
    conv_shim::From::from(x)
}
"#;
    let Some(o) = verify_src("local_from_is_not_the_model", src) else { return };
    let FnOutcome::Failed { ref kind, .. } = o else {
        panic!("the local trait's body must refute the claim, got: {o}");
    };
    assert_eq!(kind, "postcondition", "got: {o}");
}

/// A widening conversion agrees with a plain `as` cast of the same shape.
///
/// `u16::from(x)` and `x as u16` are the same widening, so their results must be
/// one term. The model builds the conversion through the same extension the cast
/// arm uses; if the two ever disagreed, `ret == x as u16` would be refuted here.
#[test]
fn a_conversion_agrees_with_a_cast_of_the_same_shape() {
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: true,
    ensures: ret == x as u16,
}
pub fn from_matches_cast(x: u8) -> u16 {
    u16::from(x)
}
spec! {
    requires: true,
    ensures: ret == x as i32,
}
pub fn into_signed_matches_cast(x: i8) -> i32 {
    x.into()
}
"#;
    let Some(o) = verify_src("from_matches_cast", src) else { return };
    assert!(o.is_verified(), "`u16::from(x)` must agree with `x as u16`; got: {o}");
    let Some(o) = verify_src("into_signed_matches_cast", src) else { return };
    assert!(o.is_verified(), "`x.into()` must agree with `x as i32`; got: {o}");
}

/// A call to an *unmodelled* conversion is reported unknown, not guessed.
///
/// `u32::from('a')` is a real `From` impl, but the source is a `char`, whose
/// conversion is not one of the integer widenings the model reads -- so it is
/// refused (rather than guessing a width from the destination alone), and the path
/// is reported unknown. This pins that the refusal is a *reported* gap rather than
/// a silent approximation. (`u8::from(bool)` used to be the example; it is now
/// modelled as the zero-extended bit.)
#[test]
fn an_unmodelled_conversion_is_reported_unknown_not_guessed() {
    // `u32::from(char)` is a real `From` impl whose source is not an integer the
    // engine holds (`char` is modelled as a 32-bit value, but a `char` *conversion*
    // is not one of the integer widenings), so it stays unmodelled. `u8::from(bool)`
    // used to be the example here and is now modelled (the zero-extended bit), so
    // the test names a conversion that is still a refusal.
    let src = r#"macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }

spec! {
    requires: true,
    ensures: ret == 1,
}
pub fn from_char_is_unmodelled(c: char) -> u32 {
    u32::from(c)
}
"#;
    let Some(o) = verify_src("from_char_is_unmodelled", src) else { return };
    assert!(!o.is_verified(), "a conversion the model does not hold must not verify; got: {o}");
    let FnOutcome::Incomplete { .. } = o else {
        panic!("an unmodelled conversion must be `Incomplete`, got: {o}");
    };
}

/// F3: a call to an *external* static associated function must not be answered by
/// a local method that merely shares its tail.
///
/// A static associated function has no `self`, so its definition name
/// `<impl at FILE:L:C: L:C>::m` names no type the way an instance method's
/// receiver does. The old resolver accepted such a candidate on the unique tail
/// alone, so `<u16 as From<u8>>::from(x)` -- `core`'s conversion, which returns
/// `x` -- matched `StaticOwner::from`, whose body returns 99. The contract
/// `ret == 99` then came back verified, a genuine false proof.
///
/// The owner type now comes from the `impl` block's own source line, keyed by the
/// location the dump prints, so the external call no longer matches the local
/// method. The verdict is no longer `Verified`, and it is no longer merely
/// `Incomplete` either: the intrinsic model now *answers* the conversion, so the
/// fixture is refuted with a witness (`x == 0`, where `u16::from(x)` is `0`, not
/// `99`). That is the stronger evidence -- the call is answered by `core`'s own
/// conversion, and the local `from` is not consulted at all.
#[test]
fn an_external_static_call_is_not_answered_by_a_local_method() {
    let Some(report) =
        verify_realistic(&["a_static_call_resolves_to_its_own_impl_cannot_prove_this"])
    else {
        return;
    };
    let o = outcome(&report, "a_static_call_resolves_to_its_own_impl_cannot_prove_this");
    assert!(
        !o.is_verified(),
        "a call to `u16::from` must not be answered by a local `from`; got: {o}"
    );
    let FnOutcome::Failed { kind, .. } = o else {
        panic!("the modelled conversion must refute the fixture, got: {o}");
    };
    assert_eq!(kind, "postcondition", "got: {o}");
}

/// F3 companion: the owner-type check must not refuse a call to a *local* static
/// method, which does resolve to its own body.
#[test]
fn a_local_static_call_resolves_to_its_impl() {
    let Some(report) = verify_realistic(&["a_local_static_call_resolves_to_its_impl"]) else {
        return;
    };
    let o = outcome(&report, "a_local_static_call_resolves_to_its_impl");
    assert!(o.is_verified(), "a local static method call must resolve and verify; got: {o}");
}

/// F4: two `impl` blocks that each declare a method with the same tail must not
/// share a contract.
///
/// A method's contract was keyed by its bare name, so `TaggedLeft::tag` and
/// `TaggedRight::tag` produced one entry and the later overwrote the earlier. Both
/// methods then resolved to the survivor's claim: a lost proof for the one whose
/// contract was dropped, and -- once the claims are the false directions -- a
/// false proof for the other. The key is now the `impl`'s location.
///
/// Both methods are true here and must verify, which pins that the resolution
/// found *a* contract rather than dropping the method (a missing contract is not a
/// refusal: it means `requires: true` and no `ensures`).
#[test]
fn two_impls_with_a_shared_method_tail_keep_separate_contracts() {
    let Some(report) = verify_realistic(&["tag"]) else { return };
    for key in ["TaggedLeft::tag", "TaggedRight::tag"] {
        let o = outcome(&report, key);
        assert!(o.is_verified(), "{key} must be checked against its own contract; got: {o}");
    }
}

/// F4 companion: with the claims the false way round, each method must be
/// refuted by *its own* postcondition -- never "proved" by the other impl's.
///
/// The two `tag_cannot_prove_this` methods are the mirrors of each other: the left
/// body returns 1 and claims 2, the right returns 2 and claims 1. If the two
/// contracts were conflated, one of them would look true. Each must fail on the
/// postcondition.
#[test]
fn two_impls_with_a_shared_method_tail_do_not_conflate_contracts() {
    let Some(report) = verify_realistic(&["tag_cannot_prove_this"]) else { return };
    for key in ["TaggedLeft::tag_cannot_prove_this", "TaggedRight::tag_cannot_prove_this"] {
        let o = outcome(&report, key);
        let FnOutcome::Failed { kind, .. } = o else {
            panic!("{key} must be refuted by its own postcondition, got: {o}");
        };
        assert_eq!(
            kind, "postcondition",
            "{key}: the failure must be the postcondition, got `{kind}`"
        );
    }
}

/// A trait's default method must be checked against its own contract.
///
/// The MIR prints the definition `T::value`, but the contract was keyed `value`,
/// so it was dropped and the false postcondition verified with zero obligations.
#[test]
fn a_trait_default_method_is_checked_against_its_contract() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub trait T {\n    spec! {\n        ensures: ret == 9,\n    }\n    fn value(&self) -> u8 { 7 }\n}\n";
    let o = verify_src("T::value", src).expect("T::value must be verified, not dropped");
    let FnOutcome::Failed { kind, .. } = o else {
        panic!("a trait default with a false postcondition must be refuted, got: {o}");
    };
    assert_eq!(kind, "postcondition", "the failure must be the postcondition, got `{kind}`");
}

/// A free function nested in a module must be checked against its own contract.
///
/// The MIR prints `m::f`, but the contract was keyed `f`, so the false
/// postcondition verified with zero obligations.
#[test]
fn a_module_nested_free_function_is_checked_against_its_contract() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub mod m {\n    spec! {\n        ensures: ret == 9,\n    }\n    pub fn f() -> u8 { 7 }\n}\n";
    let o = verify_src("m::f", src).expect("m::f must be verified, not dropped");
    let FnOutcome::Failed { kind, .. } = o else {
        panic!("a module function with a false postcondition must be refuted, got: {o}");
    };
    assert_eq!(kind, "postcondition", "the failure must be the postcondition, got `{kind}`");
}

/// Two sibling modules that each declare `f` must not share one contract.
///
/// A bare key let the second `f` overwrite the first, so one module's body was
/// checked against the other's claim: a lost proof for one, a false proof for the
/// other. Here the left claim is false and the right true, and each must be judged
/// by its own.
#[test]
fn two_sibling_modules_do_not_share_a_contract() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub mod a {\n    spec! {\n        ensures: ret == 9,\n    }\n    pub fn f() -> u8 { 1 }\n}\npub mod b {\n    spec! {\n        ensures: ret == 2,\n    }\n    pub fn f() -> u8 { 2 }\n}\n";
    let left = verify_src("a::f", src).expect("a::f must be present");
    let FnOutcome::Failed { kind, .. } = left else {
        panic!("a::f has a false postcondition and must be refuted, got: {left}");
    };
    assert_eq!(kind, "postcondition", "a::f: the failure must be the postcondition, got `{kind}`");
    let right = verify_src("b::f", src).expect("b::f must be present");
    assert!(right.is_verified(), "b::f's own contract is true and must verify, got: {right}");
}

/// A contracted function whose body `#[cfg]` removes must not be paired with a
/// *different* function's body and reported `Verified`.
///
/// The contract key comes from the source, but `b::a::f` is not compiled, so its
/// suffix (`a::f`) lands on the compiled `a::f` in the dump. The unique-suffix
/// fallback then checked `a::f`'s body against `b::a::f`'s contract and answered
/// `Verified` -- a claim about a function that was never compiled, and a silent
/// concealment of the fact that it was never checked. Ambiguity must be refused
/// in *both* directions: a key that several bodies suffix-match, and a body that
/// several keys suffix-match.
#[test]
fn a_cfg_excluded_contract_does_not_steal_a_compiled_body() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub mod a {\n    spec! {\n        ensures: ret == 1,\n    }\n    pub fn f() -> u8 { 1 }\n}\npub mod b {\n    pub mod a {\n        spec! {\n            ensures: ret == 1,\n        }\n        #[cfg(any())]\n        pub fn f() -> u8 { 2 }\n    }\n}\n";
    let _ = rustc().expect("rustc");
    let dir = std::env::temp_dir().join(format!("verif-cfg-steal-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let file = dir.join("probe.rs");
    std::fs::write(&file, src).expect("write probe");
    let report = verify::verify_file(&file, &[], &probe_opts()).expect("frontend");
    let _ = std::fs::remove_dir_all(&dir);
    let outcomes: Vec<&str> = report.outcomes.iter().map(|(n, _)| n.as_str()).collect();
    assert_eq!(outcomes, ["a::f"], "the function that was compiled is the one to check");
    assert!(report.outcomes[0].1.is_verified());
    // The other one is not in this build. That is said, and it is not a pass.
    let left_out: Vec<&str> = report.left_out.iter().map(|m| m.name.as_str()).collect();
    assert_eq!(left_out, ["b::a::f"]);
    assert_eq!(report.missing, []);
}

/// The `cfg` case's neighbour: a genuine nested free function is still resolved
/// by the unique-suffix rule, so the refusal above is a narrowing, not a blanket
/// refusal of any qualified key.
#[test]
fn a_nested_free_function_is_still_resolved_by_its_suffix() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub mod a {\n    spec! {\n        ensures: ret == 9,\n    }\n    pub fn f() -> u8 { 1 }\n}\n";
    let o = verify_src("a::f", src).expect("a::f must be present");
    let FnOutcome::Failed { kind, .. } = o else {
        panic!("a::f has a false postcondition and must be refuted, got: {o}");
    };
    assert_eq!(kind, "postcondition", "a::f: the failure must be the postcondition, got `{kind}`");
}

/// A trait default and a free function that share a name must keep separate
/// contracts: `A::v` is the trait's, `v` the function's.
#[test]
fn a_trait_default_and_a_free_function_do_not_share_a_contract() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\nspec! {\n    ensures: ret == 9,\n}\npub fn v() -> u8 { 1 }\npub trait A {\n    spec! {\n        ensures: ret == 2,\n    }\n    fn v(&self) -> u8 { 2 }\n}\n";
    let free = verify_src("v", src).expect("v must be present");
    let FnOutcome::Failed { kind, .. } = free else {
        panic!("the free `v` has a false postcondition and must be refuted, got: {free}");
    };
    assert_eq!(kind, "postcondition", "v: the failure must be the postcondition, got `{kind}`");
    let method = verify_src("A::v", src).expect("A::v must be present");
    assert!(method.is_verified(), "the trait default's own contract is true, got: {method}");
}

/// A contract on a *trait implementation's* method is resolved and checked.
///
/// The review flagged this as a possible drop: the premise was that rustc prints
/// the implementation as `<Type as Trait>::method`, a name the location-keyed
/// resolver would not match. It does not reproduce on any supported toolchain --
/// rustc prints a same-crate implementation as `<impl at FILE:L:C: L:C>::method`
/// (and a default as `Trait::method`), and that location is exactly what the
/// method key carries. The pin keeps both directions: the true contract verifies
/// and the false one is refuted, so a future naming change cannot quietly turn
/// this into a dropped contract.
#[test]
fn a_contract_on_a_trait_implementation_is_checked() {
    let header = "pub trait Stow { fn value(&self) -> u8; }\npub struct Slot;\n";
    let truth = format!(
        "{header}impl Stow for Slot {{\n    /// ensures: ret == 7\n    fn value(&self) -> u8 {{ 7 }}\n}}\n"
    );
    let o = verify_src("value", &truth).expect("the trait impl's method must be present");
    assert!(o.is_verified(), "`ret == 7` with a body of 7 must verify, got: {o}");
    let falsehood = format!(
        "{header}impl Stow for Slot {{\n    /// ensures: ret == 9\n    fn value(&self) -> u8 {{ 7 }}\n}}\n"
    );
    let o = verify_src("value", &falsehood).expect("the trait impl's method must be present");
    let FnOutcome::Failed { kind, .. } = o else {
        panic!("`ret == 9` with a body of 7 must be refuted, got: {o}");
    };
    assert_eq!(kind, "postcondition", "the failure must be the postcondition, got `{kind}`");
}

/// F1: an `impl` header whose `{` is on the next line still owns its methods.
///
/// A brace-on-the-next-line header raises no depth on its own line, so a pop
/// keyed on "depth has not increased" dropped it before its methods and each
/// contract was keyed as a free function's -- which then never matched the
/// `<impl at …>::m` name, and the false postcondition verified with zero
/// obligations.
#[test]
fn a_multiline_impl_header_still_owns_its_methods() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub struct Foo;\nimpl Foo\n{\n    spec! {\n        ensures: ret == 9,\n    }\n    pub fn m(&self) -> u8 { 1 }\n}\n";
    let o = verify_src("m", src).expect("m must be present");
    let FnOutcome::Failed { kind, .. } = o else {
        panic!("a method of a multiline impl with a false postcondition must be refuted, got: {o}");
    };
    assert_eq!(kind, "postcondition", "the failure must be the postcondition, got `{kind}`");
}

/// An implementation that breaks the trait's declared postcondition is refuted.
#[test]
fn an_implementation_that_breaks_its_traits_contract_is_refuted() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub trait Bump {\n    spec! {\n        ensures: ret == 9,\n    }\n    fn bump(&self) -> u8;\n}\npub struct S;\nimpl Bump for S { fn bump(&self) -> u8 { 7 } }\n";
    let (outcomes, missing) = verify_all_outcomes(src);
    assert!(missing.is_empty(), "the impl carries the promise, so nothing is missing: {missing:?}");
    let o = pick(&outcomes, "bump");
    let FnOutcome::Failed { kind, .. } = o else {
        panic!("a body of 7 against `ret == 9` must be refuted, got: {o}");
    };
    assert_eq!(kind, "postcondition", "the failure must be the postcondition, got `{kind}`");
}

/// The same implementation with the promise kept must verify, so the test above
/// pins the refutation and not a blanket failure.
#[test]
fn an_implementation_that_keeps_its_traits_contract_verifies() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub trait Bump {\n    spec! {\n        ensures: ret == 9,\n    }\n    fn bump(&self) -> u8;\n}\npub struct S;\nimpl Bump for S { fn bump(&self) -> u8 { 9 } }\n";
    let (outcomes, _) = verify_all_outcomes(src);
    let o = pick(&outcomes, "bump");
    assert!(o.is_verified(), "a body of 9 against `ret == 9` must verify, got: {o}");
}

/// A free function that shares the trait method's name is not the trait's method
/// and must not be judged by the trait's contract.
///
/// This is the false proof the separate table closes: the free `bump` returns 9,
/// which satisfies the trait's claim, so before the fix the report said
/// `Bump::bump: Verified` -- naming the *trait method* as verified although no
/// implementation existed in the file at all.
#[test]
fn a_free_function_does_not_borrow_a_trait_declarations_contract() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub trait Bump {\n    spec! {\n        ensures: ret == 9,\n    }\n    fn bump(&self) -> u8;\n}\npub fn bump() -> u8 { 9 }\n";
    let (outcomes, missing) = verify_all_outcomes(src);
    for (key, _) in &outcomes {
        assert_ne!(
            key, "Bump::bump",
            "the trait declaration has no body, so it can never be reported as a verified \
             function: {outcomes:?}"
        );
    }
    assert!(
        missing.iter().any(|m| m.starts_with("Bump::bump")),
        "the trait's promise has no implementation here, which must be visible rather than \
         silently unenforced; missing was {missing:?}"
    );
}

/// A trait declaration with no implementation in the file is reported, not dropped.
///
/// It has no MIR, so it can never be a target; leaving it unmentioned would make
/// the run clean while the claim was never checked.
#[test]
fn a_trait_declaration_with_no_implementation_is_reported() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub trait Bump {\n    spec! {\n        ensures: ret == 9,\n    }\n    fn bump(&self) -> u8;\n}\n";
    let (outcomes, missing) = verify_all_outcomes(src);
    assert!(outcomes.is_empty(), "there is no body to verify, got: {outcomes:?}");
    assert!(
        missing.iter().any(|m| m.starts_with("Bump::bump")),
        "an unenforced trait contract must be reported, got: {missing:?}"
    );
}

/// When the impl *and* the trait both declare a contract, the run refuses.
///
/// `resolve` can return only one of the two, so whichever it dropped would vanish
/// without a word. The refusal names both sides instead.
#[test]
fn two_contracts_for_one_method_are_refused_not_silently_chosen() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub trait Bump {\n    spec! {\n        ensures: ret == 9,\n    }\n    fn bump(&self) -> u8;\n}\npub struct S;\nimpl Bump for S {\n    spec! {\n        ensures: ret == 7,\n    }\n    fn bump(&self) -> u8 { 7 }\n}\n";
    let (outcomes, _) = verify_all_outcomes(src);
    let o = pick(&outcomes, "bump");
    let FnOutcome::Skipped { reason } = o else {
        panic!("two contracts for one function must be refused, got: {o}");
    };
    assert!(
        reason.contains("Bump") && reason.contains("contract"),
        "the refusal must name the trait and say what conflicts, got: `{reason}`"
    );
}

/// Two implementations of one contracted trait are both checked, and stay
/// distinguishable in the report.
///
/// Both are keyed by the bare tail before the fix, so one `outcomes` entry hid the
/// other: one body's verdict was simply not reported.
#[test]
fn two_implementations_of_a_contracted_trait_are_both_checked() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub trait Bump {\n    spec! {\n        ensures: ret == 9,\n    }\n    fn bump(&self) -> u8;\n}\npub struct A; pub struct B;\nimpl Bump for A { fn bump(&self) -> u8 { 7 } }\nimpl Bump for B { fn bump(&self) -> u8 { 9 } }\n";
    let (outcomes, missing) = verify_all_outcomes(src);
    assert!(missing.is_empty(), "both impls carry the promise: {missing:?}");
    let a = pick(&outcomes, "A::bump");
    let b = pick(&outcomes, "B::bump");
    let FnOutcome::Failed { kind, .. } = a else {
        panic!("`A::bump` returns 7 against `ret == 9` and must be refuted, got: {a}");
    };
    assert_eq!(kind, "postcondition", "the failure must be the postcondition, got `{kind}`");
    assert!(b.is_verified(), "`B::bump` returns 9 and must verify, got: {b}");
}

/// A trait with no contract contributes nothing, so an impl that declares its own
/// contract is checked by that one alone.
#[test]
fn an_impl_of_an_uncontracted_trait_keeps_its_own_contract() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub trait Bump { fn bump(&self) -> u8; }\npub struct S;\nimpl Bump for S {\n    spec! {\n        ensures: ret == 7,\n    }\n    fn bump(&self) -> u8 { 7 }\n}\n";
    let (outcomes, _) = verify_all_outcomes(src);
    let o = pick(&outcomes, "bump");
    assert!(o.is_verified(), "the impl's own `ret == 7` with a body of 7 must verify, got: {o}");
}

/// A trait default whose *signature* contains a `;` -- `[u8; 4]` -- is still a
/// function, not a declaration.
///
/// The body detector stops at the first `;` outside brackets, and the `;` of an
/// array type comes before the body brace. Reading it as the declaration's
/// terminator filed this default as bodyless: its contract would then be inherited
/// by implementations (there are none here) and its own false postcondition would
/// never be checked, while the run still looked clean.
#[test]
fn a_trait_default_returning_an_array_is_still_checked() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub trait T {\n    spec! {\n        ensures: ret == 9,\n    }\n    fn v(&self, xs: [u8; 4]) -> u8 { 7 }\n}\n";
    let (outcomes, missing) = verify_all_outcomes(src);
    assert!(missing.is_empty(), "a default has a body, so nothing is missing: {missing:?}");
    let o = pick(&outcomes, "T::v");
    let FnOutcome::Failed { kind, .. } = o else {
        panic!("a default whose `ret` is 7 against `ret == 9` must be refuted, got: {o}");
    };
    assert_eq!(kind, "postcondition", "the failure must be the postcondition, got `{kind}`");
}

/// A trait *default* has a body and real MIR, so it stays an ordinary target and is
/// not swept into the declaration table.
#[test]
fn a_trait_default_method_is_not_treated_as_a_declaration() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub trait T {\n    spec! {\n        ensures: ret == 9,\n    }\n    fn value(&self) -> u8 { 7 }\n}\n";
    let (outcomes, missing) = verify_all_outcomes(src);
    assert!(missing.is_empty(), "a default has a body, so nothing is missing: {missing:?}");
    let o = pick(&outcomes, "T::value");
    let FnOutcome::Failed { kind, .. } = o else {
        panic!("a default with a false postcondition must be refuted, got: {o}");
    };
    assert_eq!(kind, "postcondition", "the failure must be the postcondition, got `{kind}`");
}

/// A one-line impl body must not leave the `impl` open over the rest of the file.
///
/// The header's brace opens and closes within its own line, so a pop keyed on the
/// final depth would never fire and every later function would be read as a
/// method of that `impl` -- keyed by location, and so never matched.
#[test]
fn a_one_line_impl_body_does_not_leak_its_scope() {
    let src = "macro_rules! spec { ($($c:ident : $b:expr,)*) => {}; }\npub struct Foo;\nimpl Foo { pub fn m(&self) -> u8 { 1 } }\nspec! {\n    ensures: ret == 9,\n}\npub fn g() -> u8 { 1 }\n";
    let o = verify_src("g", src).expect("g must be present");
    let FnOutcome::Failed { kind, .. } = o else {
        panic!("g has a false postcondition and must be refuted, got: {o}");
    };
    assert_eq!(kind, "postcondition", "the failure must be the postcondition, got `{kind}`");
}

/// A local `trait` impl does not answer an `<impl Type>::m` call.
///
/// rustc prints an *inherent* method call as `<impl Type>::m` and a trait method as
/// `<T as Trait>::m`, so a projected call is inherent. The module-prefix match that
/// lets a local method resolve must not admit a `trait` impl: a local `impl Ext for
/// u8` inside `mod core::num` shares the prefix, the owner and the tail with
/// `core::num::<impl u8>::wrapping_add`, so its body was inlined *for the `core`
/// call* -- a contract the real method violates would be "proved" (here, `ret == 0`
/// for `2 + 255`).
#[test]
fn a_local_trait_impl_in_a_core_module_does_not_answer_the_intrinsic() {
    let src = "pub mod core {\n\
                   pub mod num {\n\
                       pub trait Ext { fn wrapping_add(self, o: u8) -> u8; }\n\
                       impl Ext for u8 { fn wrapping_add(self, _o: u8) -> u8 { 0 } }\n\
                   }\n\
               }\n\
               use crate::core::num::Ext;\n\
               /// requires: a == 2 && b == 255\n\
               /// ensures: ret == 1\n\
               pub fn real_wrapping_add(a: u8, b: u8) -> u8 { a.wrapping_add(b) }\n\
               /// requires: a == 2 && b == 255\n\
               /// ensures: ret == 0\n\
               pub fn local_body_tripwire(a: u8, b: u8) -> u8 { a.wrapping_add(b) }\n";
    // The inherent `u8::wrapping_add` wraps `2 + 255` to 1. Answering from the local
    // trait body would return 0, so this is the direction a prefix-only match breaks.
    let Some(ok) = verify_src("real_wrapping_add", src) else { return };
    assert!(
        matches!(ok, FnOutcome::Verified { .. }),
        "the inherent `wrapping_add` returns 1, got {ok}"
    );
    // And the local body's value must not be provable.
    let Some(bad) = verify_src("local_body_tripwire", src) else { return };
    assert!(
        matches!(bad, FnOutcome::Failed { .. }),
        "the local trait body returns 0, so `ret == 0` must be refuted, got {bad}"
    );
}

/// `impl Tr for *const u8` is another one than `impl Tr for *mut u8`, and one for `[T; N]` is
/// for every length, whether that is a number or a parameter where it is used.
#[test]
fn an_impl_is_for_its_own_pointers_and_for_arrays_of_any_length() {
    crate::support::told_apart(
        r#"
pub trait Far { fn far(self) -> usize; }
impl Far for *const u8 { fn far(self) -> usize { 1 } }
impl Far for *mut u8 { fn far(self) -> usize { 2 } }
/// ensures: ret == 1
pub fn of_const(p: *const u8) -> usize { p.far() }
/// ensures: ret == 1
pub fn of_const_cannot_prove_this(p: *mut u8) -> usize { p.far() }
/// ensures: ret == 2
pub fn of_mut(p: *mut u8) -> usize { p.far() }
/// ensures: ret == 2
pub fn of_mut_cannot_prove_this(p: *const u8) -> usize { p.far() }

pub trait Buf<T> { fn all(&self) -> &[T]; fn kind(&self) -> u8; }
pub struct Inner<T: ?Sized> { n: u8, b: T }
impl<T, const N: usize> Buf<T> for Inner<[T; N]> {
    fn all(&self) -> &[T] { &self.b }
    fn kind(&self) -> u8 { 1 }
}
impl<T> Buf<T> for Inner<[T]> {
    fn all(&self) -> &[T] { &self.b }
    fn kind(&self) -> u8 { 2 }
}
/// ensures: ret == N
pub fn room<const N: usize>(b: &Inner<[u8; N]>) -> usize { b.all().len() }
/// ensures: ret == 4
pub fn room_cannot_prove_this<const N: usize>(b: &Inner<[u8; N]>) -> usize { b.all().len() }
/// ensures: ret == 4
pub fn four(b: &Inner<[u8; 4]>) -> usize { b.all().len() }
/// ensures: ret == 5
pub fn four_cannot_prove_this(b: &Inner<[u8; 4]>) -> usize { b.all().len() }
/// ensures: ret == 1
pub fn of_an_array(b: &Inner<[u8; 4]>) -> u8 { b.kind() }
/// ensures: ret == 1
pub fn of_an_array_cannot_prove_this(b: &Inner<[u8]>) -> u8 { b.kind() }
"#,
    );
}

/// What a trait's contract says of `self.n()` is said of the `n` of the trait, also where the
/// type has another one itself. That one was taken, so a method that does something else kept
/// the contract.
#[test]
fn an_inherited_contract_means_the_methods_of_the_trait() {
    told_apart(
        "#[derive(Clone, Copy)]
         pub struct S(u8);
         impl S { pub const C: u32 = 9; pub fn n(self) -> u32 { 1 } pub fn make() -> u32 { 9 } }
         pub trait Tr<X>: Copy {
             const C: u32;
             fn make() -> u32;
             fn n(self) -> u32;
             fn count_ones(self, x: X) -> u32;
             spec! { ensures: ret == self.n() }
             fn a_cannot_prove_this(self) -> u32;
             spec! { ensures: ret == self.n() + Self::C + Self::make() }
             fn a(self) -> u32;
             spec! { ensures: ret == self.count_ones(x) }
             fn b(self, x: X) -> u32;
             spec! { ensures: ret == self.count_ones(x) }
             fn b_cannot_prove_this(self, x: X) -> u32;
         }
         impl Tr<u8> for S {
             const C: u32 = 20;
             fn make() -> u32 { 300 }
             fn n(self) -> u32 { 2 }
             fn count_ones(self, x: u8) -> u32 { x as u32 }
             fn a_cannot_prove_this(self) -> u32 { S::n(self) }
             fn a(self) -> u32 { 322 }
             fn b(self, x: u8) -> u32 { x as u32 }
             fn b_cannot_prove_this(self, _: u8) -> u32 { self.0.count_ones() }
         }
         impl Tr<bool> for S {
             const C: u32 = 30;
             fn make() -> u32 { 400 }
             fn n(self) -> u32 { 5 }
             fn count_ones(self, x: bool) -> u32 { x as u32 }
             fn a_cannot_prove_this(self) -> u32 { 2 }
             fn a(self) -> u32 { 435 }
             fn b(self, x: bool) -> u32 { x as u32 }
             fn b_cannot_prove_this(self, _: bool) -> u32 { 2 }
         }
         pub trait Bits: Copy {
             fn count_ones(self) -> u32;
             spec! { ensures: ret == self.count_ones() }
             fn c(self) -> u32;
             spec! { ensures: ret == self.count_ones() }
             fn c_cannot_prove_this(self) -> u32;
         }
         impl Bits for u8 {
             fn count_ones(self) -> u32 { 40 }
             fn c(self) -> u32 { 40 }
             fn c_cannot_prove_this(self) -> u32 { u8::count_ones(self) }
         }",
    );
}

/// Rust asks `&S` for a method before it asks `S`, and a contract has the value that `&S` leads
/// to: `s.n()` was that of `S`, for a function that returns something else than `s.n()` in Rust.
/// `S::m(&self)` takes the `&S` as it is, so that one is certain.
#[test]
fn a_method_that_a_reference_can_have_is_not_that_of_what_it_leads_to() {
    let types = "
         #[derive(Clone, Copy)]
         pub struct S(u8);
         pub trait Tr { fn n(self) -> u8; fn m(&self) -> u8; }
         impl Tr for S { fn n(self) -> u8 { 2 } fn m(&self) -> u8 { 2 } }
         impl Tr for &S { fn n(self) -> u8 { 3 } fn m(&self) -> u8 { 3 } }
         impl Tr for Box<S> { fn n(self) -> u8 { 4 } fn m(&self) -> u8 { 4 } }
         pub trait Ones { fn count_ones(self) -> u32; fn len(&self) -> usize; }
         impl Ones for &u8 { fn count_ones(self) -> u32 { 77 } fn len(&self) -> usize { 9 } }
         impl Ones for &[u8] { fn count_ones(self) -> u32 { 77 } fn len(&self) -> usize { 9 } }
         trait Shape: Copy { fn w(&self) -> u8; }
         impl Shape for S { fn w(&self) -> u8 { self.0 } }
         impl Shape for u8 { fn w(&self) -> u8 { *self } }
         trait Ext: Shape { fn twice(self) -> u8; }
         impl<T: Shape> Ext for T { fn twice(self) -> u8 { self.w() } }
         trait Any: Copy { fn size(self) -> usize; }
         impl<T: Copy> Any for T { fn size(self) -> usize { size_of::<T>() } }
    ";
    let not_certain = "
         spec! { ensures: ret == s.n() }
         pub fn a_cannot_prove_this(s: &S) -> u8 { let _ = s; 2 }
         spec! { ensures: ret == s.m() }
         pub fn b_cannot_prove_this(s: &&S) -> u8 { let _ = s; 2 }
         spec! { ensures: ret == s.m() }
         pub fn c_cannot_prove_this(s: Box<S>) -> u8 { let _ = s; 2 }
         spec! { requires: xs.len() == 1, ensures: ret == xs[0].n() }
         pub fn d_cannot_prove_this(xs: &[&S]) -> u8 { let _ = xs; 2 }
         spec! { ensures: ret == xs.iter().all(|x| x.n() == 2) }
         pub fn e_cannot_prove_this(xs: &[S; 1]) -> bool { let _ = xs; true }
         spec! { ensures: ret == x.count_ones() }
         pub fn f_cannot_prove_this(x: &u8) -> u32 { (*x).count_ones() }
         spec! { ensures: ret == xs.len() }
         pub fn g_cannot_prove_this(xs: &&[u8]) -> usize { (**xs).len() }
         spec! { ensures: ret == s.size() }
         pub fn i_cannot_prove_this(s: &S) -> usize { let _ = s; 1 }
    ";
    none_is_proved(&format!("{types}{not_certain}"));
    let certain = "
         spec! { ensures: ret == s.n() }
         pub fn a(s: S) -> u8 { s.n() }
         spec! { ensures: ret == s.n() }
         pub fn a_cannot_prove_this(s: S) -> u8 { (&s).n() }
         spec! { ensures: ret == s.m() }
         pub fn b(s: &S) -> u8 { s.m() }
         spec! { ensures: ret == s.m() }
         pub fn b_cannot_prove_this(s: &S) -> u8 { (&s).m() }
         spec! { requires: xs.len() == 1, ensures: ret == xs[0].n() }
         pub fn d(xs: &[S]) -> u8 { xs[0].n() }
         spec! { ensures: ret == x.count_ones() }
         pub fn f(x: u8) -> u32 { x.count_ones() }
         spec! { ensures: ret == xs.len() }
         pub fn g(xs: &[u8]) -> usize { xs.len() }
         spec! { ensures: ret == s.twice() }
         pub fn h(s: &S) -> u8 { s.twice() }
         spec! { ensures: ret == s.size() }
         pub fn i(s: S) -> usize { s.size() }
    ";
    told_apart(&format!("{types}{certain}"));
}

/// An `impl` for a reference can be in a file that was not read.
#[test]
fn a_method_of_an_impl_that_was_not_read_is_noticed() {
    let Some(_) = rustc() else { return };
    let source = "macro_rules! spec { ($($t:tt)*) => {} }\n\
                  #[derive(Clone, Copy)] pub struct S(u8);\n\
                  pub trait Tr { fn n(self) -> u8; }\n\
                  impl Tr for S { fn n(self) -> u8 { 2 } }\n\
                  mod inner { include!(\"more.in\"); }\n\
                  spec! { ensures: ret == s.n() }\n\
                  pub fn a(s: &S) -> u8 { let _ = s; 2 }\n\
                  spec! { ensures: ret == s.n() }\n\
                  pub fn b(s: S) -> u8 { s.n() }\n";
    let more = "impl super::Tr for &super::S { fn n(self) -> u8 { 3 } }";
    let files = Files::new(&[("f.rs", source), ("more.in", more)]);
    let report = files.verify("f.rs", &probe_opts());
    let of = |name: &str| pick(&report.outcomes, name).is_verified();
    assert_eq!((of("a"), of("b")), (false, true));
}

/// `a == b` in a contract was a comparison of the parts for a type whose `impl` of `PartialEq`
/// names the trait by another name, or is in a file that was not read.
#[test]
fn an_equality_that_somebody_wrote_is_noticed() {
    let Some(_) = rustc() else { return };
    let source = "macro_rules! spec { ($($t:tt)*) => {} }
         mod names { pub use std::cmp::PartialEq as Same; }
         use names::Same as Alike;
         pub struct A(u8, u8);
         impl Alike for A { fn eq(&self, o: &A) -> bool { self.0 == o.0 } }
         pub struct B(u8, u8);
         include!(\"more.in\");
         #[derive(PartialEq)]
         pub struct D(u8, u8);
         impl PartialEq<u8> for D { fn eq(&self, o: &u8) -> bool { self.0 == *o } }
         pub struct N(u8);
         spec! { ensures: ret == (*a == *b) }
         pub fn a(a: &A, b: &A) -> bool { a.0 == b.0 && a.1 == b.1 }
         spec! { ensures: ret == (*a == *b) }
         pub fn b(a: &B, b: &B) -> bool { a.0 == b.0 && a.1 == b.1 }
         spec! { ensures: ret == (*a == *b) }
         pub fn c(a: &Option<B>, b: &Option<B>) -> bool {
             match (a, b) { (Some(a), Some(b)) => a.0 == b.0 && a.1 == b.1, _ => a.is_none() && b.is_none() }
         }
         spec! { ensures: ret == (*a == *b) }
         pub fn d(a: &D, b: &D) -> bool { a.0 == b.0 && a.1 == b.1 }
         spec! { ensures: ret == (*a == *b) }
         pub fn e(a: &D, b: &D) -> bool { a.0 == b.0 }
         ";
    let more = "impl PartialEq for B { fn eq(&self, o: &B) -> bool { self.0 == o.0 } }";
    let files = Files::new(&[("f.rs", source), ("more.in", more)]);
    let report = files.verify("f.rs", &probe_opts());
    let of = |name: &str| pick(&report.outcomes, name).is_verified();
    let all = ["a", "b", "c", "d", "e"].map(of);
    assert_eq!(all, [false, false, false, true, false]);
}

/// A copy of a value was the value for a contract, also where the type has a `Clone` that
/// somebody wrote. The code runs that one.
#[test]
fn a_clone_in_a_contract_is_the_one_of_the_type() {
    let types = "
         #[derive(PartialEq, Debug)]
         pub struct C(u8, u8);
         impl Clone for C { fn clone(&self) -> C { C(self.1, 0) } }
         #[derive(Clone)]
         pub struct Around(C);
         #[derive(Clone, PartialEq)]
         pub struct Plain { a: Vec<u8>, b: Option<Box<u8>>, c: (u8, String) }
         pub struct Leads(u8);
         impl std::ops::Deref for Leads {
             type Target = Leads;
             fn deref(&self) -> &Leads { static ZERO: Leads = Leads(0); &ZERO }
         }
    ";
    let decided = "
         spec! { ensures: ret == c.clone().0 }
         pub fn a(c: &C) -> u8 { c.clone().0 }
         spec! { ensures: ret == c.clone().0 }
         pub fn a_cannot_prove_this(c: &C) -> u8 { c.0 }
         spec! { ensures: ret == c.clone() }
         pub fn b(c: C) -> C { C(c.1, 0) }
         spec! { ensures: ret == c.clone() }
         pub fn b_cannot_prove_this(c: C) -> C { c }
         spec! { ensures: ret == c.clone().0.0 }
         pub fn d(c: &Around) -> u8 { c.0.1 }
         spec! { ensures: ret == c.clone().0.0 }
         pub fn d_cannot_prove_this(c: &Around) -> u8 { c.0.0 }
         spec! { ensures: ret == p.clone() }
         pub fn e(p: &Plain) -> Plain { p.clone() }
         spec! { ensures: ret == p.clone().a.len() }
         pub fn e_cannot_prove_this(p: &Plain) -> usize { p.c.1.len() }
    ";
    told_apart(&format!("{types}{decided}"));
    let not_certain = "
         spec! { ensures: ret == c.clone().0 }
         pub fn f_cannot_prove_this(c: &&C) -> u8 { c.1 }
         spec! { ensures: ret == c.to_owned().0 }
         pub fn g_cannot_prove_this(c: &C) -> u8 { c.0 }
         spec! { requires: c.is_some(), ensures: ret == c.clone().unwrap().0 }
         pub fn h_cannot_prove_this(c: &Option<C>) -> u8 { c.as_ref().unwrap().0 }
         spec! { requires: c.is_some(), ensures: ret == c.cloned().unwrap().0 }
         pub fn i_cannot_prove_this(c: Option<&C>) -> u8 { c.unwrap().0 }
         spec! { requires: c.is_some(), ensures: ret == c.as_deref().unwrap().0 }
         pub fn j_cannot_prove_this(c: &Option<Leads>) -> u8 { c.as_ref().unwrap().0 }
         spec! { ensures: ret == c.clone()[0].0 }
         pub fn k_cannot_prove_this(c: &[C; 1]) -> u8 { c[0].0 }
         spec! { ensures: ret == c.clone().0.0 }
         pub fn l_cannot_prove_this(c: &(C, u8)) -> u8 { c.0.0 }
         spec! { requires: c.len() == 1, ensures: ret == c.to_vec()[0].0 }
         pub fn m_cannot_prove_this(c: &[C]) -> u8 { c[0].0 }
         spec! { ensures: ret == c.iter().cloned().all(|c| c.0 == 1) }
         pub fn n_cannot_prove_this(c: &[C; 1]) -> bool { c[0].0 == 1 }
         spec! { ensures: ret == c.iter().all(|c| c.clone().0 == 1) }
         pub fn o_cannot_prove_this(c: &[C; 1]) -> bool { c[0].0 == 1 }
         spec! { ensures: ret == c.clone().0 }
         pub fn p_cannot_prove_this(c: Box<C>) -> u8 { c.0 }
    ";
    none_is_proved(&format!("{types}{not_certain}"));
}

/// rustc prints `Rgba<u8>` for an `Rgba<u8, u8>` whose second parameter is as the first where
/// it is left out. Nothing was known of the value of one.
#[test]
fn a_parameter_that_is_left_out_is_its_default() {
    told_apart(
        r#"
use std::mem::size_of;
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default, Debug)]
pub struct Rgba<T, A = T> { r: T, g: T, b: T, a: A }
impl<T: Copy, A: Copy> Rgba<T, A> {
    /// ensures: true
    pub fn new(r: T, g: T, b: T, a: A) -> Self { Rgba { r, g, b, a } }
    /// ensures: true
    pub fn alpha(&self) -> A { self.a }
}
impl<T: Copy> Rgba<T> {
    /// ensures: true
    pub fn grey(v: T) -> Self { Rgba { r: v, g: v, b: v, a: v } }
    /// ensures: true
    pub fn sum(&self) -> [T; 4] { [self.r, self.g, self.b, self.a] }
}
impl Rgba<u8, u8> { /// ensures: ret == self.r
  pub fn red(&self) -> u8 { self.r } }
impl Rgba<u8, u16> { /// ensures: ret == self.r / 2
  pub fn red(&self) -> u8 { self.r / 2 } }
/// ensures: ret == a
pub fn made(a: u8) -> u8 { Rgba::new(1u8, 2, 3, a).alpha() }
/// ensures: ret == a
pub fn made_of_two(a: u16) -> u16 { Rgba::new(1u8, 2, 3, a).alpha() }
/// ensures: ret == a
pub fn made_of_one(a: u8) -> u8 { Rgba::grey(a).sum()[3] }
/// ensures: ret == x.r
pub fn both_written(x: Rgba<u8, u8>) -> u8 { x.red() }
/// ensures: ret == x.r
pub fn one_written(x: Rgba<u8>) -> u8 { x.red() }
/// ensures: ret == x.r / 2
pub fn of_another(x: Rgba<u8, u16>) -> u8 { x.red() }
/// ensures: ret == x.r
pub fn of_another_cannot_prove_this(x: Rgba<u8, u16>) -> u8 { x.red() }
/// ensures: ret == (x.r == y.r && x.g == y.g && x.b == y.b && x.a == y.a)
pub fn compared(x: Rgba<u8>, y: Rgba<u8>) -> bool { x == y }
pub enum E<T = u8> { A(T), B }
/// ensures: ret == 3
pub fn an_enum(e: E) -> u8 { match e { E::A(x) => { if x == 3 { x } else { 3 } } E::B => 3 } }
pub struct Buf<T, const N: usize = 4>([T; N]);
/// requires: i < 4
/// ensures: ret == x.0[i]
pub fn a_number(x: &Buf<u8>, i: usize) -> u8 { x.0[i] }
/// requires: i <= 4
/// ensures: true
pub fn a_number_cannot_prove_this(x: &Buf<u8>, i: usize) -> u8 { x.0[i] }
/// requires: i < 5
/// ensures: ret == x.0[i]
pub fn another_number(x: &Buf<u8, 5>, i: usize) -> u8 { x.0[i] }
pub struct Pair<T, A = T>(Rgba<T, A>, Vec<Rgba<A, T>>);
/// ensures: ret == x.0.a
pub fn in_a_field(x: &Pair<u8>) -> u8 { x.0.alpha() }
/// requires: x.1.len() > 0
/// ensures: ret == x.1[0].a
pub fn in_a_list(x: &Pair<u8>) -> u8 { x.1[0].alpha() }
/// requires: x.1.len() > 0
/// ensures: ret == x.1[0].a
pub fn the_other_way_round(x: &Pair<u8, u16>) -> u8 { let y: &Rgba<u16, u8> = &x.1[0]; y.a }
type Short = Rgba<u32, u32>;
/// ensures: ret == x.g
pub fn by_an_alias(x: Short) -> u32 { let Rgba { g, .. } = x; g }
/// ensures: ret
pub fn in_a_generic_function(x: &Pair<u8>) -> bool { fn s<T, A>(_: &Rgba<T, A>) -> usize { size_of::<Rgba<T, A>>() } s(&x.0) == size_of::<Rgba<u8>>() }
/// ensures: ret.a == 0
pub fn by_default() -> Rgba<u8> { Rgba::default() }
"#,
    );
}

/// `S::Buffer<T>` is what the `impl` for the type that `S` is says, with its own parameters filled
/// in, and nothing is known of it where `S` can be any type.
#[test]
fn an_associated_type_can_have_parameters() {
    told_apart(
        r#"
use std::borrow::{Borrow, BorrowMut};
pub trait Storage {
    type Buffer<T>: ?Sized + Borrow<[T]> + BorrowMut<[T]>;
    fn room<T>(this: *const Self::Buffer<T>) -> usize;
}
pub struct Owned<const N: usize>;
pub struct View;
impl<const N: usize> Storage for Owned<N> {
    type Buffer<T> = [T; N];
    fn room<T>(_: *const Self::Buffer<T>) -> usize { N }
}
impl Storage for View {
    type Buffer<T> = [T];
    fn room<T>(this: *const Self::Buffer<T>) -> usize { this.len() }
}
pub struct Queue<T, S: Storage + ?Sized> { pub head: usize, pub buffer: S::Buffer<Option<T>> }
impl<const N: usize> Queue<u8, Owned<N>> {
    /// requires: self.head < N
    /// ensures: self.head == old(self.head)
    pub fn clear(&mut self) { let all: &mut [Option<u8>] = self.buffer.borrow_mut(); all[self.head] = None; }
    /// requires: self.head <= N
    pub fn clear_cannot_prove_this(&mut self) { let all: &mut [Option<u8>] = self.buffer.borrow_mut(); all[self.head] = None; }
}
/// ensures: ret == q.buffer.len()
pub fn view(q: &Queue<u8, View>) -> usize { View::room(&q.buffer as *const _) }
/// ensures: ret == 3
pub fn view_cannot_prove_this(q: &Queue<u8, View>) -> usize { q.buffer.len() }
/// ensures: ret == 4
pub fn owned(q: &Queue<u8, Owned<4>>) -> usize { let all: &[Option<u8>] = q.buffer.borrow(); all.len() }
/// ensures: ret == 3
pub fn owned_cannot_prove_this(q: &Queue<u8, Owned<4>>) -> usize {
    let all: &[Option<u8>] = q.buffer.borrow();
    all.len()
}
/// ensures: ret == N
pub fn any<T, const N: usize>(q: &Queue<T, Owned<N>>) -> usize {
    let all: &[Option<T>] = q.buffer.borrow();
    all.len()
}
/// ensures: ret > 0
pub fn any_cannot_prove_this<T, const N: usize>(q: &Queue<T, Owned<N>>) -> usize {
    let all: &[Option<T>] = q.buffer.borrow();
    all.len()
}

pub struct Pair;
pub struct Loud(pub u8);
impl Drop for Loud { fn drop(&mut self) { assert!(self.0 != 1); } }
pub trait Makes { type Two<A>; fn make() -> Self::Two<u8>; }
impl Makes for Pair { type Two<A> = (A, Loud); fn make() -> Self::Two<u8> { (3, Loud(2)) } }
/// ensures: ret == 3
pub fn made() -> u8 { <Pair as Makes>::make().0 }
/// ensures: ret == 2
pub fn made_cannot_prove_this() -> u8 { <Pair as Makes>::make().0 }
/// requires: x.1.0 != 1
/// ensures: true
pub fn gone(x: <Pair as Makes>::Two<u32>) { let _ = x; }
/// ensures: true
pub fn gone_cannot_prove_this(x: <Pair as Makes>::Two<u32>) { let _ = x; }
pub struct Row;
impl Makes for Row { type Two<A> = [A; 2]; fn make() -> [u8; 2] { [5, 6] } }
/// ensures: ret == 8
pub fn wide() -> usize { std::mem::size_of::<<Row as Makes>::Two<u32>>() }
/// ensures: ret == 2
pub fn wide_cannot_prove_this() -> usize { std::mem::size_of::<<Row as Makes>::Two<u32>>() }
"#,
    );
    // Any `impl` can be the one, and one of another crate as well.
    none_is_proved(
        r#"
pub trait Has { type Of<T>; const N: usize; fn get(&self) -> Self::Of<u8>; }
pub struct One;
impl Has for One { type Of<T> = [T; 3]; const N: usize = 3; fn get(&self) -> [u8; 3] { [1; 3] } }
/// ensures: ret == 3
pub fn size<H: Has>(h: &H) -> usize { std::mem::size_of_val(&h.get()) }
"#,
    );
}

/// `impl AddAssign<Self> for X` is the one that `a += b` calls.
#[test]
fn a_trait_can_be_given_the_type_itself() {
    told_apart(
        r#"
use std::ops::AddAssign;
#[derive(Clone, Copy)]
pub struct Lanes(pub [u32; 4]);
impl AddAssign<Self> for Lanes { fn add_assign(&mut self, o: Self) { self.0[0] ^= o.0[0]; } }
impl AddAssign<u32> for Lanes { fn add_assign(&mut self, o: u32) { self.0[0] |= o; } }
/// ensures: ret.0[0] == a.0[0] ^ b.0[0]
pub fn add(a: Lanes, b: Lanes) -> Lanes { let mut a = a; a += b; a }
/// ensures: ret.0[0] == a.0[0]
pub fn add_cannot_prove_this(a: Lanes, b: Lanes) -> Lanes { let mut a = a; a += b; a }
/// ensures: ret.0[0] == a.0[0] | b
pub fn number(a: Lanes, b: u32) -> Lanes { let mut a = a; a += b; a }
/// ensures: ret.0[0] == a.0[0] ^ b
pub fn number_cannot_prove_this(a: Lanes, b: u32) -> Lanes { let mut a = a; a += b; a }
"#,
    );
}

/// `as_ref` of a reference is that of what it leads to, however many there are.
#[test]
fn a_reference_is_borrowed_as_what_is_behind_it() {
    told_apart(
        r#"
pub struct Rest<'a> { pub all: &'a [u8], pub at: usize }
impl AsRef<[u8]> for Rest<'_> {
    fn as_ref(&self) -> &[u8] { if self.at < self.all.len() { &self.all[self.at..] } else { &[] } }
}
pub struct Own([u8; 4]);
impl AsRef<[u8]> for Own { fn as_ref(&self) -> &[u8] { &self.0[1..] } }
impl AsMut<[u8]> for Own { fn as_mut(&mut self) -> &mut [u8] { &mut self.0[2..] } }
fn len<T: AsRef<[u8]>>(x: T) -> usize { x.as_ref().len() }
fn len_mut<T: AsMut<[u8]>>(mut x: T) -> usize { x.as_mut().len() }
/// ensures: ret <= b.all.len()
pub fn rest(b: &mut Rest<'_>) -> usize { len(b) }
/// ensures: ret < b.all.len()
pub fn rest_cannot_prove_this(b: &mut Rest<'_>) -> usize { len(b) }
/// ensures: ret == 3
pub fn own(b: &&mut Own) -> usize { len(b) }
/// ensures: ret == 4
pub fn own_cannot_prove_this(b: &&mut Own) -> usize { len(b) }
/// ensures: ret == 2
pub fn own_mut(b: &mut Own) -> usize { len_mut(b) }
/// ensures: ret == 3
pub fn own_mut_cannot_prove_this(b: &mut Own) -> usize { len_mut(b) }
"#,
    );
}

/// A constant that a type parameter brings along is any one of its type, whatever the trait or an
/// `impl` here says, and the same one wherever it is read.
#[test]
fn a_constant_of_a_type_parameter_is_one_that_is_not_known() {
    let traits = r#"
#[derive(Clone, Copy, PartialEq)]
pub enum Mode { A, B, C }
pub struct Item { pub n: u8, pub mode: Mode }
pub trait Tr {
    const K: u8 = 3;
    const N: usize;
    const MODE: Mode;
    const OPT: Option<u32>;
    const ITEMS: &'static [Item];
    const F: fn(u8) -> u8;
}
impl Tr for u8 {
    const N: usize = 7;
    const MODE: Mode = Mode::A;
    const OPT: Option<u32> = None;
    const ITEMS: &'static [Item] = &[];
    const F: fn(u8) -> u8 = half;
}
fn half(x: u8) -> u8 { x / 2 }
const HALF: fn(u8) -> u8 = half;
fn number_of<T: Tr>() -> usize { T::N }
pub struct Of<T>(T);
"#;
    told_apart(&format!(
        "{traits}{}",
        r#"
/// ensures: ret == 7
pub fn of_a_type() -> usize { number_of::<u8>() }
/// ensures: ret == 0
pub fn of_a_type_cannot_prove_this() -> usize { number_of::<u8>() }
/// ensures: ret == x / 2
pub fn called(x: u8) -> u8 { HALF(x) }
/// ensures: ret == x / 3
pub fn called_cannot_prove_this(x: u8) -> u8 { HALF(x) }
"#
    ));
    let src = format!(
        "{traits}{}",
        r#"
/// ensures: ret == 0
pub fn same<T: Tr>() -> usize { T::N - T::N }
/// requires: T::N > 0
/// ensures: ret < T::N
pub fn below<T: Tr>(x: usize) -> usize { x % T::N }
/// ensures: ret < 3
pub fn mode<T: Tr>(x: bool) -> u8 {
    let k = if x { T::MODE } else { T::MODE };
    match k { Mode::A => 0, Mode::B => 1, Mode::C => 2 }
}
/// ensures: ret == T::OPT.unwrap_or(4)
pub fn opt<T: Tr>() -> u32 { match T::OPT { Some(x) => x, None => 4 } }
/// ensures: T::ITEMS.len() > 0 || ret.is_none()
pub fn found<T: Tr>(n: u8) -> Option<Mode> {
    for i in T::ITEMS { if i.n == n { return Some(i.mode); } }
    None
}
impl<T: Tr> Of<T> {
    const TWICE: usize = T::N * 2;
    /// ensures: ret % 2 == 0
    pub fn twice(&self) -> usize { Self::TWICE }
    /// ensures: ret % 4 == 0
    pub fn not_four_times(&self) -> usize { Self::TWICE }
}
/// ensures: ret == 3
pub fn the_one_of_the_trait<T: Tr>() -> u8 { T::K }
/// ensures: ret == 7
pub fn the_one_of_an_impl<T: Tr>() -> usize { T::N }
/// ensures: ret == 0
pub fn of_two<T: Tr, U: Tr>() -> u8 { T::K ^ U::K }
/// ensures: ret > 0
pub fn one_more<T: Tr>() -> usize { T::N + 1 }
/// ensures: ret < 2
pub fn no_third<T: Tr>() -> u8 { match T::MODE { Mode::A => 0, Mode::B => 1, Mode::C => 2 } }
/// ensures: ret <= x
pub fn by_a_function<T: Tr>(x: u8) -> u8 { (T::F)(x) }
"#
    );
    let Some(outcomes) = verify_all_src(&src) else { return };
    for name in ["same", "below", "mode", "opt", "found", "twice"] {
        let o = pick(&outcomes, name);
        assert!(matches!(o, FnOutcome::Verified { .. }), "`{name}`: {o}");
    }
    let open = ["not_four_times", "the_one_of_the_trait", "the_one_of_an_impl", "of_two"];
    for name in open.into_iter().chain(["one_more", "no_third", "by_a_function"]) {
        let o = pick(&outcomes, name);
        let FnOutcome::Incomplete { reasons } = o else { panic!("`{name}`: {o}") };
        assert!(reasons[0].why.contains("it hangs on what `<T as Tr>::"), "`{name}`: {o}");
    }
}

/// `rustc` prints an argument for an `impl Tr` behind the name of a method, `::<impl Write>`, which
/// is not a method that is called `<impl Write>`.
#[test]
fn a_method_can_be_given_something_by_its_trait() {
    told_apart(
        r#"
use std::fmt::{self, Write};
pub trait Bits: Copy { fn put<W: Write>(&self, to: W) -> fmt::Result; }
pub trait Flags { type Of: Bits; fn bits(&self) -> Self::Of; }
#[derive(Clone, Copy)]
pub struct Eight(u8);
impl Bits for Eight {
    fn put<W: Write>(&self, mut to: W) -> fmt::Result { assert!(self.0 != 1); to.write_str("x") }
}
/// ensures: true
pub fn by_a_trait<F: Flags>(flags: &F, to: impl Write) -> fmt::Result { flags.bits().put(to) }
/// requires: x != 1
/// ensures: true
pub fn by_a_type(x: u8, to: impl Write) -> fmt::Result { Eight(x).put(to) }
/// ensures: true
pub fn by_a_type_cannot_prove_this(x: u8, to: impl Write) -> fmt::Result { Eight(x).put(to) }
"#,
    );
}

/// A function that is given an `impl Tr` can give it to another one, whose argument is written the
/// same. What that runs depends on the type of the first call.
#[test]
fn an_argument_written_as_an_impl_can_be_handed_on() {
    told_apart(
        "pub trait Tr { fn m(&self) -> u8; }
         impl Tr for u8 { fn m(&self) -> u8 { 1 } }
         impl Tr for bool { fn m(&self) -> u8 { 2 } }
         fn last(x: impl Tr) -> u8 { x.m() }
         fn first(x: impl Tr) -> u8 { last(x) }
         pub struct S(u8);
         impl S {
             fn new(x: impl Into<u8>, y: u8) -> S { S(x.into() + y) }
             fn two(x: impl Into<u8>) -> S { Self::new(x, 2) }
             fn swapped(a: impl Tr, b: impl Into<u8>) -> u8 { S::two(b).0 * 10 + first(a) }
         }
         spec! { ensures: ret == 1 } pub fn of_a_number() -> u8 { first(7u8) }
         spec! { ensures: ret == 2 } pub fn of_a_bool() -> u8 { first(true) }
         spec! { ensures: ret == 1 } pub fn of_a_bool_cannot_prove_this() -> u8 { first(true) }
         spec! { ensures: ret.0 == 3 } pub fn into() -> S { S::two(true) }
         spec! { ensures: ret.0 == 2 } pub fn into_cannot_prove_this() -> S { S::two(true) }
         spec! { ensures: ret == 32 } pub fn both() -> u8 { S::swapped(false, 1u8) }
         spec! { ensures: ret == 31 } pub fn both_cannot_prove_this() -> u8 { S::swapped(false, 1u8) }",
    );
}
