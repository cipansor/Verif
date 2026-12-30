//! Taking a printed callee apart, and finding the body it goes to.

use crate::mir::exec::callee::{CalleeName, Resolved};
use crate::mir::exec::induction::own_calls;
use crate::mir::exec::layout::Layouts;
use crate::mir::link::Linked;
use crate::mir::parse::{Ty, parse_program};
use crate::mir::spec::extract;

#[test]
fn a_printed_callee_is_taken_apart() {
    // The type, the trait with its arguments, the method and its turbofish.
    for (name, ty, tr, args, method, generics) in [
        ("free", None, None, None, "free", 0),
        ("a::b::free::<u8>", Some("a::b"), None, None, "free", 1),
        ("Vec2::push", Some("Vec2"), None, None, "push", 0),
        ("G::<T>::walk", Some("G<T>"), None, None, "walk", 0),
        ("<S as T>::m", Some("S"), Some("T"), None, "m", 0),
        ("<W as Wrap<Option<u8>>>::get", Some("W"), Some("Wrap"), Some("Option<u8>"), "get", 0),
        (
            "<u16 as std::convert::From<u8>>::from",
            Some("u16"),
            Some("std::convert::From"),
            Some("u8"),
            "from",
            0,
        ),
        ("core::num::<impl u8>::wrapping_add", Some("u8"), None, None, "wrapping_add", 0),
        ("core::slice::<impl [u8]>::first", Some("[u8]"), None, None, "first", 0),
        (
            "std::option::Option::<u8>::ok_or::<i32>",
            Some("std::option::Option<u8>"),
            None,
            None,
            "ok_or",
            1,
        ),
        (
            "<&[u8] as IntoIterator>::into_iter",
            Some("&[u8]"),
            Some("IntoIterator"),
            None,
            "into_iter",
            0,
        ),
    ] {
        let c = CalleeName::parse(name);
        assert_eq!(c.self_ty, ty.map(Ty::parse), "the type of `{name}`");
        assert_eq!(c.trait_path.as_deref(), tr, "the trait of `{name}`");
        let args: Vec<Ty> = args.into_iter().map(Ty::parse).collect();
        assert_eq!(c.trait_args, args, "the trait's arguments in `{name}`");
        assert_eq!((c.method.as_str(), c.generics.len()), (method, generics), "`{name}`");
    }
}

/// Where each call goes, given a source and the bodies its dump would hold.
fn goes(src: &str, bodies: &[&str], calls: &[(&str, Option<usize>)]) {
    let dump: String = bodies
        .iter()
        .map(|b| format!("fn {b} -> u8 {{\n    let mut _0: u8;\n\n    bb0: {{\n        return;\n    }}\n}}\n\n"))
        .collect();
    let (prog, specs) = (parse_program(&dump), extract(src));
    assert_eq!(prog.fns.len(), bodies.len());
    let env = Linked::new(&prog, &specs);
    let layouts = Layouts::new(&specs.krate);
    for (call, want) in calls {
        let got = match env.resolve(&layouts, call) {
            Resolved::Body(k, _) => Some(k),
            Resolved::Unsure(_) | Resolved::Elsewhere => None,
        };
        assert_eq!(got, *want, "`{call}`");
    }
}

/// A method prints as the place its `impl` stands and is called by its type, so the source
/// is what connects the two.
#[test]
fn a_method_is_found_by_the_type_its_impl_is_for() {
    let src = "struct A;\nstruct B;\nimpl A { fn m(&self) -> u8 { 1 } }\n\
               impl B { fn m(&self) -> u8 { 2 } }\nfn m(a: &A) -> u8 { 3 }\n";
    goes(
        src,
        &["<impl at f.rs:3:1: 3:7>::m(_1: &A)", "<impl at f.rs:4:1: 4:7>::m(_1: &B)", "m(_1: &A)"],
        &[("A::m", Some(0)), ("B::m", Some(1)), ("m", Some(2)), ("C::m", None)],
    );
}

/// `core`'s methods print the `impl` they stand in, which no local one does.
#[test]
fn a_local_function_does_not_answer_for_core() {
    let src = "fn wrapping_add(a: u8, b: u8) -> u8 { 0 }\n";
    goes(
        src,
        &["wrapping_add(_1: u8, _2: u8)"],
        &[("wrapping_add", Some(0)), ("core::num::<impl u8>::wrapping_add", None)],
    );
}

/// The trait, its arguments and the type all have to be the ones the `impl` names.
#[test]
fn a_trait_call_needs_the_same_trait_and_arguments() {
    let src = "struct L;\nimpl From<L> for u16 { fn from(_: L) -> u16 { 7 } }\nmod m {\n    \
               pub trait From<T> { fn from(t: T) -> Self; }\n    \
               impl From<u8> for u16 { fn from(_: u8) -> u16 { 9 } }\n}\n";
    goes(
        src,
        &["<impl at f.rs:2:1: 2:22>::from(_1: L)", "m::<impl at f.rs:5:5: 5:26>::from(_1: u8)"],
        &[
            ("<u16 as std::convert::From<L>>::from", Some(0)),
            ("<u16 as std::convert::From<u8>>::from", None),
            ("<u16 as m::From<u8>>::from", Some(1)),
        ],
    );
}

/// A trait's own body answers only for a type that implements the trait and does not
/// override it.
#[test]
fn a_default_body_does_not_stand_in_for_an_override() {
    let src = "trait T { fn v(&self) -> u8 { 1 } }\nstruct A;\nstruct B;\nstruct C;\n\
               impl T for A { fn v(&self) -> u8 { 2 } }\nimpl T for B {}\n";
    goes(
        src,
        &["T::v(_1: &Self)", "<impl at f.rs:5:1: 5:13>::v(_1: &A)"],
        &[
            ("<A as T>::v", Some(1)),
            ("<B as T>::v", Some(0)),
            ("<C as T>::v", None),
            // Which type it is depends on who calls.
            ("<Self as T>::v", None),
            ("<X as T>::v", None),
        ],
    );
}

/// Of a `new` that calls that of a field, nothing gets less each time.
#[test]
fn a_call_of_a_namesake_is_no_call_of_itself() {
    let src = "struct A;\nstruct B<T>(T);\ntrait Tr { fn new() -> u8; }\n\
               impl A { fn new() -> u8 { 1 } }\nimpl<T: Tr> B<T> { fn new() -> u8 { 2 } }\n\
               impl<T: Tr> Tr for B<T> { fn new() -> u8 { 3 } }\n";
    let bodies = ["f.rs:4:1: 4:7", "f.rs:5:1: 5:18", "f.rs:6:1: 6:25"];
    for (within, call, want) in [
        (1, "A::new", 0),
        (1, "Vec::<u8>::new", 0),
        (1, "<B<T> as Tr>::new", 0),
        (1, "<T as Tr>::new", 1),
        (1, "B::<T>::new", 1),
        (2, "B::<T>::new", 0),
        (2, "<T as Tr>::new", 1),
        (2, "<B<B<T>> as Tr>::new", 1),
    ] {
        let dump: String = (0..3)
            .map(|i| {
                let call = if i == within { call } else { "f" };
                format!(
                    "fn <impl at {}>::new() -> u8 {{\n    let mut _0: u8;\n\n    bb0: {{\n        \
                     _0 = {call}() -> [return: bb1, unwind continue];\n    }}\n\n    bb1: {{\n        \
                     return;\n    }}\n}}\n\n",
                    bodies[i]
                )
            })
            .collect();
        let (prog, specs) = (parse_program(&dump), extract(src));
        let env = Linked::new(&prog, &specs);
        assert_eq!(own_calls(&env, env.at(within)), want, "`{call}` in {within}");
    }
}
