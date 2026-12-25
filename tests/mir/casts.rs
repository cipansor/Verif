//! Pointers and references to one type that are made ones to another.

use crate::support::told_apart;

#[test]
fn an_address_is_aligned_as_the_type_that_it_is_the_address_of() {
    told_apart(
        r#"
#[repr(C)]
pub struct Head { pub tag: u8, pub len: u32 }
pub struct Loose { pub tag: u8, pub len: u32 }
spec! { ensures: ret == p.len }
pub fn a_struct(p: &Head) -> u32 {
    let q = p as *const Head;
    let _seen = q as usize;
    unsafe { (*q).len }
}
spec! { ensures: ret == p.len }
pub fn a_struct_in_any_order(p: &Loose) -> u32 {
    let q = p as *const Loose;
    let _seen = q as usize;
    unsafe { (*q).len }
}
spec! { requires: !p.is_empty(), ensures: true }
pub fn any_type<T: Copy>(p: &[T]) -> T {
    let q = p.as_ptr();
    let _seen = q as usize;
    unsafe { *q.add(p.len() - 1) }
}
spec! { ensures: true }
pub fn seen_as_a_number_cannot_prove_this(p: &[u8; 4]) -> u16 {
    let _seen = p.as_ptr() as usize;
    unsafe { *(p.as_ptr() as *const u16) }
}
spec! { ensures: true }
pub fn read_before_cannot_prove_this(p: &[u8; 4]) -> u16 {
    let q = p.as_ptr();
    let _read = unsafe { *q };
    unsafe { *(q as *const u16) }
}
spec! { ensures: true }
pub fn a_whole_array_cannot_prove_this(p: &[u8; 4]) -> u16 {
    let q = p as *const [u8; 4];
    let _seen = q as usize;
    unsafe { *(q as *const u16) }
}
"#,
    );
}
