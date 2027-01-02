//! `HashMap` and `HashSet`, of which only the types are known.

use crate::support::{Files, SPEC, probe_opts, rustc};
use verif::mir::verify::{FnOutcome, MirOptions};

/// Check all functions of a source. Of those that are in no type, one called `…_is_not_known` is
/// left open, one called `…_cannot_prove_this` fails, and the others hold. What the crate has for
/// the library to call is not looked at here.
#[track_caller]
pub(crate) fn sorted(source: &str) {
    if rustc().is_none() {
        return;
    }
    let files = Files::new(&[("f.rs", &format!("{SPEC}{source}"))]);
    let report = files.verify("f.rs", &MirOptions { all_functions: true, jobs: 4, ..probe_opts() });
    let called =
        ["hash", "eq", "default", "write", "finish", "drop", "borrow", "boom", "build_hasher"];
    let is_free = |name: &str| !name.contains("::") && !called.contains(&name);
    let free = report.outcomes.iter().filter(|(name, _)| is_free(name));
    assert!(free.clone().count() > 1, "{report}");
    for (name, o) in free {
        let is_right = match o {
            FnOutcome::Failed { .. } => name.ends_with("_cannot_prove_this"),
            FnOutcome::Incomplete { .. } | FnOutcome::Skipped { .. } => {
                name.ends_with("_is_not_known")
            }
            _ => o.is_verified() && !name.contains("_prove_this") && !name.contains("_not_known"),
        };
        assert!(is_right, "{name}: {o}");
    }
}

/// A hasher, and a key that says itself how it is hashed and compared.
const OURS: &str = "
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::marker::PhantomData;
pub struct Fast(u64);
impl Default for Fast { fn default() -> Self { Fast(7) } }
impl Fast { fn add(&mut self, v: u64) { self.0 = (self.0.rotate_left(5) ^ v).wrapping_mul(3); } }
impl Hasher for Fast {
    fn finish(&self) -> u64 { self.0 ^ (self.0 >> 32) }
    fn write(&mut self, bytes: &[u8]) { self.add(bytes.len() as u64) }
    fn write_u32(&mut self, v: u32) { self.add(v.into()) }
}
pub type Map<K, V> = HashMap<K, V, BuildHasherDefault<Fast>>;
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Id(u32);
pub struct Idx<T>(u32, PhantomData<T>);
impl<T> PartialEq for Idx<T> { fn eq(&self, o: &Self) -> bool { self.0 == o.0 } }
impl<T> Eq for Idx<T> {}
impl<T> Hash for Idx<T> { fn hash<H: Hasher>(&self, h: &mut H) { self.0.hash(h) } }
";

fn with_ours(src: &str) -> String {
    format!("{OURS}{src}")
}

/// What is in one can be anything that its type allows, and what was put in is not known.
#[test]
fn what_a_table_gives_is_any_value() {
    sorted(&with_ours(
        "pub fn empty() -> Map<u32, u8> { Map::default() }
         pub fn empty_of_library() -> HashMap<u32, u8> { HashMap::new() }
         spec! { ensures: ret <= 255 }
         pub fn get(m: &Map<u32, u8>, k: u32) -> u32 { m.get(&k).map_or(0, |v| u32::from(*v)) }
         spec! { ensures: ret <= 254 }
         pub fn get_is_not_known(m: &Map<u32, u8>, k: u32) -> u32 {
             m.get(&k).map_or(0, |v| u32::from(*v))
         }
         spec! { ensures: ret == 0 }
         pub fn none_is_not_known(m: &Map<u32, u8>, k: u32) -> u32 {
             if m.get(&k).is_some() { 1 } else { 0 }
         }
         spec! { ensures: ret == 1 }
         pub fn some_is_not_known(m: &Map<u32, u8>, k: u32) -> u32 {
             if m.get(&k).is_some() { 1 } else { 0 }
         }
         pub fn unwrap_is_not_known(m: &Map<u32, u8>, k: u32) -> u8 { *m.get(&k).unwrap() }
         pub fn there_is_not_known(k: u32) {
             let mut m = Map::default();
             m.insert(k, 1u8);
             assert!(!m.contains_key(&k));
         }
         spec! { ensures: ret }
         pub fn replaced_is_not_known(m: &mut Map<u32, u8>, k: u32) -> bool {
             m.insert(k, 1).is_none()
         }
         spec! { ensures: ret < usize::MAX }
         pub fn count(m: &Map<u32, u8>) -> usize { m.len() + 1 }
         spec! { ensures: m.len() == old(m.len()) }
         pub fn same_count_is_not_known(m: &mut Map<u32, u8>) { m.insert(1, 1); }
         pub fn no_count_is_not_known(m: &Map<u32, u8>) { assert!(m.len() == 0); }
         pub fn is_empty_is_not_known(m: &Map<u32, u8>) { assert!(m.is_empty()); }
         pub fn in_a_set(s: &HashSet<u32>, k: u32) -> bool { s.contains(&k) }
         pub fn in_a_set_is_not_known(s: &HashSet<u32>, k: u32) { assert!(s.contains(&k)); }
         pub fn put(s: &mut HashSet<u32>, k: u32) -> bool { s.insert(k) && !s.remove(&k) }
         pub fn text(m: &Map<String, u8>, k: &str) -> Option<u8> { m.get(k).copied() }
         pub fn text_of_library(m: &HashMap<String, u8>, k: &str) -> bool { m.contains_key(k) }
         pub fn entry(m: &mut Map<u32, u32>, k: u32) {
             let n = m.entry(k).or_insert(0);
             *n = n.wrapping_add(1);
         }
         pub fn entry_is_not_known(m: &mut Map<u32, u32>, k: u32) {
             assert!(*m.entry(k).or_insert(0) == 0);
         }
         pub fn made(m: &mut Map<u32, Vec<u8>>, k: u32) { m.entry(k).or_default().clear(); }
         pub fn made_by(m: &mut Map<u32, u8>, k: u32) { m.entry(k).or_insert_with(|| 1); }
         pub fn made_by_is_not_known(m: &mut Map<u32, u8>, k: u32) {
             m.entry(k).or_insert_with(|| panic!());
         }
         pub fn of_an_id(m: &Map<Id, u8>, k: Id) -> bool { m.contains_key(&k) }
         pub fn of_an_index(m: &mut Map<Idx<u8>, u8>, k: Idx<u8>) { m.insert(k, 1); }",
    ));
}

/// The library calls what the crate has for that, with keys that only it has.
#[test]
fn what_hashes_and_compares_is_run() {
    for (what, src) in [
        ("hash", "impl Hash for K { fn hash<H: Hasher>(&self, h: &mut H) { assert!(self.0 != 5); self.0.hash(h) } }
                  impl PartialEq for K { fn eq(&self, o: &K) -> bool { self.0 == o.0 } }"),
        ("eq", "impl Hash for K { fn hash<H: Hasher>(&self, h: &mut H) { self.0.hash(h) } }
                impl PartialEq for K { fn eq(&self, o: &K) -> bool { assert!(o.0 != 5); self.0 == o.0 } }"),
    ] {
        let src = format!(
            "pub struct K(u32); impl Eq for K {{}} {src}
             pub fn get_is_not_known(m: &Map<K, u8>, k: &K) -> bool {{ m.get(k).is_some() }}
             pub fn has_is_not_known(m: &HashMap<K, u8>, k: &K) -> bool {{ m.contains_key(k) }}
             pub fn put_is_not_known(m: &mut HashMap<K, u8>) {{ m.insert(K(1), 1); }}
             pub fn entry_is_not_known(m: &mut Map<K, u8>) {{ m.entry(K(1)).or_insert(1); }}
             pub fn of_a_set_is_not_known(m: &mut HashSet<K>) {{ m.insert(K(1)); }}
             pub fn behind_is_not_known(m: &HashSet<&K>, k: &K) -> bool {{ m.contains(k) }}
             pub fn pairs_is_not_known(m: &HashSet<(u8, K)>, k: &(u8, K)) -> bool {{
                 m.contains(k)
             }}
             pub fn count(m: &Map<K, u8>) -> usize {{ m.len() }}"
        );
        eprintln!("{what}");
        sorted(&with_ours(&src));
    }
    let hasher = |make: &str, write: &str, finish: &str| {
        format!(
            "use std::{{collections::HashMap, hash::{{BuildHasherDefault, Hash, Hasher}}}};
             pub struct Bad(u64);
             impl Default for Bad {{ fn default() -> Self {{ {make} }} }}
             impl Hasher for Bad {{
                 fn finish(&self) -> u64 {{ {finish} self.0 }}
                 fn write(&mut self, b: &[u8]) {{ {write} self.0 = b.len() as u64; }}
             }}
             pub type Map<K, V> = HashMap<K, V, BuildHasherDefault<Bad>>;
             pub fn get@(m: &Map<u32, u8>, k: u32) -> bool {{ m.contains_key(&k) }}
             pub fn of_text@(m: &Map<&str, u8>, k: &str) -> bool {{ m.contains_key(k) }}
             pub fn put@(m: &mut Map<u32, u8>, k: u32) {{ m.insert(k, 1); }}
             pub fn itself@(k: u32, h: &mut Bad) {{ k.hash(h); }}"
        )
    };
    let bad = "_is_not_known";
    sorted(&hasher("Bad(0)", "", "").replace('@', ""));
    // `itself` takes the hasher as it is given, and does not ask for what it made of it.
    let but_itself = |src: String| src.replace("itself@", "itself").replace('@', bad);
    // To put something in, a hasher is made, and to look for it only where there is something.
    let src = hasher("panic!()", "", "").replace("put@", "put_cannot_prove_this");
    sorted(&but_itself(src));
    sorted(&but_itself(hasher("Bad(0)", "", "assert!(self.0 != 4);")));
    sorted(&hasher("Bad(0)", "assert!(b.len() != 4);", "").replace('@', bad));
    sorted(&hasher("Bad(0)", "assert!(self.0 != 9);", "").replace('@', bad));
}

/// The library says that it can do anything with keys that are equal and have another hash, or that
/// are not equal to themselves.
#[test]
fn keys_that_are_equal_are_the_same() {
    let src = |eq: &str, hash: &str| {
        with_ours(&format!(
            "pub struct K(pub u32, pub Option<bool>); impl Eq for K {{}}
             impl PartialEq for K {{ fn eq(&self, o: &K) -> bool {{ {eq} }} }}
             impl Hash for K {{ fn hash<H: Hasher>(&self, h: &mut H) {{ {hash} }} }}
             pub fn get@(m: &Map<K, u8>, k: &K) -> bool {{ m.get(k).is_some() }}
             pub fn put@(m: &mut HashMap<K, u8>, k: K) {{ m.insert(k, 1); }}"
        ))
    };
    let (all, both) = ("self.0 == o.0 && self.1 == o.1", "self.0.hash(h); self.1.hash(h)");
    sorted(&src(all, both).replace('@', ""));
    sorted(&src("!(self.0 != o.0 || o.1 != self.1)", "self.0.hash(h)").replace('@', ""));
    for eq in ["self.0 == o.0", "self.0 != o.0", "false", "self.0 == o.0 && self.1.is_none()"] {
        sorted(&src(eq, both).replace('@', "_is_not_known"));
    }
}

/// The library makes the hashers, and what makes them, and drops what it made.
#[test]
fn a_hasher_is_made_and_dropped() {
    let src = |parts: &str| {
        format!(
            "use std::collections::{{HashMap, HashSet}};
             use std::hash::{{BuildHasher, BuildHasherDefault, DefaultHasher, Hasher}};
             {parts}
             pub type Of<H> = HashMap<u32, u8, BuildHasherDefault<H>>;"
        )
    };
    let hasher = |of: &str| {
        format!(
            "#[derive(Default)] pub struct Noisy({of});
             impl Hasher for Noisy {{
                 fn finish(&self) -> u64 {{ 1 }}
                 fn write(&mut self, _: &[u8]) {{}}
             }}
             pub struct Loud;
             impl Default for Loud {{ fn default() -> Self {{ Loud }} }}
             impl Drop for Loud {{ fn drop(&mut self) {{ panic!() }} }}"
        )
    };
    let uses = "
        pub fn put@(m: &mut Of<Noisy>) { m.insert(1, 1); }
        pub fn has@(m: &Of<Noisy>) -> bool { m.contains_key(&1) }
        pub fn more@(m: &mut Of<Noisy>) { m.reserve(1); }
        pub fn other@(s: &mut HashSet<u32, BuildHasherDefault<Noisy>>) { s.replace(1); }
        pub fn new() -> Of<Noisy> { Of::default() }";
    sorted(&src(&(hasher("u64") + uses)).replace('@', ""));
    let loud = "impl Drop for Noisy { fn drop(&mut self) { panic!() } }";
    for bad in [hasher("u64") + loud, hasher("(u8, Loud)"), hasher("Vec<Loud>")] {
        sorted(&src(&(bad + uses)).replace('@', "_is_not_known"));
    }
    sorted(&src("pub struct M;
         impl Default for M { fn default() -> Self { panic!() } }
         impl BuildHasher for M {
             type Hasher = DefaultHasher;
             fn build_hasher(&self) -> DefaultHasher { DefaultHasher::new() }
         }
         #[derive(Default)] pub struct In(pub u8, pub HashMap<u8, u8, M>);
         pub fn map_is_not_known() -> HashMap<u32, u8, M> { HashMap::default() }
         pub fn set_is_not_known() -> HashSet<u32, M> { Default::default() }
         pub fn inside_is_not_known() -> In { In::default() }
         pub fn entry_is_not_known(m: &mut HashMap<u8, HashSet<u8, M>>) { m.entry(1).or_default(); }
         pub fn any_is_not_known<S: Default>() -> HashMap<u8, u8, S> { HashMap::default() }
         pub fn with(m: M) -> HashMap<u32, u8, M> { HashMap::with_hasher(m) }"));
}

/// What a table lends is there until the table is used again, and a raw pointer does not say so.
#[test]
fn a_raw_pointer_into_a_table_is_not_followed() {
    let uses = [
        (
            "stale",
            "if let Some(r) = m.get_mut(&1) { let p: *mut u8 = &mut **r; unsafe { *p = 1; }
                   m.insert(1, Box::new(2)); unsafe { assert!(*p == 1); } }",
        ),
        (
            "read",
            "if let Some(r) = m.get(&1) { let p: *const u8 = &**r; let a = unsafe { *p };
                  m.reserve(1000); unsafe { assert!(*p == a); } }",
        ),
        (
            "freed",
            "let p: *mut u8 = &mut **m.entry(1).or_default(); unsafe { *p = 3; }
                   m.clear(); unsafe { assert!(*p == 3); }",
        ),
        ("twice", "if let Some(b) = m.get_mut(&1) { drop(unsafe { std::ptr::read(b) }); }"),
        ("in_place", "if let Some(b) = m.get_mut(&1) { unsafe { std::ptr::drop_in_place(b) }; }"),
    ];
    let mut src = String::from("use std::collections::*;\n");
    for (name, body) in uses {
        for (by, table) in [("h", "HashMap"), ("b", "BTreeMap")] {
            let body = if by == "b" {
                body.replace("m.reserve(1000);", "m.clear();")
            } else {
                body.into()
            };
            src += &format!(
                "pub fn {name}_{by}_is_not_known(m: &mut {table}<u8, Box<u8>>) {{ {body} }}\n"
            );
        }
    }
    src += "
        pub fn of_any_type_is_not_known<V: Copy + 'static>(mut m: BTreeMap<u8, V>, v: V) -> V {
            let r: &'static V = unsafe { std::mem::transmute(m.entry(1).or_insert(v)) };
            drop(m);
            *r
        }
        pub fn by_default_is_not_known<V: Copy + Default + 'static>(m: &mut HashMap<u8, V>) -> V {
            let r: &'static V = unsafe { std::mem::transmute(m.entry(1).or_default()) };
            *m = HashMap::new();
            *r
        }";
    sorted(&src);
}

/// The same for those whose keys are in order, of which nobody makes a hash.
#[test]
fn a_table_that_is_in_order() {
    sorted(
        "use std::collections::{BTreeMap, BTreeSet};
         use std::cmp::Ordering;
         /// ensures: ret <= 255
         pub fn get(m: &BTreeMap<u32, u8>, k: u32) -> u32 { m.get(&k).map_or(0, |v| u32::from(*v)) }
         /// ensures: ret <= 254
         pub fn get_is_not_known(m: &BTreeMap<u32, u8>, k: u32) -> u32 {
             m.get(&k).map_or(0, |v| u32::from(*v))
         }
         pub fn of_an_array() -> BTreeMap<u32, (u64, u64)> {
             BTreeMap::from([(1, (8, 8)), (8, (8, 8)), (16, (16, 16))])
         }
         pub fn there_is_not_known() {
             assert!(!BTreeMap::from([(1, 2), (8, 8)]).contains_key(&1));
         }
         pub fn last_is_not_known(m: &BTreeMap<u32, u8>) -> u8 { *m.last_key_value().unwrap().1 }
         pub fn put(s: &mut BTreeSet<String>, k: &str) -> bool {
             s.insert(k.to_string()) && !s.remove(k)
         }
         pub fn entry(m: &mut BTreeMap<u32, u32>, k: u32) {
             let n = m.entry(k).or_insert(0);
             *n = n.wrapping_add(1);
         }
         #[derive(PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
         pub struct D(u32, bool);
         pub fn derived(s: &mut BTreeSet<D>, d: D) -> bool { s.insert(d) || s.contains(&d) }
         #[derive(PartialEq, Eq)]
         pub struct O(u32);
         impl PartialOrd for O {
             fn partial_cmp(&self, o: &O) -> Option<Ordering> { Some(self.cmp(o)) }
         }
         impl Ord for O { fn cmp(&self, o: &O) -> Ordering { assert!(o.0 != 5); Ordering::Less } }
         pub fn its_own_is_not_known(s: &mut BTreeSet<O>) -> bool { s.insert(O(1)) }
         pub fn count(s: &BTreeSet<O>) -> usize { s.len() }
         pub fn of_any<T: Ord>(s: &mut BTreeSet<T>, t: T) -> bool { s.insert(t) }",
    );
}

/// What is taken out has the invariant of its type, so all that is put in has to have it.
#[test]
fn what_is_in_a_table_keeps_its_invariant() {
    sorted(&with_ours(
        "spec! { invariant: self.0 < 10 }
         pub struct Small(u8);
         spec! { ensures: ret < 10 }
         pub fn get(m: &Map<u32, Small>, k: u32) -> u8 { m.get(&k).map_or(0, |v| v.0) }
         spec! { requires: n < 10 }
         pub fn put(m: &mut Map<u32, Small>, k: u32, n: u8) { m.insert(k, Small(n)); }
         pub fn put_cannot_prove_this(m: &mut Map<u32, Small>, k: u32, n: u8) {
             m.insert(k, Small(n));
         }
         pub fn change_is_not_known(m: &mut Map<u32, Small>, k: u32) {
             if let Some(v) = m.get_mut(&k) { v.0 = 20; }
         }
         pub fn entry_is_not_known(m: &mut Map<u32, Small>, k: u32) {
             m.entry(k).or_insert(Small(1)).0 = 20;
         }
         pub fn made_is_not_known(m: &mut Map<u32, Small>, k: u32) {
             m.entry(k).or_insert_with(|| Small(20));
         }
         pub fn key_cannot_prove_this(k: &u32) -> bool {
             let mut m: Map<u32, Small> = Map::default();
             m.insert(*k, Small(20));
             m.get(k).is_none_or(|v| v.0 < 10)
         }",
    ));
}

/// What runs when something in it goes, and what has to be there for it, is not passed over.
#[test]
fn a_table_drops_and_makes_room() {
    sorted(&with_ours(
        "#[derive(PartialEq, Eq, Hash)] pub struct Loud(u32);
         impl Drop for Loud { fn drop(&mut self) { assert!(self.0 != 5); } }
         pub fn put_is_not_known(m: &mut Map<Loud, u8>, k: Loud) { m.insert(k, 1); }
         pub fn gone_is_not_known(m: &mut Map<Loud, u8>, k: &Loud) { m.remove(k); }
         pub fn clear_is_not_known(m: &mut Map<u8, Loud>) { m.clear(); }
         pub fn old_is_not_known(m: &mut Map<u8, Loud>) { m.insert(1, Loud(1)); }
         pub fn entry_is_not_known(m: &mut Map<u8, Loud>) { m.entry(1).or_insert(Loud(5)); }
         pub fn room() -> HashMap<u32, u8> { HashMap::with_capacity(16) }
         pub fn room_is_not_known(n: usize) -> HashMap<u32, u8> { HashMap::with_capacity(n) }
         pub fn more_is_not_known(m: &mut HashMap<u32, u8>) { m.reserve(usize::MAX / 2); }
         spec! { requires: n < 1000000 }
         pub fn some_more(m: &mut HashMap<u32, u8>, n: usize) { m.reserve(n); }
         pub type Big = [u8; (1 << 61) - 1];
         pub fn one_big_is_not_known() -> HashSet<Big> { HashSet::with_capacity(1) }
         pub fn of_big_is_not_known(m: &mut HashMap<u8, [u64; 1 << 58]>) { m.reserve(1); }
         pub fn no_big() -> HashSet<Big> { HashSet::with_capacity(0) }",
    ));
}

/// What is shared with a table is one less when the table lets go of it, or is gone.
#[test]
fn a_table_shares_what_is_in_it() {
    sorted(&with_ours(
        "use std::{cell::RefCell, collections::BTreeMap, rc::{Rc, Weak}, sync::Arc};
         pub fn clears(m: &mut Map<u32, Arc<str>>) { m.clear(); }
         pub fn drops(m: HashMap<u32, Arc<str>>) { drop(m); }
         pub fn drops_ours(m: &mut Map<u32, Arc<str>>) { *m = Map::default(); }
         pub fn puts(m: &mut BTreeMap<u32, Rc<u8>>, v: &Rc<u8>) { m.insert(1, v.clone()); }
         pub fn is_there(v: Rc<u8>) -> u8 {
             let mut m = BTreeMap::new();
             m.insert(1u8, v.clone());
             drop(m);
             *v
         }
         pub fn is_two_is_not_known() {
             let v = Rc::new(1u8);
             let mut m = BTreeMap::new();
             m.insert(1u8, v.clone());
             drop(m);
             assert!(Rc::strong_count(&v) == 2);
         }
         pub fn is_one_is_not_known() {
             let v = Rc::new(1u8);
             let mut m = BTreeMap::new();
             m.insert(1u8, v.clone());
             assert!(Rc::strong_count(&v) == 1);
         }
         pub fn of_another_is_not_known(m: &mut HashMap<u8, Rc<u8>>, v: &Rc<u8>) {
             let n = Rc::strong_count(v);
             m.clear();
             assert!(Rc::strong_count(v) == n);
         }
         pub fn upgrade_is_not_known() {
             let v = Rc::new(1u8);
             let w = Rc::downgrade(&v);
             let mut m = BTreeMap::new();
             m.insert(1u8, v);
             drop(m);
             w.upgrade().unwrap();
         }
         pub fn only_one_is_not_known(m: HashMap<u8, Rc<u8>>, v: Rc<u8>) {
             drop(m);
             assert!(Rc::strong_count(&v) > 1);
         }
         pub fn stale_is_not_known(v: Rc<u8>) -> u8 {
             let p = Rc::as_ptr(&v);
             let mut m = BTreeMap::new();
             m.insert(1u8, v);
             drop(m);
             unsafe { *p }
         }
         pub fn stale_in_a_box_is_not_known() -> u8 {
             let v = Rc::new(Box::new(1u8));
             let p: *const u8 = &**v;
             let mut m = BTreeMap::new();
             m.insert(1u8, v);
             m.clear();
             unsafe { *p }
         }
         pub struct Loud(Weak<Loud>, u32);
         impl Drop for Loud { fn drop(&mut self) { assert!(self.1 != 5); } }
         pub fn loud_is_not_known(m: HashMap<u8, Rc<Loud>>) { drop(m); }
         pub fn clears_loud_is_not_known(m: &mut HashMap<u8, Rc<Loud>>) { m.clear(); }
         pub fn in_a_cell_is_not_known(m: &mut HashMap<u8, Rc<RefCell<Loud>>>) { m.clear(); }
         pub fn of_any_is_not_known(m: HashMap<u8, Rc<dyn Fn()>>) { drop(m); }",
    ));
}

/// What others can change can be changed while a key is hashed, and through what is in a table.
#[test]
fn what_is_seen_from_a_table_is_not_certain() {
    sorted(&with_ours(
        "use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
         static SEEN: AtomicU32 = AtomicU32::new(0);
         pub struct K(u32); impl Eq for K {}
         impl PartialEq for K { fn eq(&self, o: &K) -> bool { self.0 == o.0 } }
         impl Hash for K {
             fn hash<H: Hasher>(&self, h: &mut H) { SEEN.store(1, Relaxed); self.0.hash(h) }
         }
         pub fn counts_is_not_known(m: &HashMap<K, u8>, k: &K) {
             SEEN.store(0, Relaxed);
             m.contains_key(k);
             assert!(SEEN.load(Relaxed) == 0);
         }
         pub fn shared_is_not_known(a: &Cell<u8>, k: u32) {
             let mut m = HashMap::new();
             m.insert(1u32, a);
             a.set(1);
             if let Some(c) = m.get(&k) { c.set(2); }
             assert!(a.get() == 1);
         }
         pub fn lent_is_not_known(k: u32) {
             let mut x = 1u8;
             let mut m = HashMap::new();
             m.insert(1u32, &mut x);
             if let Some(r) = m.get_mut(&k) { **r = 2; }
             assert!(x == 1);
         }
         fn boom() { panic!() }
         pub fn called_is_not_known(k: u32) {
             let mut m: HashMap<u32, fn()> = HashMap::new();
             m.insert(1, boom);
             if let Some(f) = m.get(&k) { f(); }
         }",
    ));
}

/// A type of the crate with one of these names is not one of these, and neither is a key that says
/// what it is borrowed as.
#[test]
fn a_table_of_the_crate_is_another_one() {
    sorted(
        "use std::borrow::Borrow;
         pub struct HashMap<K, V>(Vec<(K, V)>);
         impl<K, V> HashMap<K, V> {
             pub fn new() -> Self { HashMap(Vec::new()) }
             pub fn len(&self) -> usize { 7 }
         }
         spec! { ensures: ret == 7 }
         pub fn of_ours() -> usize { HashMap::<u8, u8>::new().len() }
         #[derive(PartialEq, Eq, Hash)] pub struct Name(String);
         impl Borrow<str> for Name { fn borrow(&self) -> &str { panic!() } }
         pub fn borrowed_is_not_known(m: &std::collections::HashMap<Name, u8>) -> bool {
             m.contains_key(\"a\")
         }",
    );
}

/// What comes with a type does as it likes, and a proof says so.
#[test]
fn a_key_that_came_with_a_type_is_asked() {
    sorted(
        "use std::{collections::{HashMap, HashSet}, hash::{BuildHasher, Hash}};
         pub fn get<K: Hash + Eq>(m: &HashMap<K, u8>, k: &K) -> bool { m.contains_key(k) }
         pub fn put<K: Hash + Eq + Copy>(m: &mut HashSet<K>, k: K) -> bool { m.insert(k) }
         pub fn by<S: BuildHasher>(m: &HashMap<u8, u8, S>, k: u8) -> bool { m.contains_key(&k) }
         pub fn get_is_not_known<K: Hash + Eq>(m: &HashMap<K, u8>, k: &K) {
             assert!(m.contains_key(k));
         }",
    );
}
