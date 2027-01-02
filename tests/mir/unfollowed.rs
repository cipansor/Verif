//! Functions of the library that are known to come back, and of which what they give is not followed.
//! It can be any value of the type, and so a proof holds for each, and nothing is refuted by one.

use crate::support::{minor_of, rustc};
use crate::tables::sorted;

/// A number that the system gives, and the address of something, which others can have later.
#[test]
fn what_nobody_knows() {
    sorted(
        r#"
use std::cell::Cell;
use std::path::Path;
use std::rc::Rc;
use std::sync::Arc;
pub fn workers(most: usize) -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get()).min(most)
}
/// ensures: ret > 0
pub fn some_workers() -> usize { std::thread::available_parallelism().map_or(1, |n| n.get()) }
/// ensures: ret < 1000
pub fn few_workers_is_not_known() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get())
}
pub fn sure_is_not_known() -> usize { std::thread::available_parallelism().unwrap().get() }
pub fn file(p: &Path) -> Option<usize> { std::fs::read(p).ok().map(|bytes| bytes.len()) }
pub fn file_is_not_known(p: &str) -> Vec<u8> { std::fs::read(p).unwrap() }
pub fn key(a: &Arc<Vec<u8>>) -> usize { Arc::as_ptr(a) as usize }
pub fn same_is_not_known(a: &Arc<u8>) { assert!(Arc::as_ptr(a) != Arc::as_ptr(&a.clone())); }
pub fn again_is_not_known() {
    let a = Arc::new(1u32);
    let was = Arc::as_ptr(&a) as usize;
    drop(a);
    assert!(Arc::as_ptr(&Arc::new(2u32)) as usize != was);
}
pub fn two_is_not_known(a: &Rc<u8>, b: &Rc<u8>) { assert!(Rc::as_ptr(a) != Rc::as_ptr(b)); }
pub fn freed_is_not_known(x: u32) -> u32 {
    let a = Rc::new(x);
    let p = Rc::as_ptr(&a);
    drop(a);
    unsafe { *p }
}
pub fn read_is_not_known(c: &Rc<Cell<u32>>) {
    c.set(7);
    assert!(unsafe { (*Rc::as_ptr(c)).get() } == 8);
}
"#,
    );
}

/// The arrays that a slice is made of: how many there are is known, and not what is in them.
#[test]
fn the_arrays_in_a_slice() {
    // They came with 1.88.
    if rustc().is_none_or(|rustc| minor_of(&rustc) < 88) {
        return;
    }
    sorted(
        r#"
/// ensures: ret == (s.len() / 8, s.len() % 8)
pub fn count(s: &[u8]) -> (usize, usize) {
    let (all, rest) = s.as_chunks::<8>();
    (all.len(), rest.len())
}
/// ensures: ret == s.len() / 8 + 1
pub fn count_is_not_known(s: &[u8]) -> usize { s.as_chunks::<8>().0.len() }
pub fn each(s: &[u8]) -> u64 {
    let (all, rest) = s.as_chunks::<8>();
    let mut sum = rest.iter().fold(0u64, |n, b| n ^ u64::from(*b));
    for one in all { sum ^= u64::from_le_bytes(*one); }
    sum
}
pub fn first(s: &[u64]) -> u64 { s.as_chunks::<2>().0.first().map_or(0, |[a, b]| a ^ b) }
pub fn first_is_not_known(s: &[u64]) -> u64 { s.as_chunks::<2>().0[0][1] }
pub fn what_is_not_known(s: &[u8; 4]) { assert!(s.as_chunks::<2>().0[0][0] != s[0]); }
pub fn written(s: &mut [u8; 4]) { for one in s.as_chunks_mut::<2>().0 { one[1] = 3; } }
pub fn written_is_not_known(s: &mut [u8; 4]) {
    s.as_chunks_mut::<2>().0[0][0] = 3;
    assert!(s[0] != 3);
}
pub fn kept_is_not_known(s: &mut [u8; 4]) {
    let was = s[0];
    s.as_chunks_mut::<2>().0[0][0] = 3;
    assert!(s[0] == was);
}
pub fn stale_is_not_known(s: &mut [u8; 4]) {
    let p = s.as_chunks::<2>().0.as_ptr();
    let a = unsafe { (*p)[0] };
    s[0] ^= 1;
    assert!(unsafe { (*p)[0] } == a);
}
"#,
    );
}

/// What a lock or a `OnceLock` has in it is for others to say. Who has it alone can take it out.
#[test]
fn what_is_kept_for_others() {
    sorted(
        r#"
use std::{cell::Cell, collections::HashMap, rc::Rc, sync::{Arc, Mutex, OnceLock, RwLock}};
pub struct Loud(u8);
impl Drop for Loud { fn drop(&mut self) { assert!(self.0 != 5); } }
pub struct D(u8);
impl Default for D { fn default() -> Self { panic!() } }
pub fn new(x: u8) -> Mutex<u8> { Mutex::new(x) }
pub fn of_a_list() -> RwLock<Vec<u8>> { RwLock::default() }
pub fn once() -> OnceLock<String> { OnceLock::new() }
pub fn inner(m: &mut Mutex<Vec<u8>>) { if let Ok(v) = m.get_mut() { v.clear(); } }
pub fn inner_is_not_known(m: &mut Mutex<Vec<u8>>) { m.get_mut().unwrap().clear(); }
type Names = HashMap<u32, Arc<str>>;
pub fn names(m: &mut Mutex<Names>) { m.get_mut().unwrap_or_else(|e| e.into_inner()).clear(); }
pub fn names_is_not_known(m: &mut Mutex<Names>) { m.get_mut().unwrap().clear(); }
pub fn given_is_not_known(e: std::sync::PoisonError<&mut u8>) { assert!(*e.into_inner() == 1); }
pub fn given_one_is_not_known() {
    let mut x = 1;
    *std::sync::PoisonError::new(&mut x).into_inner() = 2;
    assert!(x == 1);
}
pub fn of_one_is_not_known(m: &mut Mutex<HashMap<u8, Rc<Cell<u8>>>>, c: &Rc<Cell<u8>>) {
    c.set(1);
    if let Some(v) = m.get_mut().ok().and_then(|m| m.get(&1)) { v.set(2); }
    assert!(c.get() == 1);
}
pub fn of_its_own_is_not_known() {
    let c = Rc::new(Cell::new(1));
    let mut m = Mutex::new(HashMap::new());
    if let Ok(m) = m.get_mut() { m.insert(1, c.clone()); }
    if let Some(v) = m.get_mut().ok().and_then(|m| m.get(&1)) { v.set(2); }
    assert!(c.get() == 1);
}
pub fn counted_is_not_known(c: Rc<u8>) {
    let mut m = Mutex::new(HashMap::new());
    if let Ok(m) = m.get_mut() { m.insert(1, c.clone()); }
    let n = Rc::strong_count(&c);
    if let Ok(m) = m.get_mut() { m.clear(); }
    assert!(Rc::strong_count(&c) == n);
}
pub fn what_was_put_is_not_known() { assert!(Mutex::new(5u8).into_inner().unwrap() != 5); }
pub fn read(m: &OnceLock<u8>) -> u8 { m.get().copied().unwrap_or(0) }
pub fn read_is_not_known(m: &OnceLock<u8>) -> u8 { *m.get().unwrap() }
pub fn replaced(m: &mut OnceLock<String>) { *m = OnceLock::new(); }
pub fn locked_is_not_known(m: &Mutex<u8>) -> bool { m.lock().is_ok() }
pub fn filled_is_not_known(m: &OnceLock<u8>) -> bool { m.set(1).is_ok() }
pub fn dropped_is_not_known(x: u8) { drop(Mutex::new(Loud(x))); }
pub fn dropped_once_is_not_known(m: OnceLock<Loud>) { drop(m); }
pub fn made_cannot_prove_this() -> Mutex<D> { Mutex::default() }
pub fn made_later() -> OnceLock<D> { OnceLock::default() }
"#,
    );
}

/// What a lock lent is not there any more when the lock is gone, and others can write to it.
#[test]
fn what_a_lock_lent_ends_with_it() {
    sorted(
        r#"
use std::sync::Mutex;
pub fn stale_is_not_known(m: Mutex<u8>) -> u8 {
    let mut m = m;
    let r = m.get_mut().unwrap_or_else(|e| e.into_inner());
    let r: &'static mut u8 = unsafe { std::mem::transmute(r) };
    drop(m);
    *r
}
pub fn two_is_not_known(mut m: Mutex<u8>) {
    let r = m.get_mut().unwrap_or_else(|e| e.into_inner());
    let r: &'static mut u8 = unsafe { std::mem::transmute(r) };
    *r = 1;
    *m.get_mut().unwrap_or_else(|e| e.into_inner()) = 2;
    assert!(*r == 1);
}
"#,
    );
}

/// A file, of which nothing is known but that the system has it. What is read from one is written
/// over what was there.
#[test]
fn what_is_in_a_file() {
    sorted(
        r#"
use std::fs::File;
use std::io::{self, Read, Seek, Write};
use std::path::Path;
pub fn puts(f: &mut File, b: &[u8]) -> io::Result<()> { f.write_all(b)?; f.flush() }
pub fn puts_is_not_known(f: &mut File, b: &[u8]) { f.write_all(b).unwrap() }
pub fn keeps(f: &mut File, b: &mut Vec<u8>) -> io::Result<()> {
    let n = b.len();
    let done = f.write_all(b);
    assert!(b.len() == n);
    b.clear();
    done
}
pub fn reads(f: &mut File) -> io::Result<u8> {
    let mut b = [7; 4];
    f.read(&mut b)?;
    Ok(b[3])
}
pub fn reads_is_not_known(f: &mut File) -> io::Result<()> {
    let mut b = [7; 4];
    f.read(&mut b)?;
    assert!(b[0] == 7);
    Ok(())
}
pub fn reads_all_is_not_known(f: &mut File) -> io::Result<()> {
    let mut b = [7; 4];
    f.read_exact(&mut b)?;
    assert!(b[3] == 7);
    Ok(())
}
pub fn how_many_is_not_known(f: &mut File) -> io::Result<u8> {
    let mut b = [7; 4];
    let n = f.read(&mut b)?;
    Ok(b[n - 1])
}
pub fn opens(p: &Path) -> io::Result<u64> {
    let mut f = File::create(p)?;
    f.rewind()?;
    f.set_len(8)?;
    f.stream_position()
}
pub fn opens_is_not_known(p: &str) -> File { File::open(p).unwrap() }
pub struct Own;
impl Write for Own {
    fn write(&mut self, _: &[u8]) -> io::Result<usize> { Ok(9) }
    fn flush(&mut self) -> io::Result<()> { Ok(()) }
}
pub fn of_our_own_cannot_prove_this(o: &mut Own) { assert!(o.write(&[]).is_ok_and(|n| n < 9)); }
pub struct Name<'a>(&'a Path);
impl AsRef<Path> for Name<'_> { fn as_ref(&self) -> &Path { self.0 } }
pub fn a_name_of_our_own_is_not_known(n: Name<'_>) -> io::Result<File> { File::open(n) }
"#,
    );
}
