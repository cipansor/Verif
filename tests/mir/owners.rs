//! Random programs that give boxes to functions of the library, in closures and in iterators
//! too, and then look at where one of them was, against the machine that runs them.
//!
//! Who drops what, and when, is what the documentation says in passing or not at all. So it is
//! asked of the machine: the allocator of the programs writes over what is freed and gives it to
//! nobody else, and so a box that is gone can be told by what is there.
//!
//! `VERIF_RANDOM_SEED` and `VERIF_RANDOM_CASES` sweep further than the suite does.

use crate::support::{Dice, agrees, compile_and_run, rustc, sweep};

/// What is there after a box was freed. No program makes this number.
const GONE: u8 = 255;

/// The allocator, and how the programs look at where a box was when they run.
const RUN: &str = "#![allow(unused, dropping_references, forgetting_copy_types)]
use std::alloc::{GlobalAlloc, Layout, System};
struct Marks;
unsafe impl GlobalAlloc for Marks {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 { unsafe { System.alloc(l) } }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) { unsafe { p.write_bytes(255, l.size()) } }
}
#[global_allocator]
static MARKS: Marks = Marks;
fn look(p: *const u8) -> u8 { unsafe { p.read_volatile() } }
";
const CHECK: &str = "#![allow(unused)]\nfn look(p: *const u8) -> u8 { unsafe { *p } }\n";

/// The numbers that the boxes are given, and the options. Nothing in a program tells more of
/// them apart than whether they are above three.
const BOXES: [u8; 2] = [0, 4];
const OPTIONS: [&str; 3] = ["None", "Some(0)", "Some(5)"];

/// The boxes that a program has not given away yet.
struct Left(Vec<&'static str>);

impl Left {
    fn take(&mut self, dice: &mut Dice) -> Option<&'static str> {
        match self.0.len() {
            0 => None,
            n => Some(self.0.remove(dice.roll(n))),
        }
    }
}

/// Something of type `Box<u8>`.
fn boxed(dice: &mut Dice, left: &mut Left, deep: usize) -> String {
    let new = format!("Box::new({})", dice.pick(&["1", "6"]));
    match dice.roll(if deep < 3 { 9 } else { 5 }) {
        0..=4 => left.take(dice).map_or(new, String::from),
        5 => {
            let (o, or) = (option(dice, left, deep + 1), boxed(dice, left, deep + 1));
            format!("{o}.unwrap_or({or})")
        }
        6 => {
            let (o, or) = (option(dice, left, deep + 1), boxed(dice, left, deep + 1));
            format!("{o}.unwrap_or_else(|| {or})")
        }
        7 => {
            let (a, b) = (boxed(dice, left, deep + 1), boxed(dice, left, deep + 1));
            format!("[{a}, {b}].into_iter().{}.unwrap()", dice.pick(&["next()", "last()"]))
        }
        _ => {
            let (a, b) = (boxed(dice, left, deep + 1), boxed(dice, left, deep + 1));
            format!("std::mem::replace(&mut {{ {a} }}, {b})")
        }
    }
}

/// Something of type `Option<Box<u8>>`.
fn option(dice: &mut Dice, left: &mut Left, deep: usize) -> String {
    if deep > 3 || dice.roll(4) == 0 {
        return format!("Some({})", boxed(dice, left, deep + 1));
    }
    let o = |dice: &mut Dice, left: &mut Left| option(dice, left, deep + 1);
    match dice.roll(17) {
        0 => format!("{}.filter(|v| **v > 3)", o(dice, left)),
        1 | 2 => {
            let (a, b) = (o(dice, left), o(dice, left));
            format!("{a}.{}({b})", dice.pick(&["or", "and", "xor"]))
        }
        3 => format!("x.map(|_| {})", boxed(dice, left, deep + 1)),
        4 => format!("x.and_then(|_| {})", o(dice, left)),
        5 => {
            let (a, b) = (o(dice, left), o(dice, left));
            format!("{a}.or_else(|| {b})")
        }
        6 => format!("k.then(|| {})", boxed(dice, left, deep + 1)),
        7 => {
            let how = dice.pick(&["|v| v", "|v| Box::new(*v ^ 1)", "|mut v| { *v ^= 2; v }"]);
            format!("{}.map({how})", o(dice, left))
        }
        8 => {
            let (a, b) = (o(dice, left), boxed(dice, left, deep + 1));
            format!("{a}.map(|_| {b})")
        }
        9 => {
            let (a, b) = (o(dice, left), o(dice, left));
            format!("{a}.zip({b}).map(|t| t.{})", dice.roll(2))
        }
        10 => format!("x.ok_or({}).err()", boxed(dice, left, deep + 1)),
        11 => format!("x.map_or({}, |_| None)", o(dice, left)),
        12 => format!("{}.inspect(|v| {{ let _ = **v; }})", o(dice, left)),
        13 => format!("{}.take_if(|v| **v > 3)", o(dice, left)),
        14 => format!("Some({}).flatten()", o(dice, left)),
        15 => format!("{}.ok_or(7u8).ok()", o(dice, left)),
        _ => format!("{}.into_iter().find(|v| **v > 3)", o(dice, left)),
    }
}

/// Something that owns nothing. A closure in it takes a box, where there is one.
fn number(dice: &mut Dice, left: &mut Left) -> String {
    let what = dice.roll(20);
    if let (0..=13, Some(b)) = (what, left.take(dice)) {
        return match what {
            0 => format!("x.map(move |v| v ^ *{b})"),
            1 => format!("x.is_some_and(move |v| v > *{b})"),
            2 => format!("x.map_or_else(move || *{b}, |v| v)"),
            3 => format!("x.unwrap_or_else(move || *{b})"),
            4 => format!("s.iter().any(move |v| *v == *{b})"),
            5 => format!("s.iter().map(move |v| *v ^ *{b}).max()"),
            6 => format!("s.iter().position(move |v| *v > *{b})"),
            7 => format!("s.iter().fold(0, move |a, v| a ^ *v ^ *{b})"),
            8 => format!("s.partition_point(move |v| *v < *{b})"),
            9 => format!("s.map(move |v| v ^ *{b})"),
            10 => format!("s.iter().filter(move |v| **v > *{b}).count()"),
            11 => format!("s.iter().for_each(move |v| {{ let _ = *v ^ *{b}; }})"),
            12 => format!("x.map(|v| {{ drop({b}); v }})"),
            _ => format!("s.iter().map(move |v| *v ^ *{b}).rev()"),
        };
    }
    let o = option(dice, left, 1);
    match dice.roll(6) {
        0 => format!("{o}.map(|v| *v)"),
        1 => format!("{o}.is_some_and(|v| *v > 3)"),
        2 => format!("{o}.map_or(1, |v| *v)"),
        3 => format!("{o}.is_none_or(|v| *v > 3)"),
        4 => format!("{o}.into_iter().count()"),
        _ => format!("{o}.is_none()"),
    }
}

fn statement(dice: &mut Dice, left: &mut Left, at: usize, deep: usize) -> String {
    match dice.roll(if deep < 2 { 24 } else { 21 }) {
        0..=3 => format!("let _ = {};", number(dice, left)),
        4 | 5 => format!("let n{at} = {};", number(dice, left)),
        6 | 7 => format!("let o{at} = {};", option(dice, left, 0)),
        8 => format!("drop({});", option(dice, left, 0)),
        9 => format!("o = {};", option(dice, left, 0)),
        10 => format!("o.insert({});", boxed(dice, left, 1)),
        11 => format!("o.get_or_insert({});", boxed(dice, left, 1)),
        12 => format!("o.get_or_insert_with(|| {});", boxed(dice, left, 1)),
        13 => format!("o.replace({});", boxed(dice, left, 1)),
        14 => dice.pick(&["o.take();", "o.take_if(|v| **v > 3);", "o.as_mut();"]).to_string(),
        15 => "x.map(|v| { o = None; v });".to_string(),
        16 => format!("w.push({});", boxed(dice, left, 1)),
        17 => format!("w.insert(0, {});", boxed(dice, left, 1)),
        18 => dice.pick(&["w.pop();", "w.clear();", "w.truncate(1);", "w.drain(..);"]).to_string(),
        19 => dice.pick(&["w.retain(|v| **v > 3);", "w.reverse();"]).to_string(),
        20 => "if let Some(v) = &mut o { **v ^= 8; }".to_string(),
        n => {
            let on = dice.pick(&["k", "x.is_some()"]);
            let yes = statement(dice, left, at + 10, deep + 1);
            let no = statement(dice, left, at + 20, deep + 1);
            match n {
                21 => format!("if {on} {{ {yes} }}"),
                _ => format!("if {on} {{ {yes} }} else {{ {no} }}"),
            }
        }
    }
}

struct Program(String);

impl Program {
    fn new(dice: &mut Dice) -> Program {
        let mut left = Left(vec!["b", "c"]);
        let all = (0..1 + dice.roll(4)).map(|i| statement(dice, &mut left, i, 0));
        Program(all.collect::<Vec<_>>().join("\n    "))
    }

    fn text(&self, name: &str, contract: &str) -> String {
        format!(
            "{contract}pub fn {name}(b: Box<u8>, c: Box<u8>, mut x: Option<u8>, k: bool) -> u8 {{\n    \
             let p: *const u8 = &*b;\n    let s = [1u8, 5];\n    \
             let mut o: Option<Box<u8>> = None;\n    let mut w: Vec<Box<u8>> = Vec::new();\n    \
             {}\n    look(p)\n}}\n",
            self.0
        )
    }
}

/// Every input, as arguments and as a precondition.
fn inputs() -> Vec<(String, String)> {
    let mut all = Vec::new();
    for b in BOXES {
        for c in BOXES {
            for x in OPTIONS {
                for k in [false, true] {
                    all.push((
                        format!("Box::new({b}), Box::new({c}), {x}, {k}"),
                        format!("*b == {b} && *c == {c} && x == {x} && k == {k}"),
                    ));
                }
            }
        }
    }
    all
}

#[test]
fn random_owners_are_freed_when_the_machine_frees_them() {
    let Some(rustc) = rustc() else {
        eprintln!("skipped: no compiler");
        return;
    };
    let (seed, cases, mut dice) = sweep(60);
    let programs: Vec<Program> = (0..cases).map(|_| Program::new(&mut dice)).collect();
    let dir = std::env::temp_dir().join(format!("verif-owners-{}-{seed}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let run = programs.iter().enumerate().map(|(i, p)| p.text(&format!("f{i}"), ""));
    let inputs = inputs();
    let rows = compile_and_run(&rustc, &dir, RUN, &run.collect::<Vec<_>>(), |i| {
        inputs.iter().map(|(of, _)| format!("print!(\"{{}} \", f{i}({of}));\n")).collect()
    });
    println!("{} of {} compile", rows.len(), programs.len());
    assert!(rows.len() * 2 > programs.len(), "{} of {} compile", rows.len(), programs.len());

    let (mut text, mut wanted) = (CHECK.to_string(), Vec::new());
    for (&i, row) in &rows {
        let gave: Vec<u8> = row.split_whitespace().map(|n| n.parse().unwrap()).collect();
        let any = "/// requires: *b == 0 || *b == 4\n/// requires: *c == 0 || *c == 4\n\
                   /// requires: x == None || x == Some(0) || x == Some(5)\n/// ensures: true\n";
        text += &programs[i].text(&format!("all{i}"), any);
        wanted.push((format!("all{i}"), i, !gave.contains(&GONE)));
        // One input, of those where it is gone if there is one.
        let gone: Vec<usize> = (0..gave.len()).filter(|j| gave[*j] == GONE).collect();
        let at = match gone.len() {
            0 => dice.roll(gave.len()),
            n => gone[dice.roll(n)],
        };
        let is = format!("/// requires: {}\n", inputs[at].1);
        let is_there = gave[at] != GONE;
        let says = if is_there { format!("ret == {}", gave[at]) } else { "true".into() };
        text += &programs[i].text(&format!("one{i}"), &format!("{is}/// ensures: {says}\n"));
        wanted.push((format!("one{i}"), i, is_there));
        if is_there {
            let wrong = format!("{is}/// ensures: ret == {}\n", gave[at] ^ 1);
            text += &programs[i].text(&format!("wrong{i}"), &wrong);
            wanted.push((format!("wrong{i}"), i, false));
        }
    }
    agrees(&dir, &text, &wanted, |i| programs[i].text(&format!("f{i}"), ""));
}
