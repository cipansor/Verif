//! Making symbolic values, reading parts of them, and merging two of them.

use crate::mir::exec::agree::Learnt;
use crate::mir::exec::cells::{Alike, Home, Kept, Shared, Tally};
use crate::mir::exec::copies::{Element, Owners};
use crate::mir::exec::destructor::is_function;
use crate::mir::exec::float::{self, Float};
use crate::mir::exec::invariant::Promise;
use crate::mir::exec::layout::{EnumDef, Layouts, Shape, VariantDef, ty_label};
use crate::mir::exec::lent::Lender;
use crate::mir::exec::loose::Source;
use crate::mir::exec::parted::{Parts, origin_of};
use crate::mir::exec::pointer::Near;
use crate::mir::exec::pure::{Asked, Code};
use crate::mir::exec::quantifier::Quantifiers;
use crate::mir::exec::sight::Sight;
use crate::mir::exec::sizes::LaidOut;
use crate::mir::exec::span::Keeps;
use crate::mir::exec::sums::Sums;
use crate::mir::exec::text::{Byte, is_char};
use crate::mir::exec::value::{
    Among, Chars, Contents, Cursor, Elements, EnumValue, Index, Iter, Lazy, Loc, Maker, Owner,
    Pieces, Place, Rest, Seq, Sink, Slot, Step, Target, Text, Value, Written, constant,
};
use crate::mir::link::Linked;
use crate::mir::parse::path::{std_path, type_args, type_head};
use crate::mir::parse::{Int, Len, Real, Ty, USIZE_WIDTH};
use crate::smt::{self, Cex, Pred, Var, Verdict};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// How far into a type the arrays of it are looked for.
const MAX_TYPE_DEPTH: u32 = 8;
/// How many `Rc`s there can be of one: to count up to 2^62 takes longer than any program runs.
const COUNT_WIDTH: u8 = 62;
/// The longest array whose elements a symbolic subscript is compared against one by
/// one. A longer one still answers, but as an element nothing else is known about.
const MAX_CHAIN: u64 = 16;
/// How many elements at places that are known are looked up as in a table.
const LEAST_TABLE: usize = 8;
/// To how many places a pointer is followed that is one of several.
const MAX_PLACES: usize = 32;

/// Everything the symbolic inputs of one run share.
///
/// Two paths that read one input must see one value, so what an input turned out to
/// be is recorded here and not in either path's memory.
pub(crate) struct Symbols<'a> {
    pub(crate) layouts: Layouts<'a>,
    /// The elements read so far from each origin.
    elements: RefCell<Vec<Origin>>,
    /// The numbers that say where an element was before a sort.
    before: RefCell<BTreeSet<u32>>,
    /// What each [`Slot::Outside`] held at entry.
    outside: RefCell<Vec<Value>>,
    /// The cells, by the number of the [`Slot::Cell`] that what they have is in.
    pub(super) cells: RefCell<Vec<Kept>>,
    /// Which of them may be one.
    pub(super) alike: RefCell<Vec<Alike>>,
    /// Whether something is asked that has to stay as it is behind a `&`, as an invariant has.
    pub(crate) stays: Cell<bool>,
    /// How many `&` there are behind which there can be one.
    pub(super) homes: Cell<u32>,
    /// Those of them that code was shown which nobody here has. `None` where it can be any.
    pub(super) given_out: RefCell<Option<BTreeSet<Slot>>>,
    /// What the program asked of the processor, and whether it is there. It is the same each time.
    pub(super) detected: RefCell<BTreeMap<String, Pred>>,
    /// The inputs that are one of two others.
    eithers: RefCell<Vec<Lazy>>,
    /// What was in a box when it was made to be somewhere, by the number of the place.
    born: RefCell<BTreeMap<u32, Value>>,
    /// What owns something in values of each type that was asked about.
    pub(super) owners: RefCell<BTreeMap<String, Rc<Owners>>>,
    /// Whether nobody can tell of some values whether they are there still.
    pub(super) doubts: Cell<bool>,
    /// What an invariant says is written, with when it does, while somebody asks for that.
    pub(super) claimed: RefCell<Option<Vec<(Value, Pred)>>>,
    /// Variable index to the source expression it stands for.
    names: RefCell<BTreeMap<u32, (String, Show)>>,
    /// Facts true of every input that the current step relied on: a tag is one of
    /// the enum's variants, one index has one element. The path takes them up.
    facts: RefCell<Vec<Pred>>,
    /// The facts that some path took up since there is something that was made up.
    true_of_guesses: RefCell<Vec<Pred>>,
    /// Variables the precondition fixes to a constant.
    pins: RefCell<BTreeMap<u32, u128>>,
    /// Set once inputs may no longer be named after a declared argument.
    next_named: Cell<u32>,
    /// The variables that are part of an element of an input, with the part.
    pub(super) placed: RefCell<BTreeMap<u32, Placed>>,
    /// What was said of two elements because an input had it wrong.
    pub(super) learnt: RefCell<Learnt>,
    /// Whether it was left to the inputs to tell which of them have to be equal.
    pub(super) put_off: Cell<bool>,
    /// Whether what holds for every number is just asked for one of them.
    pub(super) is_asking: Cell<bool>,
    /// Those of them that are bytes of a text.
    pub(super) bytes: RefCell<BTreeMap<u32, Byte>>,
    /// Whether what is read is only near something that is read for itself.
    pub(super) aside: Cell<bool>,
    /// The places of those whose indices are all numbers.
    numbered: RefCell<BTreeSet<(Rc<str>, Vec<u64>)>>,
    /// Whether two of them can be the same part of the same element.
    pub(super) can_meet: Cell<bool>,
    pub(super) quantifiers: RefCell<Quantifiers>,
    pub(super) sums: RefCell<Sums>,
    /// What was found out about the parts of a question that have nothing to do with each other.
    pub(super) parted: RefCell<Parts>,
    /// How many calls were numbered. The function being verified is 0.
    calls: Cell<u32>,
    /// How deep the values are that are being compared, and how many pairs there were.
    pub(super) compared: Cell<(u32, u32)>,
    /// What a contract that calls a function of the crate runs, and whether the build has
    /// its overflow checks on.
    pub(crate) code: Option<(&'a Linked<'a>, bool)>,
    pub(super) answers: RefCell<Vec<Asked<'a>>>,
    /// Those of them that are being run, each to know what the one before it gives.
    pub(super) being_asked: RefCell<Vec<Code<'a>>>,
    /// The lengths that are inputs.
    pub(super) lengths: RefCell<Vec<Var>>,
    /// The lengths that nothing bounds: those of what may take no space.
    pub(super) unbounded: RefCell<BTreeSet<u32>>,
    /// The addresses of values of the type that the pointer to them has, by variable.
    pub(super) aligned: RefCell<BTreeSet<u32>>,
    /// The addresses of values of a type whose alignment is not known here.
    pub(super) unaligned: RefCell<BTreeMap<u32, Var>>,
    /// The same addresses as those of pointers that were cast, each a variable of its own.
    pub(super) recast: RefCell<BTreeMap<u32, Var>>,
    /// How many values of each type fit into one allocation, where its size is not known.
    fitting: RefCell<BTreeMap<String, Var>>,
    /// The size and the alignment of each type that Rust does not fix them of.
    pub(super) sizes: RefCell<BTreeMap<String, (Var, Var)>>,
    /// The variables that are the size or the alignment of a type which rustc lays out as it
    /// likes, with the type and how it does that now. No input chooses them.
    pub(super) laid_out: RefCell<BTreeMap<u32, LaidOut>>,
    /// The type and const parameters of the function that is verified.
    pub(crate) type_params: BTreeSet<String>,
    /// Those of them that are `Copy`.
    pub(super) copied: BTreeSet<String>,
    /// The types of what each closure that was made here took with it, by its own. `None` where
    /// two that are made at one place differ in them.
    pub(super) captured: RefCell<BTreeMap<String, Option<Vec<Ty>>>>,
    /// The types of the values that a `&dyn Tr` was made of, by where they are. `None` where one
    /// place was taken for two of them.
    pub(super) behind: RefCell<Vec<(Target, Option<Ty>)>>,
    /// What the const parameters are that an array can be as long as.
    pub(crate) counts: RefCell<BTreeMap<String, Var>>,
    /// Whether it matters which buffer the elements of a `Vec` are in.
    pub(crate) minds_buffers: bool,
    /// Whether there can be a reference of which the compiler does not see how long it lives.
    pub(crate) lets_loose: bool,
    /// Whether code that came from elsewhere can keep a reference that it is given.
    pub(crate) lets_keep: bool,
    /// Whether a value of which nothing is known can have one that leads to nothing any more.
    pub(crate) loosened: Cell<bool>,
    /// The places that a reference can lead to which a loop or a call left.
    pub(super) sources: RefCell<Vec<Source>>,
    /// Where what is in a place on the heap was before it got that place.
    pub(super) was_in: RefCell<BTreeMap<Slot, Slot>>,
    /// The number of those that one leads to which is made now.
    pub(super) source: Cell<Option<u32>>,
    /// The same for each place that stands for one of them.
    pub(super) led_from: RefCell<BTreeMap<Slot, u32>>,
    /// How many places on the heap have a name.
    pub(super) heaps: Cell<u32>,
    /// Whether `unsafe` code made a copy of something that owns.
    pub(super) has_copied: Cell<bool>,
    /// Which elements of inputs have what has a name.
    pub(super) elements_named: RefCell<BTreeMap<Slot, Vec<Element>>>,
    /// Whether something was taken out of a `Vec` with `drain`.
    pub(super) drains: Cell<bool>,
    /// The number that each address is which nothing is at.
    pub(super) nowheres: RefCell<Vec<Var>>,
    /// How places are looked at as another type.
    pub(super) sights: RefCell<Vec<Rc<Sight>>>,
    /// The number that the address of each place is, and which life of the place that is.
    pub(super) bases: RefCell<Vec<(Loc, u32, Var)>>,
    /// Those of them of which it is not known how far they are from others in the same memory.
    pub(super) adrift: RefCell<BTreeSet<u32>>,
    pub(super) near: RefCell<Vec<Near>>,
    /// Those that the program compares or has as numbers. rustc asks more of an address, but
    /// nothing that depends on where another one is.
    pub(super) told: RefCell<BTreeSet<u32>>,
    /// The places whose addresses the program has as numbers.
    pub(super) shown: RefCell<Vec<(Loc, u32)>>,
    /// The variables that a raw pointer was made to.
    pub(super) exposed: RefCell<BTreeSet<Slot>>,
    /// The places of which `unsafe` code can say that a reference to them lives as long as it
    /// likes.
    pub(super) let_loose: RefCell<BTreeSet<Slot>>,
    /// Those that a reference was made to, where one can live for longer than the variable.
    pub(super) borrowed: RefCell<BTreeSet<Slot>>,
    /// The places that are no other one: what a `&mut` that was given points at, and what a
    /// value owns that nothing else does.
    pub(super) alone: RefCell<BTreeSet<Slot>>,
    /// Those that a reference from an earlier round of a loop or from a callee leads to. Each can
    /// be any other place, a variable as well.
    pub(super) anywhere: RefCell<BTreeSet<Slot>>,
    /// The places that the `&mut`s of each loop were made of.
    pub(super) lenders: RefCell<Vec<Vec<Lender>>>,
    /// Where such a `&mut` leads after some rounds, by the loop.
    pub(super) lent_at: RefCell<BTreeMap<Slot, u32>>,
    /// The places of the raw pointers that the function was given and that a clause says
    /// something of.
    pub(super) given: RefCell<BTreeSet<Slot>>,
    /// What the addresses of raw pointers are made of that come from outside, and of which
    /// nothing says where they lead.
    pub(super) unsaid: RefCell<BTreeSet<u32>>,
    /// The variables that say which variant a value is of an enum that is not known here.
    pub(super) tags: RefCell<BTreeSet<u32>>,
    /// What is not known here, by the variable that stands for it, and which of these the last
    /// question hung on.
    made_up: RefCell<BTreeMap<u32, LeftOpen>>,
    pub(super) hung_on: RefCell<Option<String>>,
    /// Which part of an element the reference is that leads to a place.
    pub(super) spots: RefCell<BTreeMap<Slot, Place>>,
    /// The places that others may read as well, so that nobody may write there.
    pub(super) frozen: RefCell<BTreeSet<Slot>>,
    /// Where an `Rc` or an `Arc` has what it is of. That is freed with the last one.
    counted: RefCell<BTreeSet<Slot>>,
    /// The cells that say how many there are of one, and whether that was asked.
    pub(super) tallies: RefCell<BTreeMap<Slot, Tally>>,
    /// Where one is that was not made here, by the [`Home`] of all that is in it.
    pub(super) shared: RefCell<BTreeMap<Home, Shared>>,
    /// Whether something was written to one of these.
    pub(super) thawed: Cell<bool>,
    /// The places of values that a pointer to a `MaybeUninit` was made to.
    pub(super) lent_open: RefCell<BTreeSet<Slot>>,
    /// Whether something that need not have been written was put in one of these.
    pub(super) left_empty: Cell<bool>,
    /// Which NaN an operation gave, for each that gave any, once something asks. The first two
    /// are `f32::NAN` and `f64::NAN`.
    pub(super) nans: RefCell<Vec<Option<Var>>>,
    /// Who made what the function is given.
    pub(crate) caller: Maker,
    /// The structs whose invariant the function says that it breaks, by their paths.
    pub(crate) breaks: BTreeSet<String>,
    /// The invariant of each struct that was asked for, by its type.
    pub(super) promises: RefCell<BTreeMap<String, Result<Rc<Promise>, String>>>,
    /// What was taken to be true of an input, by the struct whose invariant it is: of the first
    /// value of each.
    pub(super) relied: RefCell<BTreeMap<String, Pred>>,
    /// How many invariants are being read, one for the other.
    pub(super) nested: Cell<u32>,
    /// Whether there was an input whose invariant was left out.
    pub(super) not_relied: Cell<bool>,
    /// The first variable that was made after something was made up that a trait may promise
    /// more of.
    guessed_from: Cell<Option<u32>>,
    /// Why an invariant could not be used.
    pub(super) trouble: RefCell<Option<String>>,
}

/// A value that nobody here can know.
#[derive(Debug)]
struct LeftOpen {
    what: String,
    /// When it is what it would be if nobody else did anything, which they need not.
    quiet: Option<Pred>,
}

#[derive(Clone, Debug)]
struct Origin {
    elem: Ty,
    len: Var,
    /// Whether they are the bytes of a text, and so UTF-8.
    text: bool,
    label: Rc<str>,
    /// Which part of an element of another input it is.
    place: Option<Place>,
    by: Maker,
    read: Vec<(Index, Value)>,
    /// Those that each of them is one of.
    among: Option<Rc<Seq>>,
}

/// Which kind of sequence is to be made.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Kind {
    /// An array or a slice.
    Fixed,
    Vec,
    Str,
    String,
}

/// A variable that stands for part of an element.
#[derive(Clone, Debug)]
pub(crate) struct Placed {
    pub(crate) var: Var,
    pub(crate) place: Place,
}

/// What the number in a variable stands for.
#[derive(Clone, Debug)]
pub(crate) enum Show {
    Int(Int),
    Real(Real),
    Bool,
    Variant(Rc<EnumDef>),
}

/// In front of the name of an index, in the label of an element. A counterexample puts the
/// number there.
const NAMED: char = '\u{1}';

/// In front of a label of what a method gave that nobody here has, and whose trait may promise
/// something of it. A counterexample that is about one may be none.
pub(super) const GUESSED: char = '\u{2}';

/// The same, for one that is never shown: what fails does not hang on it.
pub(super) const NOT_SHOWN: &str = "\u{2}\u{2}";

pub(super) fn plain(label: &str) -> String {
    label.replace([NAMED, GUESSED], "")
}

/// How many inputs a counterexample shows.
const SHOWN: usize = 16;

impl<'a> Symbols<'a> {
    pub(crate) fn new(layouts: Layouts<'a>, first_free: u32) -> Symbols<'a> {
        let caller = if layouts.have_invariants() { Maker::CALLER } else { Maker::NOBODY };
        Symbols {
            layouts,
            elements: RefCell::default(),
            before: RefCell::default(),
            outside: RefCell::default(),
            cells: RefCell::default(),
            alike: RefCell::default(),
            stays: Cell::new(false),
            homes: Cell::new(0),
            given_out: RefCell::new(Some(BTreeSet::new())),
            detected: RefCell::default(),
            eithers: RefCell::default(),
            born: RefCell::default(),
            owners: RefCell::default(),
            doubts: Cell::new(false),
            claimed: RefCell::default(),
            names: RefCell::default(),
            facts: RefCell::default(),
            true_of_guesses: RefCell::default(),
            pins: RefCell::default(),
            next_named: Cell::new(first_free),
            placed: RefCell::default(),
            learnt: RefCell::default(),
            put_off: Cell::default(),
            is_asking: Cell::default(),
            bytes: RefCell::default(),
            aside: Cell::new(false),
            numbered: RefCell::default(),
            can_meet: Cell::new(false),
            quantifiers: RefCell::default(),
            sums: RefCell::default(),
            parted: RefCell::default(),
            calls: Cell::new(1),
            compared: Cell::default(),
            code: None,
            answers: RefCell::default(),
            being_asked: RefCell::default(),
            lengths: RefCell::default(),
            unbounded: RefCell::default(),
            fitting: RefCell::default(),
            sizes: RefCell::default(),
            laid_out: RefCell::default(),
            type_params: BTreeSet::new(),
            copied: BTreeSet::new(),
            captured: RefCell::default(),
            behind: RefCell::default(),
            counts: RefCell::default(),
            minds_buffers: false,
            lets_loose: false,
            lets_keep: false,
            loosened: Cell::new(false),
            sources: RefCell::default(),
            was_in: RefCell::default(),
            source: Cell::new(None),
            led_from: RefCell::default(),
            aligned: RefCell::default(),
            unaligned: RefCell::default(),
            recast: RefCell::default(),
            heaps: Cell::new(0),
            has_copied: Cell::new(false),
            elements_named: RefCell::default(),
            drains: Cell::new(false),
            nowheres: RefCell::default(),
            unsaid: RefCell::default(),
            tags: RefCell::default(),
            made_up: RefCell::default(),
            hung_on: RefCell::default(),
            sights: RefCell::default(),
            bases: RefCell::default(),
            adrift: RefCell::default(),
            near: RefCell::default(),
            told: RefCell::default(),
            shown: RefCell::default(),
            exposed: RefCell::default(),
            let_loose: RefCell::default(),
            borrowed: RefCell::default(),
            alone: RefCell::default(),
            anywhere: RefCell::default(),
            lenders: RefCell::default(),
            lent_at: RefCell::default(),
            given: RefCell::default(),
            spots: RefCell::default(),
            frozen: RefCell::default(),
            counted: RefCell::default(),
            tallies: RefCell::default(),
            shared: RefCell::default(),
            thawed: Cell::new(false),
            lent_open: RefCell::default(),
            left_empty: Cell::new(false),
            nans: RefCell::new(vec![None; 2]),
            caller,
            breaks: BTreeSet::new(),
            promises: RefCell::default(),
            relied: RefCell::default(),
            nested: Cell::new(0),
            not_relied: Cell::new(false),
            trouble: RefCell::default(),
            guessed_from: Cell::default(),
        }
    }

    /// A number for a call that no other call has.
    pub(crate) fn next_call(&self) -> u32 {
        self.calls.replace(self.calls.get() + 1)
    }

    /// How many calls have a number by now.
    pub(crate) fn calls_made(&self) -> u32 {
        self.calls.get()
    }

    pub(crate) fn assume(&self, fact: Pred) {
        self.facts.borrow_mut().push(fact);
    }

    /// What is known of the parts of the inputs that the current step read.
    pub(crate) fn known(&self) -> Pred {
        smt::all(&self.facts.borrow())
    }

    /// Whether something is true of every input, by the facts about the parts read so far.
    pub(crate) fn certain(&self, p: Pred) -> bool {
        if let Some(b) = smt::truth_of(p) {
            return b;
        }
        let known = self.known();
        let ask = |more| smt::prove_implies(smt::and(known, more), p);
        self.decide(smt::and(known, smt::not(p)), &ask, &|v| *v == Verdict::Valid) == Verdict::Valid
    }

    /// Say what an input is, which nothing has looked at yet.
    ///
    /// The facts belong to the value, so whoever reads it later needs them too; they are kept
    /// beside it and offered again on every read.
    pub(super) fn settle(&self, l: &Lazy, make: impl FnOnce() -> Value) {
        let outer = self.take_facts();
        let made = make();
        let facts = std::mem::replace(&mut *self.facts.borrow_mut(), outer);
        let _ = l.cell.set((made, facts));
    }

    /// The facts since the last time, which hold on every path.
    pub(crate) fn facts_for_a_path(&self) -> Vec<Pred> {
        let facts = self.take_facts();
        if self.guessed_from.get().is_some() {
            self.true_of_guesses.borrow_mut().extend(&facts);
        }
        facts
    }

    pub(crate) fn take_facts(&self) -> Vec<Pred> {
        std::mem::take(&mut self.facts.borrow_mut())
    }

    pub(crate) fn pin(&self, pins: &[(u32, u128)]) {
        self.pins.borrow_mut().extend(pins.iter().copied());
    }

    /// The input the last query found, as `x = -8, o is Some, o.Some = 9`.
    ///
    /// The addresses, positions and counts the executor made up are left out: nothing in
    /// the source has their value.
    ///
    /// With it, whether a condition is false for that input.
    pub(crate) fn input(&self, asked: Option<Pred>) -> (String, bool) {
        // Anything else the engine is asked takes the input away.
        let input: BTreeMap<u32, u128> =
            (0..self.next_named.get()).filter_map(|i| Some((i, smt::found(i)?))).collect();
        let fails = asked.and_then(|p| smt::evaluate_pred(p, |i| input.get(&i).copied()));
        let fails = fails == Some(false);
        let mut names = self.names.borrow().clone();
        let mut shown: Vec<String> = Vec::new();
        let of_no_use = self.in_no_character(&input);
        for (var, (label, _)) in &mut names {
            match self.found_label(*var, label, &input).filter(|_| !of_no_use.contains(var)) {
                Some(new) => *label = new,
                None => label.clear(),
            }
        }
        // What an enum would have as another one of its variants is not there.
        let mut not_there = Vec::new();
        for (var, (label, show)) in &names {
            let (Some(value), Show::Variant(def)) = (input.get(var), show) else { continue };
            let others = def.variants.iter().enumerate().filter(|(k, _)| *k as u128 != *value);
            not_there.extend(others.map(|(_, v)| format!("{label}.{}", v.name)));
        }
        let is_there = |label: &str| {
            let is_in = |of: &String| match label.strip_prefix(of.as_str()) {
                Some(rest) => !rest.starts_with(|c: char| c.is_alphanumeric() || c == '_'),
                None => false,
            };
            !not_there.iter().any(is_in)
        };
        let mut before = BTreeSet::new();
        for (var, (label, show)) in names.iter().filter(|(_, (label, _))| is_there(label)) {
            let Some(&value) = input.get(var) else { continue };
            // One element can have been read under several names for its index. Two results of
            // one function have one name.
            if label.is_empty() || !before.insert((label, value)) {
                continue;
            }
            shown.push(match show {
                Show::Int(Int::Char) => match char::from_u32(value as u32) {
                    Some(c) => format!("{label} = {c:?}"),
                    None => format!("{label} = {value}"),
                },
                Show::Int(int) if int.is_signed() => {
                    let unused = 128 - u32::from(int.width());
                    format!("{label} = {}", ((value << unused) as i128) >> unused)
                }
                Show::Int(_) => format!("{label} = {value}"),
                Show::Real(real) => format!("{label} = {}", float::shown(value, *real)),
                Show::Bool => format!("{label} = {}", value != 0),
                Show::Variant(def) => match def.variants.get(value as usize) {
                    Some(v) => format!("{label} is {}", v.name),
                    None => continue,
                },
            });
        }
        let more = shown.len().saturating_sub(SHOWN);
        shown.truncate(SHOWN);
        if more > 0 {
            shown.push(format!("and {more} more"));
        }
        let text = match shown.is_empty() {
            true => "for some input, whatever its value".into(),
            false => shown.join(", "),
        };
        (text, fails)
    }

    /// How the input the last query found calls a variable: with the number of each index
    /// in it. `None` for an element that this input does not have.
    fn found_label(&self, var: u32, label: &str, input: &BTreeMap<u32, u128>) -> Option<String> {
        if label.contains(NOT_SHOWN) {
            return None;
        }
        let placed = self.placed.borrow().get(&var).cloned();
        let Some(Placed { place, .. }) = placed else { return Some(plain(label)) };
        let number = |v: Var| smt::evaluate(v, |i| Some(input.get(&i).copied().unwrap_or(0)));
        let origin = place.shape.split('[').next().and_then(|o| o.parse::<usize>().ok());
        if let (Some(origin), Some(at)) = (origin, place.at.first()) {
            if number(at.word())? >= number(self.elements.borrow()[origin].len)? {
                return None;
            }
        }
        let mut symbolic = place.at.iter().filter_map(|at| match at {
            Index::At(_) => None,
            Index::Sym(v) => number(*v),
        });
        let mut parts = label.split(NAMED);
        let mut out = parts.next().unwrap_or("").to_string();
        for part in parts {
            out += &symbolic.next()?.to_string();
            out += part.find(']').map_or("", |i| &part[i..]);
        }
        Some(out.replace(GUESSED, ""))
    }

    /// The variables made so far, by the name a counterexample would give them.
    #[cfg(test)]
    pub(crate) fn names(&self) -> Vec<(u32, String)> {
        self.names.borrow().iter().map(|(v, (name, _))| (*v, plain(name))).collect()
    }

    /// Whether each number that a counterexample shows is what it is in this one.
    pub(crate) fn is_shown_the_same(&self, as_in: &Cex) -> Pred {
        let names = self.names.borrow();
        let shown = as_in.iter().filter(|(v, ..)| names.contains_key(v));
        let is_so = |(v, width, value)| smt::eq_const(smt::var_named(v, width), value);
        shown.map(is_so).fold(smt::truth(true), smt::and)
    }

    /// A new variable that no counterexample shows.
    pub(crate) fn hidden(&self, width: u8) -> Var {
        self.var(width, "", Show::Int(Int::U64))
    }

    /// A new variable, named for the report. One without a name is not shown.
    pub(crate) fn var(&self, width: u8, label: &str, show: Show) -> Var {
        let idx = self.next_named.get();
        self.next_named.set(idx + 1);
        // Past the engine's variable limit `smt::var` marks the query as one it
        // cannot answer; `var_named` would panic.
        let v = if (idx as usize) < smt::MAX_VARS {
            smt::var_named(idx, width)
        } else {
            smt::var(width)
        };
        if !label.is_empty() {
            self.names.borrow_mut().insert(smt::index(v), (label.to_string(), show));
        }
        v
    }

    /// An argument's own variable. Its index is the argument's local, so a report can
    /// be read beside the dump.
    pub(crate) fn argument(&self, local: u32, width: u8, label: &str, show: Show) -> Var {
        self.names.borrow_mut().insert(local, (label.to_string(), show));
        smt::var_named(local, width)
    }

    /// An arbitrary number of a type, held in `v`.
    pub(crate) fn word(&self, v: Var, int: Int) -> Value {
        if int == Int::Char {
            self.assume(is_char(v));
        }
        Value::Word(v, int)
    }

    /// The literal a pinned variable stands for, or the word itself.
    pub(crate) fn settled(&self, v: Var) -> Var {
        if !smt::is_var(v) {
            return v;
        }
        match self.pins.borrow().get(&smt::index(v)) {
            Some(k) => {
                let w = smt::bits(v);
                smt::word(k & smt::mask(w), w)
            }
            None => v,
        }
    }

    /// Storage outside every call, holding `value` at entry.
    pub(crate) fn outside(&self, value: Value) -> Slot {
        let mut outside = self.outside.borrow_mut();
        outside.push(value);
        Slot::Outside(outside.len() as u32 - 1)
    }

    /// How many of these there are.
    pub(super) fn places_given(&self) -> u32 {
        self.outside.borrow().len() as u32
    }

    /// The same, of what a reference leads to that `by` made.
    pub(super) fn lent_by(&self, by: Maker, value: Value) -> Slot {
        let slot = self.outside(value);
        if !by.alone {
            self.anywhere.borrow_mut().insert(slot);
        }
        if let Some(source) = by.source {
            self.led_from.borrow_mut().insert(slot, source);
        }
        slot
    }

    /// The same, where nobody may write.
    pub(crate) fn fixed(&self, value: Value) -> Slot {
        let slot = self.outside(value);
        self.frozen.borrow_mut().insert(slot);
        slot
    }

    pub(crate) fn at_entry(&self, slot: Slot) -> Option<Value> {
        match slot {
            Slot::Outside(n) => self.outside.borrow().get(n as usize).cloned(),
            Slot::Heap(n) => self.born.borrow().get(&n).cloned(),
            Slot::Cell(n) => self.cell_at_entry(n),
            Slot::Lent(_) => Some(Value::usize(smt::word(0, USIZE_WIDTH))),
            Slot::Local { .. } | Slot::Nowhere(_) | Slot::Steps => None,
        }
    }

    /// A box that is somewhere on the heap, on every path, until it is freed.
    pub(super) fn owned(&self, held: Value) -> Target {
        let slot = self.new_heap();
        if let Slot::Heap(n) = slot {
            self.born.borrow_mut().insert(n, held);
        }
        Target::At(Loc::slot(slot))
    }

    /// Whether a value of a type can own something on the heap. What a closure holds is not in
    /// its type, and neither is what stands behind a `dyn`.
    pub(crate) fn may_own(&self, ty: &Ty) -> bool {
        self.layouts.may_own_heap(ty) || ty_label(ty).contains("{closure@")
    }

    /// The name of a new place on the heap.
    pub(crate) fn new_heap(&self) -> Slot {
        self.heaps.set(self.heaps.get() + 1);
        Slot::Heap(self.heaps.get())
    }

    /// Note that a clause says that this is written `when` something holds.
    pub(crate) fn claims(&self, of: &Value, when: Pred) {
        if let Some(all) = self.claimed.borrow_mut().as_mut() {
            all.push((of.clone(), when));
        }
    }

    /// Whether it matters who owns what: when something has a place on the heap, or a copy.
    pub(crate) fn minds_owners(&self) -> bool {
        self.heaps.get() > 0 || self.has_copied.get()
    }

    /// Whether others may read what is at a place, so that nobody writes there.
    pub(crate) fn is_frozen(&self, slot: Slot) -> bool {
        self.frozen.borrow().contains(&slot)
    }

    /// Note that this is where an `Rc` or an `Arc` has what it is of.
    pub(crate) fn note_shared(&self, slot: Slot) {
        self.counted.borrow_mut().insert(slot);
    }

    /// Where that is, of all that there are.
    pub(super) fn shared_slots(&self) -> Vec<Slot> {
        self.counted.borrow().iter().copied().collect()
    }

    /// Note that such a cell says how many of them there are.
    pub(crate) fn note_count(&self, cell: &Value, weak: bool) {
        if let Value::Cell(at) = self.force(cell) {
            let slots = at.cases().into_iter().map(|(_, loc)| loc.slot);
            let tally = Tally { weak, asked: false };
            self.tallies.borrow_mut().extend(slots.map(|slot| (slot, tally)));
        }
    }

    pub(crate) fn is_count(&self, slot: Slot) -> bool {
        self.tallies.borrow().contains_key(&slot)
    }

    /// Whether a place is in what an `Rc` or an `Arc` is of.
    pub(crate) fn is_in_shared(&self, at: &Target) -> bool {
        let counted = self.counted.borrow();
        !counted.is_empty() && at.cases().iter().any(|(_, loc)| counted.contains(&loc.slot))
    }

    /// Whether there is an `Rc` or an `Arc` by now.
    pub(crate) fn has_shared(&self) -> bool {
        !self.counted.borrow().is_empty()
    }

    /// Whether no other place can be this one, as long as it is there.
    pub(crate) fn is_alone(&self, slot: Slot) -> bool {
        matches!(slot, Slot::Local { .. }) || self.alone.borrow().contains(&slot)
    }

    /// An arbitrary value of a type, not made until something reads it.
    ///
    /// It is as an argument is: nothing else in sight is what a `&mut` in it points at.
    /// For any other value there is [`Symbols::given`].
    pub(crate) fn any(&self, ty: &Ty, label: &str) -> Value {
        self.any_at(ty, label, None, Maker::NOBODY)
    }

    /// The same, of one that the function is given. The invariants of the structs in it hold.
    pub(crate) fn handed(&self, ty: &Ty, label: &str) -> Value {
        self.any_at(ty, label, None, self.caller)
    }

    /// An arbitrary value that comes from a callee or an earlier round of a loop. What a
    /// `&mut` in it points at is not known: it may be a variable that is read later.
    pub(crate) fn given(&self, ty: &Ty, label: &str) -> Value {
        self.any_at(ty, label, None, self.anybody())
    }

    /// Note that a value of this type is seen as a `dyn Tr` from here on.
    pub(crate) fn stands_behind(&self, at: &Target, ty: &Ty) {
        let known = self.what_is_behind(at);
        // One that is a `dyn Tr` already says nothing.
        if ty_label(ty).starts_with("dyn ") {
            return;
        }
        let mut all = self.behind.borrow_mut();
        match all.iter_mut().find(|(other, _)| other == at) {
            Some((_, of)) if known.as_ref() != Some(ty) => *of = None,
            Some(_) => {}
            None => all.push((at.clone(), Some(ty.clone()))),
        }
    }

    /// The type of the value that a `&dyn Tr` leads to, where it was made of a reference to one.
    pub(crate) fn what_is_behind(&self, at: &Target) -> Option<Ty> {
        self.behind.borrow().iter().find(|(other, _)| other == at)?.1.clone()
    }

    /// Whether the elements of an origin came from outside of the function.
    pub(super) fn is_from_outside(&self, origin: u32) -> bool {
        self.elements.borrow().get(origin as usize).is_some_and(|o| o.by.outside)
    }

    /// An arbitrary value that `by` made, which may be part of an element.
    pub(super) fn any_at(&self, ty: &Ty, label: &str, place: Option<Place>, by: Maker) -> Value {
        let (ty, label) = (ty.clone(), label.into());
        Value::Lazy(Lazy { ty, label, place, by, cell: Rc::default(), either: None, among: None })
    }

    /// Note that a variable is part of an element, so that it is the same as that part of
    /// the element at any index that turns out to be the same. [`Symbols::decide`] says
    /// so when a query is about both.
    pub(super) fn place(&self, var: Var, place: Option<Place>) -> Var {
        if let Some(place) = place.filter(|_| smt::is_var(var)) {
            let numbers = place.at.iter().map(|i| match i {
                Index::At(k) => Some(*k),
                Index::Sym(_) => None,
            });
            let at = numbers.collect::<Option<_>>().map(|at| (place.shape.clone(), at));
            if !at.is_some_and(|at| self.numbered.borrow_mut().insert(at)) {
                self.can_meet.set(true);
            }
            self.placed.borrow_mut().insert(smt::index(var), Placed { var, place });
        }
        var
    }

    /// An arbitrary value of a type, made now one level deep.
    fn make(&self, ty: &Ty, label: &str, place: Option<&Place>, by: Maker) -> Value {
        let at = |step: &str| place.map(|p| p.then(step));
        if let Some(held) = self.layouts.wrapped(ty).filter(|_| self.layouts.is_uninit(ty)) {
            let written = self.var(1, &format!("written({label})"), Show::Bool);
            let written = self.place(written, at("?")).eq_val(1);
            let v = self.any_at(&held, label, place.cloned(), by.when(written));
            return self.held(Written::of(written), v);
        }
        match self.layouts.shape(ty) {
            Shape::Int(int) => {
                self.word(self.place(self.var(int.width(), label, Show::Int(int)), at("")), int)
            }
            Shape::Float(real) => {
                let v = self.place(self.var(real.width(), label, Show::Real(real)), at(""));
                Value::Float(Float::of(v, real))
            }
            Shape::Bool => {
                Value::Bool(self.place(self.var(1, label, Show::Bool), at("")).eq_val(1))
            }
            // Which one an element is depends on the index.
            Shape::Record(def) if def.is_walker() && !by.round => match place {
                None => self.any_walker(&def, label, by),
                Some(_) => Value::Unknown,
            },
            Shape::Record(def) if def.is_shared() || def.has_counts() => {
                // What there is behind a `Weak` can be gone, and it is one itself.
                let is_weak = def.is_shared() && !matches!(def.fields[0].ty, Ty::Ref { .. });
                let label = &match is_weak && !label.contains(GUESSED) {
                    true => format!("{GUESSED}{label}"),
                    false => label.to_string(),
                };
                if is_weak {
                    self.begins_to_guess();
                }
                // Whoever calls the function can have made as many as it likes. They are not that
                // many where two that it is given are one, or where others can change it.
                let is_free = matches!(by.home, Home::Behind(_)) && place.is_none();
                let fields = def.fields.iter().enumerate().map(|(i, f)| {
                    if !matches!(f.name.as_deref(), Some("strong" | "weak")) {
                        return self.any_at(&f.ty, label, at(&format!(".{i}")), by);
                    }
                    let Some(of) = self.layouts.cell(&f.ty) else { return Value::Unknown };
                    let which = counted_as(f.name.as_deref() == Some("weak"), of.is_atomic());
                    let first = match is_free && !label.contains(GUESSED) {
                        true => self.first_count(which, label),
                        false => self.any_count(which, label, None),
                    };
                    let slot = self.new_cell(by.home, first, &of, label);
                    let cell = Value::Cell(Target::At(Loc::slot(slot)));
                    self.note_count(&cell, which == "Weak");
                    cell
                });
                let fields: Vec<Value> = fields.collect();
                if let Some(shared) = self.shared.borrow_mut().get_mut(&by.home) {
                    shared.has(&fields, is_free && !label.contains(GUESSED));
                }
                Value::Record(def.clone(), fields)
            }
            Shape::Record(def) => {
                let fields = def.fields.iter().enumerate().map(|(i, f)| {
                    let name = f.name.clone().unwrap_or_else(|| i.to_string());
                    self.any_at(&f.ty, &format!("{label}.{name}"), at(&format!(".{i}")), by)
                });
                let fields = fields.collect();
                self.made_up(def.clone(), fields)
            }
            Shape::Enum(def) => {
                let tag = self.place(self.tag(&def, label), at("#"));
                let payload = def.variants.iter().enumerate().map(|(i, v)| {
                    let by = by.when(smt::eq_const(tag, i as u128));
                    let fields = v.payload.fields.iter().enumerate().map(|(k, f)| {
                        let step = if k == 0 { String::new() } else { format!(".{k}") };
                        let place = at(&format!(".{i}.{k}"));
                        self.any_at(&f.ty, &format!("{label}.{}{step}", v.name), place, by)
                    });
                    (i as u32, fields.collect())
                });
                let payload = payload.collect();
                Value::Enum(EnumValue { def, tag: Some(tag), payload })
            }
            Shape::Array(elem, len) => match self.array_len(&len) {
                Some(n) => self.sequence(elem, n, Kind::Fixed, label, place.cloned(), by),
                None => Value::Unknown,
            },
            Shape::Slice(elem) => self.sized(elem, Kind::Fixed, label, place, by),
            Shape::Str => self.sized(Ty::U8, Kind::Str, label, place, by),
            Shape::Vec(elem) => self.sized(elem, Kind::Vec, label, place, by),
            Shape::String => self.sized(Ty::U8, Kind::String, label, place, by),
            // It can be null or dangle, and any other pointer can be equal to it.
            Shape::Pointer { to, raw: true, .. } if self.layouts.is_thin(&to) => {
                let address = self.var(USIZE_WIDTH, label, Show::Int(Int::Usize));
                let address = self.place(address, at(""));
                if !matches!(ty, Ty::Ptr { .. }) {
                    // A `NonNull` is not.
                    self.assume(smt::not(smt::eq_const(address, 0)));
                }
                self.unsaid.borrow_mut().extend(smt::variables(&[address.0]));
                Value::Ptr(self.nowhere(address))
            }
            Shape::Pointer { raw: true, .. } => Value::Unknown,
            Shape::Iter { mutable, .. } if mutable && !by.alone => Value::Unknown,
            Shape::Pointer { mutable, .. } if mutable && !by.alone && by.lent.is_none() => {
                if by.source.is_some_and(|n| self.can_be_gone(n)) {
                    self.loosened.set(true);
                }
                Value::Unknown
            }
            Shape::Pointer { to, mutable, .. } => {
                // What is behind a `&mut` can be written, and it is written in one place.
                // An element that another index names is then no longer the same.
                let place = at("*").filter(|_| !mutable);
                let home = if mutable { by.home } else { self.home_of(&by) };
                let value =
                    self.any_at(&to, label, place.clone(), Maker { lent: None, home, ..by });
                let slot = self.lent_by(by, value);
                if let Some(place) = place {
                    self.spots.borrow_mut().insert(slot, place);
                }
                match (mutable, by.lent) {
                    (true, None) => drop(self.alone.borrow_mut().insert(slot)),
                    (true, Some(n)) => drop(self.lent_at.borrow_mut().insert(slot, n)),
                    (false, _) => drop(self.frozen.borrow_mut().insert(slot)),
                }
                if matches!(self.layouts.shape(&to), Shape::Record(def) if def.has_counts()) {
                    self.note_shared(slot);
                    self.shared.borrow_mut().insert(home, Shared::led_to_from(by.home));
                }
                Value::Ref(Target::At(Loc::slot(slot)))
            }
            Shape::Box(to) => Value::Boxed(Rc::new(self.any_at(&to, label, at("*"), by))),
            // What is left of an iterator over a slice is a slice.
            Shape::Iter { elem, .. } => {
                let rest = self.sized(elem, Kind::Fixed, label, None, by);
                let Value::Seq(Seq { len, .. }) = &rest else { return Value::Unknown };
                let (len, zero) = (*len, smt::word(0, USIZE_WIDTH));
                let of = Elements::Borrowed(Target::At(Loc::slot(self.lent_by(by, rest))));
                Value::Iter(Box::new(Iter::Elements { of, len, front: zero, back: zero }))
            }
            // What is left of a text is a text.
            Shape::Chars => {
                let rest = self.sized(Ty::U8, Kind::Str, label, None, by);
                let Value::Seq(of) = rest.clone() else { return Value::Unknown };
                let at = Target::At(Loc::slot(self.lent_by(by, rest)));
                let (front, back) = (smt::word(0, USIZE_WIDTH), smt::word(0, USIZE_WIDTH));
                Value::Iter(Box::new(Iter::Chars(Chars { at, of, front, back, placed: false })))
            }
            Shape::Opaque(name)
                if by.outside && (is_code(&name) || self.layouts.is_arguments(&name)) =>
            {
                // What a method gave can be a function too, and the trait may promise something
                // of that as well.
                let guessed = if label.contains(GUESSED) { GUESSED.to_string() } else { "".into() };
                Value::Brought((guessed + &plain(label)).into())
            }
            Shape::Opaque(name) => match self.layouts.cell(ty) {
                // Which one an element is depends on the index.
                Some(_) if place.is_some() => Value::Unknown,
                // It is only shown to be true of what is given to somebody, and not of what is
                // left in a cell that somebody has.
                Some(of) if self.layouts.owes_invariant(&of.of) => Value::Unknown,
                Some(of) => {
                    let home = match by.home {
                        Home::Own if !by.alone => self.home_of(&by),
                        home => home,
                    };
                    let guessed = if label.contains(GUESSED) { "\u{2}" } else { "" };
                    let which = format!("{guessed}`{}`", plain(label));
                    let first = self.any_content(&of, label, &which, by);
                    let slot = self.new_cell(home, first, &of, label);
                    Value::Cell(Target::At(Loc::slot(slot)))
                }
                None => (self.any_items(&name, label, by))
                    .or_else(|| self.any_adapter(&name, label, by).filter(|_| place.is_none()))
                    .unwrap_or(Value::Unknown),
            },
        }
    }

    /// An arbitrary iterator that owns its items, which are a row of them: what is left of an
    /// array, of a `Vec` or of an `Option`.
    fn any_items(&self, ty: &str, label: &str, by: Maker) -> Option<Value> {
        let most = self.most_items(&Ty::Other(ty.to_string()));
        let is_of_a_vec = std_path(type_head(ty)) == Some("vec::IntoIter")
            && !self.layouts.declares(type_head(ty));
        if most.is_none() && !is_of_a_vec {
            return None;
        }
        let row = self.sized(type_args(ty).first()?.clone(), Kind::Fixed, label, None, by);
        let Value::Seq(row) = row else { return None };
        if let Some(most) = most {
            self.assume(smt::ule(row.len, most));
        }
        let (len, zero) = (row.len, smt::word(0, USIZE_WIDTH));
        let of = Elements::Owned(row);
        Some(Value::Iter(Box::new(Iter::Elements { of, len, front: zero, back: zero })))
    }

    /// How many items an iterator of this type has at most, where its type says so.
    pub(super) fn most_items(&self, ty: &Ty) -> Option<Var> {
        let name = ty_label(ty);
        let head = type_head(&name);
        if self.layouts.declares(head) {
            return None;
        }
        match (std_path(head)?, type_args(&name).as_slice()) {
            ("array::IntoIter", [_, n]) => self.array_len(&Len::parse(&ty_label(n))?),
            ("option::IntoIter" | "result::IntoIter", [_]) => Some(smt::word(1, USIZE_WIDTH)),
            _ => None,
        }
    }

    /// Whether an iterator is what [`Self::any_items`] made of a row of this type for a round of a
    /// loop, and so any of them.
    fn is_any_row(&self, row: &Seq, front: Var, back: Var, elem: &Ty) -> bool {
        let Contents::Base { rest: Rest::Origin(n), writes } = &*row.contents else { return false };
        let all = self.elements.borrow();
        let Some(from) = all.get(*n as usize).filter(|o| o.by.round) else { return false };
        let is_whole = constant(front) == Some(0) && constant(back) == Some(0);
        is_whole
            && writes.is_empty()
            && from.len == row.len
            && ty_label(&row.elem) == ty_label(elem)
    }

    /// How many `Rc`s there are, `Arc`s or `Weak`s, of something that others can have too. Nobody need
    /// have made one or dropped one since there were as many as it `was`, where that is so.
    pub(super) fn any_count(&self, which: &str, of: &str, was: Option<(Var, Pred)>) -> Value {
        let of = if of.is_empty() { String::new() } else { format!(" of `{}`", plain(of)) };
        let v = self.left_open(COUNT_WIDTH, format!("how many `{which}`s there are{of}"));
        let n = smt::truncate(v, USIZE_WIDTH);
        if let (Some((was, is_known)), Some(open)) =
            (was, self.made_up.borrow_mut().get_mut(&smt::index(v)))
        {
            open.quiet = Some(smt::and(is_known, smt::eq(n, was)));
        }
        Value::usize(n)
    }

    /// Whether a value hangs on something that is not known here.
    pub(super) fn is_left_open(&self, v: Var) -> bool {
        let made_up = self.made_up.borrow();
        !made_up.is_empty() && smt::variables(&[v.0]).iter().any(|v| made_up.contains_key(v))
    }

    /// When nobody else did anything of what a condition is about, as far as it is known what
    /// that comes to, and one thing that somebody can have done.
    pub(super) fn when_quiet(&self, p: Pred) -> Option<(Pred, String)> {
        let made_up = self.made_up.borrow();
        let (mut all, mut what) = (smt::truth(true), None);
        let mut left = smt::variables(&[p.0]);
        let mut seen = BTreeSet::new();
        while let Some(v) = left.pop() {
            let Some(LeftOpen { what: of, quiet }) = made_up.get(&v) else { continue };
            if seen.insert(v) {
                // Of what is open without that nothing is certain to be possible.
                let quiet = quiet.unwrap_or(smt::truth(false));
                all = smt::and(all, quiet);
                left.extend(smt::variables(&[quiet.0]));
                what.get_or_insert_with(|| of.clone());
            }
        }
        Some((all, what?))
    }

    /// The same when the function is called, of one that it was given: there is that one, and one
    /// `Weak` for all the `Rc`s together.
    fn first_count(&self, which: &str, of: &str) -> Value {
        let others = if which == "Weak" { "" } else { "other " };
        let label = format!("how many {others}`{which}`s there are of `{}`", plain(of));
        let n = self.var(COUNT_WIDTH, &label, Show::Int(Int::U64));
        Value::usize(smt::add(smt::truncate(n, USIZE_WIDTH), smt::word(1, USIZE_WIDTH)))
    }

    /// Something is made up from now on of which a trait may promise more than is known here.
    pub(super) fn begins_to_guess(&self) {
        if self.guessed_from.get().is_none() {
            self.guessed_from.set(Some(self.next_named.get()));
        }
    }

    /// A word for something that is not known here, with what that is. What is only wrong because
    /// of it is not known to be wrong.
    pub(super) fn left_open(&self, width: u8, what: String) -> Var {
        let v = self.hidden(width);
        let open = LeftOpen { what, quiet: None };
        self.made_up.borrow_mut().insert(smt::index(v), open);
        v
    }

    /// Whether a condition may be about something that was made up like that, or about how far
    /// two places are from each other in one value, which Rust leaves open.
    pub(super) fn is_about_a_guess(&self, p: Pred) -> bool {
        if self.compares_adrift(p) {
            return true;
        }
        if !self.made_up.borrow().is_empty() {
            let made_up = self.made_up.borrow();
            let open = |v: &u32| made_up.get(v).filter(|open| open.quiet.is_none());
            let what = smt::variables(&[p.0]).iter().find_map(open).map(|open| open.what.clone());
            if what.is_some() {
                *self.hung_on.borrow_mut() = what;
                return true;
            }
        }
        let Some(from) = self.guessed_from.get() else { return false };
        let names = self.names.borrow();
        let guessed = |v: &u32| names.get(v).is_none_or(|(label, _)| label.contains(GUESSED));
        let is_one = |v: &u32| *v >= from && guessed(v);
        // What is known of such a value is true of the one that there is.
        smt::variables(&[p.0]).iter().any(is_one)
            && smt::variables_besides(p, &self.true_of_guesses.borrow()).iter().any(is_one)
    }

    /// What was read of the elements of an input.
    pub(super) fn read_of(&self, origin: u32) -> Vec<Value> {
        let all = self.elements.borrow();
        let read = all.get(origin as usize).map_or(&[][..], |of| &of.read);
        read.iter().map(|(_, v)| v.clone()).collect()
    }

    /// An arbitrary tag of an enum, assumed to be one of the variants that there can be.
    fn tag(&self, def: &Rc<EnumDef>, label: &str) -> Var {
        let w = def.tag_width();
        let tag = self.var(w, label, Show::Variant(def.clone()));
        let n = def.variants.len() as u128;
        if n > 0 {
            self.assume(smt::ult_const(tag, n));
        }
        let none =
            |v: &VariantDef| v.payload.fields.iter().any(|f| self.layouts.has_no_value(&f.ty));
        let never: Vec<bool> = def.variants.iter().map(none).collect();
        // Of a type that has no value nothing is said. Such a value can be asked for where it is
        // not certain that there is one, and what is known then has to be true of something.
        if !never.iter().all(|never| *never) {
            for (i, _) in never.iter().enumerate().filter(|(_, never)| **never) {
                self.assume(smt::not(smt::eq_const(tag, i as u128)));
            }
        }
        tag
    }

    /// A sequence of any length Rust allows: no allocation is larger than
    /// `isize::MAX` bytes.
    ///
    /// Of a type parameter it may be longer, since the type may take no space at all; but then
    /// nothing can multiply its length by its size either.
    pub(super) fn sized(
        &self,
        elem: Ty,
        kind: Kind,
        label: &str,
        place: Option<&Place>,
        by: Maker,
    ) -> Value {
        let len = self.var(USIZE_WIDTH, &format!("{label}.len()"), Show::Int(Int::Usize));
        let len = self.place(len, place.map(|p| p.then("#len")));
        self.lengths.borrow_mut().push(len);
        if self.layouts.least_size(&elem) == 0 {
            self.unbounded.borrow_mut().extend(smt::variables(&[len.0]));
        }
        self.assume(self.fits(len, &elem));
        self.sequence(elem, len, kind, label, place.cloned(), by)
    }

    /// The length of an array. `None` for one that nothing is known of.
    pub(crate) fn array_len(&self, len: &Len) -> Option<Var> {
        match len {
            Len::Is(n) => Some(smt::word((*n).into(), USIZE_WIDTH)),
            Len::Param(name) => self.counts.borrow().get(name).copied(),
        }
    }

    /// Whether memory has room for so many of a type.
    fn fits(&self, len: Var, elem: &Ty) -> Pred {
        let most = (i64::MAX as u64).checked_div(self.layouts.least_size(elem));
        let room = most.map_or(smt::truth(true), |most| smt::ule_const(len, most.into()));
        match self.fitting.borrow().get(&ty_label(elem)) {
            Some(most) => smt::and(room, smt::ule(len, *most)),
            None => room,
        }
    }

    /// What there being a value of a type says of the const parameters: memory has room for
    /// each array that is in it.
    ///
    /// A type alone says nothing. `f::<{ usize::MAX }>(None)` is a call of an
    /// `fn f<const N: usize>(x: Option<&[u8; N]>)`. So a reference is followed only where there
    /// certainly is one, and `there` says whether that can be known: it is not for what a
    /// function will return.
    pub(crate) fn has_room(&self, ty: &Ty, there: bool) -> Pred {
        let mut all = smt::truth(true);
        if !self.counts.borrow().is_empty() {
            self.room(ty, there, 0, &mut all);
        }
        all
    }

    fn room(&self, ty: &Ty, there: bool, depth: u32, all: &mut Pred) {
        if depth > MAX_TYPE_DEPTH {
            return;
        }
        let mut go = |ty: &Ty, there: bool| self.room(ty, there, depth + 1, all);
        match self.layouts.shape(ty) {
            Shape::Array(elem, len) => {
                go(&elem, false);
                if let (Len::Param(_), Some(n)) = (&len, self.array_len(&len)) {
                    *all = smt::and(*all, self.fits(n, &elem));
                }
            }
            Shape::Record(def) => def.fields.iter().for_each(|f| go(&f.ty, there)),
            Shape::Enum(def) => {
                let fields = def.variants.iter().flat_map(|v| &v.payload.fields);
                fields.for_each(|f| go(&f.ty, false));
            }
            Shape::Pointer { to, raw: false, .. } | Shape::Box(to) if there => go(&to, true),
            _ => {}
        }
    }

    /// The most values of a type that fit into one allocation, which has at most
    /// `isize::MAX` bytes. Of a type of an unknown size that is a number of its own.
    pub(crate) fn most_of(&self, elem: &Ty) -> Var {
        match self.layouts.size(elem) {
            Some((0, _)) => return smt::word(u64::MAX.into(), USIZE_WIDTH),
            Some((n, _)) => return smt::word((i64::MAX as u64 / n).into(), USIZE_WIDTH),
            None => {}
        }
        let name = ty_label(elem);
        if let Some(most) = self.fitting.borrow().get(&name) {
            return *most;
        }
        let most = self.hidden(USIZE_WIDTH);
        // No value takes more than 4 GiB, and what is there does fit.
        self.assume(smt::ule(smt::word(i64::MAX as u128 >> 32, USIZE_WIDTH), most));
        if let Some(n) = (i64::MAX as u64).checked_div(self.layouts.least_size(elem)) {
            self.assume(smt::ule_const(most, n.max(i64::MAX as u64 >> 32).into()));
        }
        for origin in self.elements.borrow().iter().filter(|o| o.elem == *elem) {
            self.assume(smt::ule(origin.len, most));
        }
        self.fitting.borrow_mut().insert(name, most);
        most
    }

    /// A row of values that something leads to, as a reference to a slice does.
    pub(super) fn row(&self, elem: Ty, len: Var, label: &str, when: Option<Pred>) -> Value {
        self.assume(self.fits(len, &elem));
        self.lengths.borrow_mut().push(len);
        if self.layouts.least_size(&elem) == 0 {
            self.unbounded.borrow_mut().extend(smt::variables(&[len.0]));
        }
        let by = when.map_or(self.caller, |when| self.caller.when(when));
        self.sequence(elem, len, Kind::Fixed, label, None, by)
    }

    pub(super) fn sequence(
        &self,
        elem: Ty,
        len: Var,
        kind: Kind,
        label: &str,
        place: Option<Place>,
        by: Maker,
    ) -> Value {
        let is_text = matches!(kind, Kind::Str | Kind::String);
        let rest = match by.alone || !self.layouts.holds_exclusive(&elem) {
            true => {
                let (elem, label) = (elem.clone(), label.into());
                let read = Vec::new();
                let text = is_text;
                let origin = Origin { elem, len, text, label, place, by, read, among: None };
                let mut all = self.elements.borrow_mut();
                all.push(origin);
                Rest::Origin(all.len() as u32 - 1)
            }
            false => Rest::Unknown,
        };
        let contents = Rc::new(Contents::Base { rest, writes: Vec::new() });
        let text = if is_text { Text::Utf8 } else { Text::No };
        let s = Seq { elem, len, growable: false, room: None, text, contents };
        match kind {
            Kind::Vec | Kind::String => self.vec(s),
            Kind::Fixed | Kind::Str => Value::Seq(s),
        }
    }

    /// The elements of a `Vec`, which is in a buffer that they fit into.
    pub(crate) fn vec(&self, s: Seq) -> Value {
        let room = self.minds_buffers.then(|| self.room_for(&s));
        Value::Seq(Seq { growable: true, room, ..s })
    }

    /// The value itself, once an input nothing had read is made.
    pub(crate) fn force(&self, v: &Value) -> Value {
        if let Value::Held(written, of) = v {
            return match (&**of, self.force(of)) {
                // That much says that there is something in it.
                (Value::Lazy(_), Value::Unknown) => v.clone(),
                (_, made) => self.held(*written, made),
            };
        }
        let Value::Lazy(lazy) = v else { return v.clone() };
        if lazy.cell.get().is_none() {
            self.settle(lazy, || {
                if let Some((c, a, b)) = lazy.either.as_deref() {
                    return self.whichever(*c, &Value::Lazy(a.clone()), &Value::Lazy(b.clone()));
                }
                let made = self.make(&lazy.ty, &lazy.label, lazy.place.as_ref(), lazy.by);
                if lazy.by.kept {
                    self.rely_on(&made, lazy.by);
                }
                if let Some(among) = lazy.among.as_deref() {
                    self.is_among(&made, among);
                }
                made
            });
        }
        let (made, facts) = lazy.cell.get().expect("just made");
        self.facts.borrow_mut().extend(facts.iter().copied());
        match made {
            Value::Held(..) => self.force(made),
            _ => made.clone(),
        }
    }

    /// One element of an origin. The same index is the same element on every path, and what
    /// is known of two that turn out to be the same is left to [`Symbols::decide`].
    fn origin_element(&self, origin: u32, at: Index) -> Value {
        if self.aside.get() {
            let value = self.element_of(origin, at);
            self.byte(origin, at, &value, false);
            return value;
        }
        self.quantifiers.borrow_mut().note_read(origin, at);
        let value = self.element_of(origin, at);
        if self.is_of_text(origin) {
            self.byte(origin, at, &value, true);
        } else if matches!(&value, Value::Lazy(l) if l.cell.get().is_some()) {
            // It may have been near another one before.
            let mut bytes = self.bytes.borrow_mut();
            if !bytes.is_empty() {
                let v = self.force(&value).word().map(smt::index);
                if let Some(byte) = v.and_then(|v| bytes.get_mut(&v)) {
                    byte.asked = true;
                }
            }
        }
        value
    }

    /// Whether a number says where an element was before a sort.
    pub(super) fn was_somewhere(&self, i: Var) -> bool {
        self.before.borrow().contains(&i.0.id())
    }

    /// Say of an origin that its elements are among those.
    pub(super) fn made_of(&self, origin: u32, of: Rc<Seq>) {
        self.elements.borrow_mut()[origin as usize].among = Some(of);
    }

    /// Who made the elements of an origin, those that were read, and those that each is one of.
    pub(super) fn known_of(&self, origin: u32) -> (Maker, Vec<Value>, Option<Rc<Seq>>) {
        let o = &self.elements.borrow()[origin as usize];
        (o.by, o.read.iter().map(|(_, v)| v.clone()).collect(), o.among.clone())
    }

    pub(super) fn is_of_text(&self, origin: u32) -> bool {
        self.elements.borrow()[origin as usize].text
    }

    /// The origin that has the elements which this one is a part of, where it is one.
    pub(super) fn origin_around(&self, origin: u32) -> Option<u32> {
        origin_of(self.elements.borrow()[origin as usize].place.as_ref()?)
    }

    /// The byte of a text that is there to say of others that they are in a character.
    pub(super) fn beside(&self, origin: u32, at: Index) -> Var {
        let value = self.element_of(origin, at);
        self.byte(origin, at, &value, false).expect("a byte")
    }

    /// Note that an element is a byte of a text, and whether something else than that asked.
    fn byte(&self, origin: u32, at: Index, value: &Value, asked: bool) -> Option<Var> {
        let v = self.force(value).word()?;
        let mut bytes = self.bytes.borrow_mut();
        let byte = bytes.entry(smt::index(v)).or_insert_with(|| Byte::new(origin, at, asked));
        byte.asked |= asked;
        Some(v)
    }

    pub(super) fn elem_of(&self, origin: u32) -> Ty {
        self.elements.borrow()[origin as usize].elem.clone()
    }

    /// How many elements an origin has.
    pub(super) fn length_of(&self, origin: u32) -> Var {
        self.elements.borrow()[origin as usize].len
    }

    pub(super) fn element_of(&self, origin: u32, at: Index) -> Value {
        let value = self.element_as_given(origin, at);
        if !self.has_copied.get() || !matches!(value, Value::Lazy(_)) {
            return value;
        }
        let ty = self.elements.borrow()[origin as usize].elem.clone();
        let Some(named) = self.element_with_names(&value, &ty, origin, at.word()) else {
            return value;
        };
        let read = &mut self.elements.borrow_mut()[origin as usize].read;
        if let Some((_, v)) = read.iter_mut().find(|(i, _)| *i == at) {
            v.clone_from(&named);
        }
        named
    }

    fn element_as_given(&self, origin: u32, at: Index) -> Value {
        let mut elements = self.elements.borrow_mut();
        let o = &mut elements[origin as usize];
        if let Some((_, v)) = o.read.iter().find(|(i, _)| *i == at) {
            return v.clone();
        }
        let label = match at {
            Index::At(k) => format!("{}[{k}]", o.label),
            Index::Sym(v) => format!("{}[{NAMED}{}]", o.label, self.index_name(v)),
        };
        let mut place = match &o.place {
            Some(p) => p.then("[]"),
            None => Place { shape: format!("{origin}[]").into(), at: Vec::new() },
        };
        place.at.push(at);
        let by = o.by.when(smt::ult(at.word(), o.len));
        let mut value = self.any_at(&o.elem, &label, Some(place), by);
        if let (Some(of), Value::Lazy(lazy)) = (&o.among, &mut value) {
            let (of, was) = (of.clone(), self.hidden(64));
            self.before.borrow_mut().insert(was.0.id());
            lazy.among = Some(Rc::new(Among { of, at: at.word(), was }));
        }
        o.read.push((at, value.clone()));
        value
    }

    fn index_name(&self, v: Var) -> String {
        if smt::is_var(v) {
            let idx = smt::index(v);
            if let Some((n, _)) = self.names.borrow().get(&idx) {
                return plain(n);
            }
        }
        "_".into()
    }

    /// The element of a sequence at an index inside it.
    pub(crate) fn element(&self, seq: &Seq, at: Index) -> Value {
        match constant(self.settled(seq.len)) {
            // A subscript is checked before it is read, so nothing is read of this one but what
            // a raw pointer put behind the end.
            Some(0) => match seq.contents.written(at) {
                Some(v) => v.clone(),
                None => self.given(&seq.elem, ""),
            },
            len => self.content(&seq.elem, &seq.contents, at, len, &Read::default()),
        }
    }

    /// The same of what several can be made of, which is read once.
    fn shared(
        &self,
        elem: &Ty,
        c: &Rc<Contents>,
        at: Index,
        len: Option<u64>,
        read: &Read,
    ) -> Value {
        if Rc::strong_count(c) == 1 {
            return self.content(elem, c, at, len, read);
        }
        let key = (Rc::as_ptr(c), at, len);
        if let Some(v) = read.borrow().get(&key) {
            return v.clone();
        }
        let v = self.content(elem, c, at, len, read);
        read.borrow_mut().insert(key, v.clone());
        v
    }

    fn content(&self, elem: &Ty, c: &Contents, at: Index, len: Option<u64>, read: &Read) -> Value {
        match c {
            Contents::Either(cond, a, b) => {
                let (a, b) =
                    (self.shared(elem, a, at, len, read), self.shared(elem, b, at, len, read));
                self.select(*cond, &a, &b)
            }
            Contents::From(by, inner) => {
                let len = len.zip(constant(*by)).and_then(|(n, b)| n.checked_add(b));
                self.shared(elem, inner, at.plus(*by).tidied(), len, read)
            }
            Contents::Back(last, inner) => {
                self.shared(elem, inner, Index::of(smt::sub(*last, at.word())).tidied(), len, read)
            }
            Contents::Sure(inner) => self.sure(&self.shared(elem, inner, at, len, read)),
            Contents::Splice { from, len: n, inner, outer } => {
                // No sequence is long enough for an index in front of it to be small here.
                let at_inner = at.minus(*from).tidied();
                let inside = smt::ult(at_inner.word(), *n);
                let taken = || self.shared(elem, inner, at_inner, constant(*n), read);
                // What was appended to had as many elements as there are in front.
                let appended = smt::add(*from, *n);
                let before = match (constant(appended), len) {
                    (Some(end), Some(len)) if end == len => constant(*from),
                    _ => len,
                };
                match smt::truth_of(inside) {
                    Some(true) => taken(),
                    Some(false) => self.shared(elem, outer, at, before, read),
                    None if before == Some(0) => taken(),
                    None => {
                        self.select(inside, &taken(), &self.shared(elem, outer, at, before, read))
                    }
                }
            }
            Contents::Base { rest, writes } => {
                // The last one that was written is the first.
                let mut others: Vec<(Index, Value)> = Vec::new();
                let mut settled = None;
                for (i, v) in writes.iter().rev() {
                    match (*i, at) {
                        (a, b) if a == b => {
                            settled = Some(v.clone());
                            break;
                        }
                        (Index::At(_), Index::At(_)) => {}
                        (i, _) => others.push((i, v.clone())),
                    }
                }
                let below = settled.or_else(|| match rest {
                    Rest::Origin(o) => Some(self.symbolic_element(*o, at, len)),
                    Rest::Fill(v) => Some((**v).clone()),
                    Rest::Each(each) => Some(self.collected(each, at)),
                    Rest::Seen(of, inner) => Some(self.seen_element(of, at, len, &|at, len| {
                        self.shared(&of.had.of, inner, at, len, read)
                    })),
                    Rest::Over(under) => Some(self.shared(elem, under, at, len, read)),
                    // It is one of those that were written.
                    Rest::Nothing if !others.is_empty() => None,
                    Rest::Nothing => Some(self.given(elem, "")),
                    Rest::Unknown if !others.is_empty() && covers(writes, len) => None,
                    Rest::Unknown => Some(Value::Unknown),
                });
                let base = match (table(&mut others), below) {
                    (Some(table), below) => self.looked_up(&table, at.word(), below.as_ref()),
                    (None, Some(below)) => below,
                    // So it is the first of them if it is none of the others.
                    (None, None) => others.pop().map_or(Value::Unknown, |(_, v)| v),
                };
                others
                    .iter()
                    .rev()
                    .fold(base, |rest, (i, v)| self.select(smt::eq(i.word(), at.word()), v, &rest))
            }
        }
    }

    /// The value at an index in a table, where `none` is what is at all others. It is looked for
    /// by halves. A formula in which it is one after the other takes far longer to decide.
    fn looked_up(&self, table: &[(u64, Value)], at: Var, none: Option<&Value>) -> Value {
        match (table, none) {
            ([(_, v)], None) => v.clone(),
            ([(k, v)], Some(none)) => self.select(smt::eq_const(at, (*k).into()), v, none),
            _ => {
                let (low, high) = table.split_at(table.len() / 2);
                let is_low = smt::ult_const(at, high[0].0.into());
                let (low, high) = (self.looked_up(low, at, none), self.looked_up(high, at, none));
                self.select(is_low, &low, &high)
            }
        }
    }

    /// An element of an input at an index that may not be a constant.
    fn symbolic_element(&self, origin: u32, at: Index, len: Option<u64>) -> Value {
        let elem = self.elements.borrow()[origin as usize].elem.clone();
        match (at, len) {
            // What an element points at is written in one place, whichever index led there,
            // so a short array is asked about one element at a time.
            (Index::Sym(i), Some(n))
                if (1..=MAX_CHAIN).contains(&n) && self.layouts.can_write_through(&elem) =>
            {
                let last = self.origin_element(origin, Index::At(n - 1));
                (0..n - 1).rev().fold(last, |rest, k| {
                    let v = self.origin_element(origin, Index::At(k));
                    self.select(smt::eq_const(i, k.into()), &v, &rest)
                })
            }
            // Two indices that are equal would lead to two places here.
            (Index::Sym(_), _) if self.layouts.holds_exclusive(&elem) => Value::Unknown,
            _ => self.origin_element(origin, at),
        }
    }

    /// One step from a value to a part of it.
    pub(crate) fn part(&self, v: &Value, step: Step) -> Value {
        match (self.force(v), step) {
            (Value::Record(_, fields) | Value::Closure(_, fields), Step::Field(i)) => {
                fields.get(i as usize).cloned().unwrap_or(Value::Unknown)
            }
            (Value::Enum(e), Step::Payload(k)) => match e.payload.get(&k) {
                Some(fields) => Value::tuple(fields.clone()),
                None => Value::Unknown,
            },
            (Value::Seq(s), Step::Elem(i)) => self.element(&s, i),
            (Value::Seq(s), Step::Window(from, len, text)) => Value::Seq(Seq {
                len,
                growable: false,
                text: if text { Text::Utf8 } else { Text::No },
                contents: match constant(from) {
                    Some(0) => s.contents.clone(),
                    _ => Rc::new(Contents::From(from, s.contents.clone())),
                },
                ..s
            }),
            (Value::Boxed(v), Step::Unbox) => Rc::unwrap_or_clone(v),
            (v, Step::Written) => self.sure(&v),
            (v, Step::Cursor(c)) => self.at_cursor(&v, &c),
            (Value::Held(written, v), step) => self.held(written, self.part(&v, step)),
            (v, Step::Seen(n)) => self.seen_in(&v, &self.sight(n)),
            _ => Value::Unknown,
        }
    }

    /// What a raw pointer reads.
    fn at_cursor(&self, v: &Value, c: &Cursor) -> Value {
        let read = match (c.view, v) {
            (Some(view), v) => {
                self.as_sequence(v).and_then(|s| self.gathered_bytes(&s, c.at, view))
            }
            (None, Value::Seq(s)) if !c.one => Some(self.element(s, Index::of(c.at))),
            (None, v) if c.one => Some(v.clone()),
            _ => None,
        };
        read.unwrap_or(Value::Unknown)
    }

    /// The first value when the condition holds, the second when it does not.
    pub(crate) fn select(&self, c: Pred, a: &Value, b: &Value) -> Value {
        if a == b {
            return a.clone();
        }
        match smt::truth_of(c) {
            Some(true) => return a.clone(),
            Some(false) => return b.clone(),
            None => {}
        }
        if let (Value::Lazy(x), Value::Lazy(y)) = (a, b) {
            // A tree has more of them in it, as deep as it goes.
            if x.ty == y.ty && self.layouts.is_in_itself(&x.ty) {
                return Value::Lazy(self.either_input(c, x, y));
            }
        }
        self.whichever(c, a, b)
    }

    /// One of two inputs, which is not looked at before it is read.
    fn either_input(&self, c: Pred, a: &Lazy, b: &Lazy) -> Lazy {
        let mut eithers = self.eithers.borrow_mut();
        let is_it =
            |l: &&Lazy| l.either.as_deref().is_some_and(|e| e.0 == c && e.1 == *a && e.2 == *b);
        if let Some(known) = eithers.iter().find(is_it) {
            return known.clone();
        }
        let is_one = Maker { home: a.by.home, ..b.by } == a.by;
        let by = Maker {
            alone: a.by.alone && b.by.alone,
            // Of the two, one can have been changed through what leads to it.
            kept: is_one && a.by.kept && !self.layouts.can_write_through(&a.ty),
            there: a.by.there.filter(|_| is_one),
            outside: a.by.outside && b.by.outside,
            lent: a.by.lent.filter(|_| is_one),
            home: a.by.home,
            round: a.by.round || b.by.round,
            source: a.by.source.or(b.by.source),
        };
        let either = Some(Rc::new((c, a.clone(), b.clone())));
        let new = Lazy { place: None, by, cell: Rc::default(), either, among: None, ..a.clone() };
        eithers.push(new.clone());
        new
    }

    /// The same, looking at both.
    fn whichever(&self, c: Pred, a: &Value, b: &Value) -> Value {
        let both = |xs: &[Value], ys: &[Value]| -> Vec<Value> {
            xs.iter().zip(ys).map(|(x, y)| self.select(c, x, y)).collect()
        };
        match (self.force(a), self.force(b)) {
            (Value::Word(x, t), Value::Word(y, u)) if t == u => Value::Word(smt::ite(c, x, y), t),
            (Value::Float(x), Value::Float(y)) => {
                Float::either(c, &x, &y).map_or(Value::Unknown, Value::Float)
            }
            (Value::Bool(p), Value::Bool(q)) => {
                Value::Bool(smt::or(smt::and(c, p), smt::and(smt::not(c), q)))
            }
            (Value::Record(d, xs), Value::Record(e, ys))
                if d.name == e.name && xs.len() == ys.len() =>
            {
                Value::Record(d, both(&xs, &ys))
            }
            (Value::Enum(x), Value::Enum(y)) if x.def.name == y.def.name => {
                let tag = x.tag.zip(y.tag).map(|(s, t)| smt::ite(c, s, t));
                let mut payload = BTreeMap::new();
                for k in 0..x.def.variants.len() as u32 {
                    // A side whose tag rules the variant out has no payload to merge.
                    let xs = x.payload.get(&k).filter(|_| x.admits(k));
                    let ys = y.payload.get(&k).filter(|_| y.admits(k));
                    let merged = match (xs, ys) {
                        (Some(xs), Some(ys)) => both(xs, ys),
                        (Some(fs), None) if !y.admits(k) => fs.clone(),
                        (None, Some(fs)) if !x.admits(k) => fs.clone(),
                        _ => continue,
                    };
                    payload.insert(k, merged);
                }
                Value::Enum(EnumValue { def: x.def, tag, payload })
            }
            (Value::Seq(x), Value::Seq(y)) if self.layouts.is_one(&x.elem, &y.elem) => {
                Value::Seq(Seq {
                    len: if x.len == y.len { x.len } else { smt::ite(c, x.len, y.len) },
                    room: x.room.zip(y.room).map(|(a, b)| smt::ite(c, a, b)),
                    growable: x.growable && y.growable,
                    text: if x.is_text() && y.is_text() { Text::Utf8 } else { Text::No },
                    contents: if x.contents == y.contents {
                        x.contents.clone()
                    } else {
                        Rc::new(Contents::Either(c, x.contents.clone(), y.contents.clone()))
                    },
                    elem: x.elem,
                })
            }
            // Each step down a tree can double them.
            (Value::Ref(x) | Value::Ptr(x), Value::Ref(y) | Value::Ptr(y))
                if x != y && x.places() + y.places() > MAX_PLACES =>
            {
                Value::Unknown
            }
            (Value::Ref(x), Value::Ref(y)) => Value::Ref(Target::which(c, x, y)),
            (Value::Ptr(x), Value::Ptr(y)) => Value::Ptr(Target::either(c, x, y)),
            (Value::Boxed(x), Value::Boxed(y)) => Value::Boxed(Rc::new(self.select(c, &x, &y))),
            (Value::Cell(x), Value::Cell(y)) if x.places() + y.places() <= MAX_PLACES => {
                Value::Cell(Target::either(c, x, y))
            }
            (Value::Owned(x, k), Value::Owned(y, l)) if k == l => {
                Value::Owned(Target::one_of(c, x, y), k)
            }
            (Value::Owned(_, Owner::Box), Value::Boxed(_))
            | (Value::Boxed(_), Value::Owned(_, Owner::Box))
                if self.doubts.get() =>
            {
                Value::Unknown
            }
            // No raw pointer leads to a box that is in no place, and one can lead to the other.
            (Value::Owned(x, Owner::Box), Value::Boxed(y)) => {
                Value::Owned(Target::one_of(c, x, self.owned(Rc::unwrap_or_clone(y))), Owner::Box)
            }
            (Value::Boxed(x), Value::Owned(y, Owner::Box)) => {
                Value::Owned(Target::one_of(c, self.owned(Rc::unwrap_or_clone(x)), y), Owner::Box)
            }
            // No copy was made of one that is in no place.
            (Value::Owned(x, Owner::Own), y @ (Value::Unknown | Value::Brought(_))) => {
                Value::Owned(Target::one_of(c, x, self.owned(self.of_an_input(b, y))), Owner::Own)
            }
            (x @ (Value::Unknown | Value::Brought(_)), Value::Owned(y, Owner::Own)) => {
                Value::Owned(Target::one_of(c, self.owned(self.of_an_input(a, x)), y), Owner::Own)
            }
            (
                x @ (Value::Unknown | Value::Brought(_)),
                y @ (Value::Unknown | Value::Brought(_)),
            ) => self.either_brought((a, x), (b, y)),
            (Value::Tag(d, x), Value::Tag(e, y)) if d == e => Value::Tag(d, smt::ite(c, x, y)),
            (Value::Held(..), _) | (_, Value::Held(..)) => self.either_held(c, a, b),
            (Value::Iter(x), Value::Iter(y)) => match self.select_iter(c, &x, &y) {
                Some(it) => Value::Iter(Box::new(it)),
                None => Value::Unknown,
            },
            (Value::Sink(x), Value::Sink(y)) => {
                let wrote = x.wrote.clone().zip(y.wrote.clone()).and_then(|(x, y)| {
                    match self.select(c, &Value::Seq(x), &Value::Seq(y)) {
                        Value::Seq(s) => Some(s),
                        _ => None,
                    }
                });
                let failed = x.failed.filter(|_| x.failed == y.failed);
                Value::Sink(Rc::new(Sink { wrote, plain: x.plain && y.plain, failed }))
            }
            (x, y) if x == y => x,
            _ => Value::Unknown,
        }
    }

    /// Two iterators built the same way, at whichever of two positions.
    fn select_iter(&self, c: Pred, a: &Iter, b: &Iter) -> Option<Iter> {
        let word = |x: Var, y: Var| if x == y { x } else { smt::ite(c, x, y) };
        let inner = |x: &Iter, y: &Iter| self.select_iter(c, x, y).map(Box::new);
        Some(match (a, b) {
            (a, b) if a == b => a.clone(),
            (
                Iter::Elements { of, len, front, back },
                Iter::Elements { of: of2, len: len2, front: f2, back: b2 },
            ) if of == of2 && len == len2 => Iter::Elements {
                of: of.clone(),
                len: *len,
                front: word(*front, *f2),
                back: word(*back, *b2),
            },
            (Iter::Range(x), Iter::Range(y)) => Iter::Range(self.select(c, x, y)),
            (Iter::Pieces(x), Iter::Pieces(y))
                if x.at == y.at && x.of == y.of && x.by == y.by && x.sought == y.sought =>
            {
                let (front, back) = (word(x.front, y.front), word(x.back, y.back));
                let done = smt::or(smt::and(c, x.done), smt::and(smt::not(c), y.done));
                let left = x.left.zip(y.left).map(|(a, b)| word(a, b));
                Iter::Pieces(Pieces { front, back, done, left, ..x.clone() })
            }
            (Iter::Chars(x), Iter::Chars(y))
                if x.at == y.at && x.of == y.of && x.placed == y.placed =>
            {
                let (front, back) = (word(x.front, y.front), word(x.back, y.back));
                Iter::Chars(Chars { front, back, ..x.clone() })
            }
            (Iter::At(x), Iter::At(y)) => Iter::At(Target::which(c, x.clone(), y.clone())),
            (Iter::Copied(x), Iter::Copied(y)) => Iter::Copied(inner(x, y)?),
            (Iter::Rev(x), Iter::Rev(y)) => Iter::Rev(inner(x, y)?),
            (Iter::Enumerate(x, n), Iter::Enumerate(y, m)) => {
                Iter::Enumerate(inner(x, y)?, word(*n, *m))
            }
            (Iter::Zip(x, z, e), Iter::Zip(y, w, f)) => {
                Iter::Zip(inner(x, y)?, inner(z, w)?, *e && *f)
            }
            (Iter::Chain(x, z), Iter::Chain(y, w)) => Iter::Chain(inner(x, y)?, inner(z, w)?),
            (Iter::Map(x, f), Iter::Map(y, g)) if f == g => Iter::Map(inner(x, y)?, f.clone()),
            (Iter::Filter(x, f), Iter::Filter(y, g)) if f == g => {
                Iter::Filter(inner(x, y)?, f.clone())
            }
            (Iter::FilterMap(x, f), Iter::FilterMap(y, g)) if f == g => {
                Iter::FilterMap(inner(x, y)?, f.clone())
            }
            (Iter::TakeWhile(x, f, p), Iter::TakeWhile(y, g, q)) if f == g => {
                let ended = smt::or(smt::and(c, *p), smt::and(smt::not(c), *q));
                Iter::TakeWhile(inner(x, y)?, f.clone(), ended)
            }
            (Iter::SkipWhile(x, f, p), Iter::SkipWhile(y, g, q)) if f == g => {
                let begun = smt::or(smt::and(c, *p), smt::and(smt::not(c), *q));
                Iter::SkipWhile(inner(x, y)?, f.clone(), begun)
            }
            (Iter::Skip(x, n), Iter::Skip(y, m)) => Iter::Skip(inner(x, y)?, word(*n, *m)),
            (Iter::Take(x, n), Iter::Take(y, m)) => Iter::Take(inner(x, y)?, word(*n, *m)),
            (Iter::StepBy(x, n, first), Iter::StepBy(y, m, again)) if n == m => {
                let first = smt::or(smt::and(c, *first), smt::and(smt::not(c), *again));
                Iter::StepBy(inner(x, y)?, *n, first)
            }
            _ => return None,
        })
    }

    /// The same iterator after any number of items.
    fn havoc_iter(&self, it: &Iter, label: &str, keeps: Keeps<'_>) -> Option<Iter> {
        let inner = |x: &Iter| self.havoc_iter(x, label, keeps).map(Box::new);
        Some(match it {
            Iter::Elements { of, len, .. } => {
                let (front, back) = (self.hidden(USIZE_WIDTH), self.hidden(USIZE_WIDTH));
                // It never gives an item twice, whichever end it is taken from.
                self.assume(smt::ule(front, *len));
                self.assume(smt::ule(back, smt::sub(*len, front)));
                Iter::Elements { of: of.clone(), len: *len, front, back }
            }
            Iter::Range(v) => Iter::Range(self.havoc(v, None, label, keeps)),
            Iter::Pieces(p) => {
                let (front, back) = (self.hidden(USIZE_WIDTH), self.hidden(USIZE_WIDTH));
                let len = self.settled(p.of.len);
                self.assume(smt::ule(front, len));
                self.assume(smt::ule(back, smt::sub(len, front)));
                self.assume(self.is_boundary(&p.of, front)?);
                self.assume(self.is_boundary(&p.of, smt::sub(len, back))?);
                let done = self.hidden(1).eq_val(1);
                let left = p.left.map(|_| self.hidden(USIZE_WIDTH));
                Iter::Pieces(Pieces { front, back, done, left, ..p.clone() })
            }
            Iter::Chars(c) => {
                let (front, back) = (self.hidden(USIZE_WIDTH), self.hidden(USIZE_WIDTH));
                let len = self.settled(c.of.len);
                let end = smt::sub(len, back);
                // It is between two characters at both ends.
                self.assume(smt::ule(front, len));
                self.assume(smt::ule(back, smt::sub(len, front)));
                self.assume(self.is_boundary(&c.of, front)?);
                self.assume(self.is_boundary(&c.of, end)?);
                Iter::Chars(Chars { front, back, ..c.clone() })
            }
            // Where it is does not change, and what is there is a place of its own.
            Iter::At(place) => Iter::At(place.clone()),
            Iter::Copied(x) => Iter::Copied(inner(x)?),
            Iter::Rev(x) => Iter::Rev(inner(x)?),
            Iter::Enumerate(x, _) => {
                let count = self.var(USIZE_WIDTH, label, Show::Int(Int::Usize));
                Iter::Enumerate(inner(x)?, count)
            }
            Iter::Map(x, f) => Iter::Map(inner(x)?, f.clone()),
            Iter::Filter(x, f) => Iter::Filter(inner(x)?, f.clone()),
            Iter::FilterMap(x, f) => Iter::FilterMap(inner(x)?, f.clone()),
            Iter::TakeWhile(x, f, _) => {
                Iter::TakeWhile(inner(x)?, f.clone(), self.hidden(1).eq_val(1))
            }
            Iter::SkipWhile(x, f, _) => {
                Iter::SkipWhile(inner(x)?, f.clone(), self.hidden(1).eq_val(1))
            }
            Iter::Zip(x, y, _) => Iter::Zip(inner(x)?, inner(y)?, false),
            Iter::Chain(x, y) => Iter::Chain(inner(x)?, inner(y)?),
            Iter::Skip(x, _) => Iter::Skip(inner(x)?, self.hidden(USIZE_WIDTH)),
            Iter::Take(x, _) => Iter::Take(inner(x)?, self.hidden(USIZE_WIDTH)),
            Iter::StepBy(x, by, _) => Iter::StepBy(inner(x)?, *by, self.hidden(1).eq_val(1)),
            _ => return None,
        })
    }

    /// Whether an option is `Some`, and what it holds then.
    pub(crate) fn some_of(&self, v: &Value) -> Option<(Pred, Value)> {
        let Value::Enum(x) = self.force(v) else { return None };
        let held = x.payload.get(&1).and_then(|parts| parts.first());
        Some((x.is(1)?, held.cloned().unwrap_or(Value::Unknown)))
    }

    /// Whether something in a value says what runs, which its type may not say.
    fn has_code(&self, v: &Value) -> bool {
        match self.force(v) {
            Value::Closure(..) | Value::Iter(_) => true,
            Value::Record(_, vs) => vs.iter().any(|v| self.has_code(v)),
            _ => false,
        }
    }

    /// Whether a value is one of those that an arbitrary one stands for. What
    /// [`Symbols::havoc`] kept has to be the same in both.
    pub(crate) fn stands_for(&self, any: &Value, now: &Value) -> bool {
        match (any, self.force(now)) {
            (Value::Record(_, any), Value::Record(_, now)) => {
                any.len() == now.len() && any.iter().zip(&now).all(|(a, n)| self.stands_for(a, n))
            }
            (Value::Record(_, any), _) => any.iter().all(|a| self.stands_for(a, &Value::Unknown)),
            (Value::Held(_, any), Value::Held(_, now)) => self.stands_for(any, &now),
            (Value::Held(_, any), now) => self.stands_for(any, &now),
            (Value::Boxed(any), Value::Boxed(now)) => self.stands_for(any, &now),
            (Value::Boxed(any), _) => self.stands_for(any, &Value::Unknown),
            (Value::Cell(any), now) => matches!(now, Value::Cell(now) if *any == now),
            (Value::Guard(any), now) => matches!(now, Value::Guard(now) if *any == now),
            (Value::Seq(any), now) if any.growable => {
                !any.is_text() || matches!(now, Value::Seq(now) if now.is_text())
            }
            (Value::Seq(any), Value::Seq(now)) => {
                self.settled(any.len) == self.settled(now.len) && (!any.is_text() || now.is_text())
            }
            (Value::Seq(_), _) => false,
            (Value::Iter(any), Value::Iter(now)) => self.moved_from(any, &now),
            (Value::Iter(_), _) => false,
            (Value::Ptr(any), Value::Ptr(now)) => any.covers(&now),
            (Value::Ptr(_), _) => false,
            (Value::Ref(Target::At(any)), now) if Target::At(any.clone()).is_window() => {
                matches!(now, Value::Ref(now) if self.is_span_of(any, &now))
            }
            (Value::Closure(name, any), Value::Closure(other, now)) => {
                let same = |(any, now): (&Value, &Value)| match any {
                    Value::Ref(_) => *any == self.force(now),
                    any => self.stands_for(any, now),
                };
                *name == other && any.iter().zip(&now).all(same)
            }
            (Value::Closure(..), _) => false,
            (Value::Enum(any), Value::Enum(now)) => any.payload.iter().all(|(k, any)| {
                match now.payload.get(k).filter(|_| now.admits(*k)) {
                    Some(now) => any.iter().zip(now).all(|(any, now)| self.stands_for(any, now)),
                    None => true,
                }
            }),
            (Value::Enum(any), _) => {
                let kept = |v: &&Value| !matches!(v, Value::Lazy(_));
                !any.payload.values().flatten().filter(kept).any(|v| self.has_code(v))
            }
            // Any number, any variant with anything in it, or nothing at all.
            _ => true,
        }
    }

    /// Whether an iterator is another one after some items.
    fn moved_from(&self, any: &Iter, now: &Iter) -> bool {
        match (any, now) {
            (
                Iter::Elements { of: Elements::Owned(any), front, back, .. },
                Iter::Elements { of: Elements::Owned(now), .. },
            ) if self.is_any_row(any, *front, *back, &now.elem) => true,
            (Iter::Elements { of, len, .. }, Iter::Elements { of: other, len: n, .. }) => {
                of == other && len == n
            }
            (Iter::Range(any), Iter::Range(now)) => self.stands_for(any, now),
            (Iter::Pieces(x), Iter::Pieces(y)) => {
                x.at == y.at && x.of == y.of && x.by == y.by && x.sought == y.sought
            }
            (Iter::Chars(x), Iter::Chars(y)) => {
                x.at == y.at && x.of == y.of && x.placed == y.placed
            }
            (Iter::At(place), Iter::At(now)) => place == now,
            (Iter::Copied(x), Iter::Copied(y)) | (Iter::Rev(x), Iter::Rev(y)) => {
                self.moved_from(x, y)
            }
            (Iter::Enumerate(x, _), Iter::Enumerate(y, _))
            | (Iter::Skip(x, _), Iter::Skip(y, _))
            | (Iter::Take(x, _), Iter::Take(y, _)) => self.moved_from(x, y),
            (Iter::Map(x, f), Iter::Map(y, g))
            | (Iter::Filter(x, f), Iter::Filter(y, g))
            | (Iter::FilterMap(x, f), Iter::FilterMap(y, g))
            | (Iter::TakeWhile(x, f, _), Iter::TakeWhile(y, g, _))
            | (Iter::SkipWhile(x, f, _), Iter::SkipWhile(y, g, _)) => {
                f == g && self.moved_from(x, y)
            }
            (Iter::Zip(x, z, _), Iter::Zip(y, w, _)) | (Iter::Chain(x, z), Iter::Chain(y, w)) => {
                self.moved_from(x, y) && self.moved_from(z, w)
            }
            (Iter::StepBy(x, n, _), Iter::StepBy(y, m, _)) => n == m && self.moved_from(x, y),
            _ => false,
        }
    }

    /// An arbitrary value of the type this one has, keeping what a write to a part of it
    /// cannot change: a length that is not that of a `Vec`, an enum's list of variants,
    /// what an iterator goes over, the sequence that a slice is a part of. Where the whole value
    /// may be another one that is not known either.
    pub(crate) fn havoc(&self, v: &Value, ty: Option<&Ty>, label: &str, keeps: Keeps<'_>) -> Value {
        let whole = keeps.nothing();
        let given = |ty: &Ty| self.any_at(ty, label, None, self.a_round());
        match v {
            Value::Word(_, int) => self.word(self.var(int.width(), label, Show::Int(*int)), *int),
            Value::Float(Float { real, .. }) => {
                let v = self.var(real.width(), label, Show::Real(*real));
                Value::Float(Float::of(v, *real))
            }
            Value::Bool(_) => Value::Bool(self.var(1, label, Show::Bool).eq_val(1)),
            Value::Record(def, fields) => {
                let parts = fields.iter().zip(&def.fields).enumerate().map(|(i, (v, f))| {
                    let name = f.name.clone().unwrap_or_else(|| i.to_string());
                    self.havoc(v, Some(&f.ty), &format!("{label}.{name}"), keeps)
                });
                let parts = parts.collect();
                self.made_up(def.clone(), parts)
            }
            Value::Enum(e) => {
                let payload = e.def.variants.iter().enumerate().map(|(i, v)| {
                    let held = e.payload.get(&(i as u32)).filter(|_| !whole);
                    let any = v.payload.fields.iter().enumerate().map(|(k, f)| {
                        match held.and_then(|held| held.get(k)).map(|v| self.force(v)) {
                            Some(v) if self.has_code(&v) => {
                                self.havoc(&v, Some(&f.ty), label, keeps)
                            }
                            _ => given(&f.ty),
                        }
                    });
                    (i as u32, any.collect())
                });
                let payload = payload.collect();
                let tag = Some(self.tag(&e.def, label));
                Value::Enum(EnumValue { def: e.def.clone(), tag, payload })
            }
            Value::Seq(s) if s.growable => {
                let kind = if s.is_text() && !whole { Kind::String } else { Kind::Vec };
                self.sized(s.elem.clone(), kind, label, None, self.anybody())
            }
            Value::Seq(_) if whole => Value::Unknown,
            Value::Seq(s) => {
                let kind = if s.is_text() { Kind::Str } else { Kind::Fixed };
                self.sequence(s.elem.clone(), s.len, kind, label, None, self.anybody())
            }
            Value::Boxed(v) => Value::Boxed(Rc::new(self.havoc(v, None, label, keeps))),
            Value::Held(_, v) => {
                let ty = ty.and_then(|ty| self.layouts.wrapped(ty));
                let v = match (&**v, &ty) {
                    (Value::Unknown, Some(ty)) => given(ty),
                    _ => self.havoc(v, ty.as_ref(), label, keeps),
                };
                self.held(self.maybe_written(label), v)
            }
            Value::Lazy(l) => given(&l.ty),
            // Another cell.
            Value::Cell(_) => ty.map_or(Value::Unknown, given),
            Value::Iter(_) if whole => Value::Unknown,
            Value::Iter(it) => match self.havoc_iter(it, label, keeps) {
                Some(it) => Value::Iter(Box::new(it)),
                None => Value::Unknown,
            },
            // Any text, and it still is one.
            Value::Sink(s) => {
                Value::Sink(Rc::new(Sink { wrote: None, plain: s.plain, failed: None }))
            }
            // Somewhere in the same sequence.
            Value::Ptr(at) if !whole => match at.moved_to(|| self.hidden(USIZE_WIDTH)) {
                Some(at) => Value::Ptr(at),
                None => Value::Unknown,
            },
            // A part of the same sequence.
            Value::Ref(at) => {
                let at = match keeps {
                    Keeps::Shape(mem) => self.any_span(mem, at, ty, label),
                    Keeps::Nothing => None,
                };
                match (at, ty) {
                    (Some(at), _) => Value::Ref(at),
                    // Something else that nobody writes to as long as this is used.
                    (None, Some(ty @ Ty::Ref { mutable: false, .. })) => given(ty),
                    (None, _) => Value::Unknown,
                }
            }
            // The type of a closure says which it is, and that is the type that this has. What a
            // reference in it leads to has to stay the same.
            Value::Closure(name, held) if !whole && ty.is_some_and(|ty| ty_label(ty) == **name) => {
                let held = held.iter().map(|v| match self.force(v) {
                    v @ Value::Ref(_) => v,
                    v => self.havoc(&v, None, label, keeps),
                });
                Value::Closure(name.clone(), held.collect())
            }
            // A pointer or a function that a loop replaces could be any of them, which
            // is more than this can say.
            Value::Ptr(_)
            | Value::Owned(..)
            | Value::Guard(_)
            | Value::Tag(..)
            | Value::Fn(_)
            | Value::Closure(..)
            | Value::Message(..)
            | Value::Brought(_)
            | Value::Unknown => Value::Unknown,
        }
    }

    /// Any number of elements where those of a `Vec` are, as many as there is room for.
    pub(crate) fn any_within(&self, s: &Seq, room: Var, label: &str) -> Value {
        match self.sized(s.elem.clone(), Kind::Vec, label, None, self.anybody()) {
            Value::Seq(s) => {
                self.assume(smt::ule(s.len, room));
                Value::Seq(Seq { growable: false, room: None, ..s })
            }
            other => other,
        }
    }

    /// The value a place starts with before anything is written to it: parts of the
    /// right shape, none of them known.
    pub(crate) fn unwritten(&self, ty: &Ty) -> Value {
        match self.layouts.shape(ty) {
            Shape::Record(def) => {
                let parts = def.fields.iter().map(|f| self.unwritten(&f.ty)).collect();
                Value::Record(def, parts)
            }
            Shape::Enum(def) => Value::Enum(EnumValue { def, tag: None, payload: BTreeMap::new() }),
            Shape::Array(elem, len) => match self.array_len(&len) {
                Some(len) => Value::Seq(Seq {
                    elem,
                    len,
                    growable: false,
                    room: None,
                    text: Text::No,
                    contents: Rc::new(Contents::Base { rest: Rest::Unknown, writes: Vec::new() }),
                }),
                None => Value::Unknown,
            },
            _ => Value::Unknown,
        }
    }
}

/// What was read of the histories that others are made of, by where and in how long a sequence.
type Read = RefCell<BTreeMap<(*const Contents, Index, Option<u64>), Value>>;

/// True when the writes name every index below `len`.
pub(super) fn covers(writes: &[(Index, Value)], len: Option<u64>) -> bool {
    let Some(n) = len.filter(|n| *n <= writes.len() as u64) else { return false };
    let at = |(i, _): &(Index, Value)| match i {
        Index::At(k) => Some(*k).filter(|k| *k < n),
        Index::Sym(_) => None,
    };
    writes.iter().filter_map(at).collect::<BTreeSet<u64>>().len() as u64 == n
}

/// Take what was written first, by the places in the order that they have, if that is so much that
/// it pays. The last that was written is the first.
fn table(writes: &mut Vec<(Index, Value)>) -> Option<Vec<(u64, Value)>> {
    let is_sure = |(i, _): &&(Index, Value)| matches!(i, Index::At(_));
    let first = writes.iter().rev().take_while(is_sure).count();
    if first < LEAST_TABLE {
        return None;
    }
    let mut out = BTreeMap::new();
    for (i, v) in writes.split_off(writes.len() - first) {
        if let Index::At(k) = i {
            out.entry(k).or_insert(v);
        }
    }
    Some(out.into_iter().collect())
}

/// Whether a type is that of a function or of what is behind a `dyn Tr`: code, and not only a
/// value.
pub(super) fn is_code(name: &str) -> bool {
    is_function(name) || name.starts_with("dyn ") || name.starts_with("impl ")
}

/// What is counted of an `Rc`, or of an `Arc`, which has to be `atomic` for that.
pub(super) fn counted_as(is_weak: bool, is_atomic: bool) -> &'static str {
    match (is_weak, is_atomic) {
        (true, _) => "Weak",
        (false, true) => "Arc",
        (false, false) => "Rc",
    }
}
