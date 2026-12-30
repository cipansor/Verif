//! The memory against an ordinary array: random writes and reads, at constant indices and
//! at ones only an input decides, on paths that split and join.

use crate::mir::exec::layout::Layouts;
use crate::mir::exec::memory::Memory;
use crate::mir::exec::symbols::Symbols;
use crate::mir::exec::value::{Index, Loc, Slot, Step, Value};
use crate::mir::parse::{Int, Ty};
use crate::mir::spec::Specs;
use crate::smt::{self, Pred, Var};

struct Dice(u64);

impl Dice {
    fn roll(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % n
    }
}

const LEN: u64 = 4;

/// One run of the model beside the memory: what each element and each input really is.
struct Run<'a> {
    cx: Symbols<'a>,
    at: Loc,
    /// The inputs and what they are: `given` says so in the formula.
    given: Vec<Pred>,
    indices: Vec<(Var, u64)>,
    flags: Vec<(Pred, bool)>,
}

impl Run<'_> {
    fn index(&self, dice: &mut Dice) -> (Index, usize) {
        if dice.roll(2) == 0 {
            let k = dice.roll(LEN);
            (Index::At(k), k as usize)
        } else {
            let (v, k) = self.indices[dice.roll(self.indices.len() as u64) as usize];
            (Index::of(v), k as usize)
        }
    }

    fn steps(&self, dice: &mut Dice, mem: &mut Memory, real: &mut [u8; 4], n: u64) {
        for _ in 0..n {
            if dice.roll(4) > 0 {
                let (at, k) = self.index(dice);
                let new = dice.roll(256);
                let place = self.at.step(Step::Elem(at));
                let value = Value::int(new.into(), Int::U8);
                mem.write(&self.cx, &place, value, || Value::Unknown).expect("an element");
                real[k] = new as u8;
            } else {
                // Two paths that meet again. Which was taken is an input.
                let (c, taken) = self.flags[dice.roll(self.flags.len() as u64) as usize];
                let (mut a, mut b) = (mem.clone(), mem.clone());
                let (mut ra, mut rb) = (*real, *real);
                let k = 1 + dice.roll(2);
                self.steps(dice, &mut a, &mut ra, k);
                self.steps(dice, &mut b, &mut rb, k);
                *mem = Memory::select(&self.cx, c, &a, &b);
                *real = if taken { ra } else { rb };
            }
        }
    }
}

#[test]
fn every_element_reads_back_what_was_written_last() {
    let (mut dice, mut decided) = (Dice(7), 0);
    for round in 0..150 {
        smt::with_fresh(|| {
            let specs = Specs::default();
            let cx = Symbols::new(Layouts::new(&specs.krate), 0);
            // An array, whose length is known, or a slice, whose length is an input.
            let array = round % 2 == 0;
            let ty = Ty::parse(if array { "[u8; 4]" } else { "[u8]" });
            let slot: Slot = cx.outside(cx.any(&ty, "a"));
            let mem = Memory::default();
            let at = Loc::slot(slot);
            let Value::Seq(seq) = mem.read(&cx, &at) else { panic!("a sequence") };
            let mut real = [0u8; 4].map(|_| dice.roll(256) as u8);
            let mut given = vec![smt::eq_const(seq.len, LEN.into())];
            for (k, v) in real.iter().enumerate() {
                let e = cx.force(&cx.element(&seq, Index::At(k as u64)));
                given.push(smt::eq_const(e.word().expect("a byte"), u128::from(*v)));
            }
            let indices: Vec<(Var, u64)> =
                (0..3).map(|_| (cx.hidden(64), dice.roll(LEN))).collect();
            given.extend(indices.iter().map(|(v, k)| smt::eq_const(*v, (*k).into())));
            let flags: Vec<(Pred, bool)> = (0..2)
                .map(|_| {
                    let taken = dice.roll(2) == 1;
                    let c = smt::eq_const(cx.hidden(1), 1);
                    given.push(if taken { c } else { smt::not(c) });
                    (c, taken)
                })
                .collect();
            let run = Run { cx, at, given, indices, flags };
            let mut mem = mem;
            let steps = 1 + dice.roll(8);
            run.steps(&mut dice, &mut mem, &mut real, steps);
            for _ in 0..4 {
                let (at, k) = run.index(&mut dice);
                let got = mem.read(&run.cx, &run.at.step(Step::Elem(at)));
                let got = got.word().unwrap_or_else(|| panic!("round {round}: {got:?}"));
                let facts = run.given.iter().copied().chain(run.cx.take_facts());
                let given = facts.fold(smt::truth(true), smt::and);
                let prove = |goal: Pred| {
                    let ask = |more| smt::prove_implies(smt::and(given, more), goal);
                    run.cx.decide(smt::and(given, smt::not(goal)), &ask, &|v| v.is_proved())
                };
                let verdict = prove(smt::eq_const(got, u128::from(real[k])));
                // A long chain of choices can be deeper than the engine walks.
                match verdict {
                    smt::Verdict::Valid => decided += 1,
                    smt::Verdict::Unknown => continue,
                    other => panic!("round {round}, element {k}: {other}"),
                }
                // The facts must not contradict the inputs, or anything would follow.
                let other = smt::eq_const(got, u128::from(real[k] ^ 1));
                assert_ne!(prove(other), smt::Verdict::Valid);
            }
        });
    }
    assert!(decided > 560, "only {decided} of 600 reads were decided");
}
