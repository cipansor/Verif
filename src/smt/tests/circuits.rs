//! The circuits against what the operators mean, for both kinds of gate and every input.

use super::{BINARY, width_of};
use crate::sat::{Answer, Budget, Solver};
use crate::smt::bdd::Diagram;
use crate::smt::gates::{Bit, FALSE, Gates, TRUE, circuit};
use crate::smt::semantics::apply;
use crate::smt::term::Op;

fn number(bits: &[bool]) -> u128 {
    bits.iter().enumerate().fold(0, |v, (i, b)| v | u128::from(*b) << i)
}

fn constant(v: u128, w: u8) -> Vec<Bit> {
    (0..w).map(|i| if v >> i & 1 == 1 { TRUE } else { FALSE }).collect()
}

fn build<G: Gates>(g: &mut G, op: Op, of: [&[Bit]; 3], out: u8) -> Vec<Bit> {
    let mut bits = vec![FALSE; usize::from(out)];
    circuit(g, op, of, &mut bits);
    bits
}

/// The bit an edge of a diagram is when the inputs are the bits of a number.
fn read(d: &Diagram, e: Bit, input: u128) -> bool {
    d.at(e, |var, bit| input >> (var * 8 + bit) & 1 == 1)
}

fn diagram() -> Box<Diagram> {
    let mut d = Box::new(Diagram::new());
    d.reset();
    d.begin(1 << 17);
    d
}

#[test]
fn a_diagram_of_an_operator_is_the_operator() {
    let mut d = diagram();
    for w in 1..=5u8 {
        let word = |d: &mut Diagram, var| (0..u32::from(w)).map(|i| d.input(var, i)).collect();
        for op in BINARY {
            d.reset();
            let (a, b): (Vec<Bit>, Vec<Bit>) = (word(&mut d, 0), word(&mut d, 1));
            let out = build(&mut *d, op, [&a, &b, &[]], width_of(op, w));
            assert!(!d.full);
            for x in 0..1u128 << w {
                for y in 0..1u128 << w {
                    let got: Vec<bool> = out.iter().map(|&e| read(&d, e, x | y << 8)).collect();
                    let want = apply(op, x, y, 0, w, width_of(op, w));
                    assert_eq!(Some(number(&got)), want, "{x} {op:?} {y} at {w} bits");
                }
                // One operand a number: another circuit for a product.
                let k = constant(x, w);
                let left = build(&mut *d, op, [&k, &b, &[]], width_of(op, w));
                let right = build(&mut *d, op, [&a, &k, &[]], width_of(op, w));
                for y in 0..1u128 << w {
                    let got = |e: &[Bit]| {
                        number(&e.iter().map(|&e| read(&d, e, y | y << 8)).collect::<Vec<_>>())
                    };
                    let want = |x, y| apply(op, x, y, 0, w, width_of(op, w)).unwrap();
                    assert_eq!(got(&left), want(x, y), "{x} {op:?} y = {y} at {w} bits");
                    assert_eq!(got(&right), want(y, x), "x {op:?} {x}, x = {y} at {w} bits");
                }
            }
        }
        for (op, to) in (1..=8).flat_map(|to| [(Op::Resize, to), (Op::Extend, to)]) {
            d.reset();
            let a: Vec<Bit> = word(&mut d, 0);
            let out = build(&mut *d, op, [&a, &[], &[]], to);
            for x in 0..1u128 << w {
                let got: Vec<bool> = out.iter().map(|&e| read(&d, e, x)).collect();
                assert_eq!(Some(number(&got)), apply(op, x, 0, 0, w, to), "{op:?} {x} {w}->{to}");
            }
        }
    }
}

/// The clauses of a circuit admit, for each input, the one output it should have.
#[test]
fn the_clauses_of_an_operator_are_the_operator() {
    let mut s = Box::new(Solver::new());
    for w in 1..=3u8 {
        for op in BINARY {
            for x in 0..1u128 << w {
                for y in 0..1u128 << w {
                    // Which operand is a number to begin with.
                    for known in 0..4 {
                        let want = apply(op, x, y, 0, w, width_of(op, w)).unwrap();
                        let mut decide = |right: bool| {
                            s.reset();
                            let word = |s: &mut Solver, v: u128, known: bool| {
                                if known {
                                    return constant(v, w);
                                }
                                let bits: Vec<Bit> = (0..w).map(|_| s.fresh()).collect();
                                bits
                            };
                            let a = word(&mut s, x, known & 1 == 1);
                            let b = word(&mut s, y, known & 2 == 2);
                            let out = build(&mut *s, op, [&a, &b, &[]], width_of(op, w));
                            for (bits, v) in [(&a, x), (&b, y)] {
                                for (i, &l) in bits.iter().enumerate() {
                                    s.add(&[l ^ u32::from(v >> i & 1 == 0)]);
                                }
                            }
                            // The output is what it should be, or differs somewhere.
                            let is = |i: usize| u32::from(want >> i & 1 == 0);
                            if right {
                                for (i, &l) in out.iter().enumerate() {
                                    s.add(&[l ^ is(i)]);
                                }
                            } else {
                                let differs: Vec<Bit> =
                                    out.iter().enumerate().map(|(i, &l)| l ^ is(i) ^ 1).collect();
                                s.add(&differs);
                            }
                            s.solve(&Budget::default())
                        };
                        let what = format!("{x} {op:?} {y} at {w} bits, known {known}");
                        assert_eq!(decide(true), Answer::Satisfiable, "{what}");
                        assert_eq!(decide(false), Answer::Unsatisfiable, "{what}");
                    }
                }
            }
        }
    }
}

/// `if p { x } else { y }` with every combination of what is known of the three.
#[test]
fn a_diagram_of_a_choice_is_the_choice() {
    let mut d = diagram();
    let (p, x, y) = (d.input(0, 0), d.input(1, 0), d.input(2, 0));
    let xy = d.and(x, y);
    let edges = [TRUE, FALSE, p, p ^ 1, x, x ^ 1, y, y ^ 1, xy, xy ^ 1];
    for f in edges {
        for g in edges {
            for h in edges {
                let r = d.ite(f, g, h);
                for i in 0..8u128 {
                    let input = (i & 1) | (i >> 1 & 1) << 8 | (i >> 2) << 16;
                    let at = |e| read(&d, e, input);
                    assert_eq!(at(r), if at(f) { at(g) } else { at(h) }, "ite {f} {g} {h}, {i}");
                }
                // One function has one edge.
                let (fg, not) = (d.and(f, g), d.and(f ^ 1, h));
                assert_eq!(d.or(fg, not), r, "ite {f} {g} {h}");
            }
        }
    }
}
