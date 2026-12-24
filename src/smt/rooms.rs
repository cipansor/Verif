//! From where to where each term can be, whatever the input is.
//!
//! It is computed once, when a term is made, from what its operands can be. A counter that a
//! function has counted up 500 times is at most 500, and that it does not overflow is then
//! known where it is asked: nobody has to go through the 500 additions for it, and through 501
//! for the next one. What only follows from what is known on a path is for others to find.

use crate::smt::arena::{Terms, mask};
use crate::smt::semantics::{apply, signed};
use crate::smt::term::{Id, Node, Op};

/// The least and the most a term can be, both included.
pub(super) type Room = (u128, u128);

/// The least number that has as many bits as this one and all of them set.
fn filled(v: u128) -> u128 {
    mask(128 - v.leading_zeros() as u8)
}

impl Terms {
    /// From where to where a term can be.
    pub(super) fn room(&self, id: Id) -> Room {
        self.rooms[id as usize]
    }

    /// What it is for a term, from what its operands can be.
    pub(super) fn room_of(&self, n: &Node, of: &dyn Fn(Id) -> Room) -> Room {
        let all = (0, mask(n.width));
        let known = match n.op {
            Op::Poison | Op::Var => None,
            Op::Const => self.number_of(n).map(|v| (v, v)),
            _ => self.room_of_operation(n, of),
        };
        debug_assert!(known.is_none_or(|(least, most)| least <= most && most <= all.1));
        known.unwrap_or(all)
    }

    fn room_of_operation(&self, n: &Node, of: &dyn Fn(Id) -> Room) -> Option<Room> {
        let most = mask(n.width);
        let a = of(n.a);
        let b = if n.op.arity() > 1 { of(n.b) } else { (0, 0) };
        if a.0 == a.1 && b.0 == b.1 && n.op != Op::Ite {
            return apply(n.op, a.0, b.0, 0, self.width(n.a), n.width).map(|v| (v, v));
        }
        // How far it is shifted, where that is less than all of it.
        let by = |k: u128| u32::try_from(k).ok().filter(|k| *k < n.width.into());
        Some(match n.op {
            Op::Poison | Op::Var | Op::Const => return None,
            Op::Not => (most - a.1, most - a.0),
            Op::And => (0, a.1.min(b.1)),
            Op::Or => (a.0.max(b.0), filled(a.1 | b.1)),
            Op::Xor => (0, filled(a.1 | b.1)),
            Op::Add if n.width == 1 => return None,
            Op::Add => match (a.0.checked_add(b.0), a.1.checked_add(b.1)) {
                (Some(least), Some(end)) if end <= most => (least, end),
                // All of them wrap.
                (least, _) if least.is_none_or(|v| v > most) => {
                    (a.0.wrapping_add(b.0) & most, a.1.wrapping_add(b.1) & most)
                }
                _ => return None,
            },
            Op::Sub if a.0 >= b.1 => (a.0 - b.1, a.1 - b.0),
            Op::Sub if a.1 < b.0 => (a.0.wrapping_sub(b.1) & most, a.1.wrapping_sub(b.0) & most),
            Op::Sub => return None,
            Op::Mul => (a.0.checked_mul(b.0)?, a.1.checked_mul(b.1).filter(|v| *v <= most)?),
            // By zero it is the largest number.
            Op::UDiv => (a.0 / b.1.max(1), a.1.checked_div(b.0).unwrap_or(most)),
            Op::URem if a.1 < b.0 => a,
            // By zero it is what was divided.
            Op::URem => (0, if b.0 == 0 { a.1 } else { a.1.min(b.1 - 1) }),
            Op::Shl => {
                let ends = (by(b.0)?, by(b.1)?);
                (a.0 << ends.0, a.1.checked_mul(1 << ends.1).filter(|v| *v <= most)?)
            }
            Op::LShr => (by(b.1).map_or(0, |k| a.0 >> k), by(b.0).map_or(0, |k| a.1 >> k)),
            // Without a sign it is the same.
            Op::AShr if a.1 <= most >> 1 => {
                (by(b.1).map_or(0, |k| a.0 >> k), by(b.0).map_or(0, |k| a.1 >> k))
            }
            Op::AShr => return None,
            Op::Eq | Op::Ult | Op::Slt => {
                let always = self.is_always(n.op, (n.a, n.b), of)?;
                (always.into(), always.into())
            }
            Op::Ite if a.0 == 1 => b,
            Op::Ite if a.1 == 0 => of(n.c),
            Op::Ite => {
                let c = of(n.c);
                (b.0.min(c.0), b.1.max(c.1))
            }
            Op::Resize if a.1 <= most => a,
            // What is cut off is the same of all.
            Op::Resize if a.0 & !most == a.1 & !most => (a.0 & most, a.1 & most),
            Op::Resize => return None,
            Op::Extend => {
                let w = self.width(n.a);
                let sign = |v: u128| v >> (w - 1) & 1;
                if sign(a.0) != sign(a.1) {
                    return None;
                }
                (signed(a.0, w) as u128 & most, signed(a.1, w) as u128 & most)
            }
        })
    }

    /// What a comparison is for each input, where that follows from what its operands can be.
    pub(super) fn is_always(
        &self,
        op: Op,
        (a, b): (Id, Id),
        of: &dyn Fn(Id) -> Room,
    ) -> Option<bool> {
        let (x, y) = (of(a), of(b));
        match op {
            Op::Eq => (x.1 < y.0 || y.1 < x.0).then_some(false),
            Op::Ult if x.1 < y.0 => Some(true),
            Op::Ult if x.0 >= y.1 => Some(false),
            Op::Ult => {
                // `x + y < x` is that the sum wraps, and `x < x + y` that there is something to
                // add. With numbers on both sides the larger number decides.
                let ((p, more), (q, other)) = (self.is_sum(a, of), self.is_sum(b, of));
                match () {
                    () if p == q && more.0 >= other.1 => Some(false),
                    () if p == q && more.1 < other.0 => Some(true),
                    () if self.is_sum_with(a, b, of).is_some() => Some(false),
                    () => self.is_sum_with(b, a, of).filter(|more| more.0 > 0).map(|_| true),
                }
            }
            Op::Slt => {
                // With the sign turned over they are in the order of their bits.
                let half = 1 << (self.width(a) - 1);
                let turned = |(least, most): Room| {
                    ((least < half) == (most < half)).then_some((least ^ half, most ^ half))
                };
                let all = (0, mask(self.width(a)));
                let (x, y) = (turned(x).unwrap_or(all), turned(y).unwrap_or(all));
                (x.1 < y.0).then_some(true).or((x.0 >= y.1).then_some(false))
            }
            _ => None,
        }
    }

    /// A term as a sum that never wraps of another and a number: that is there where it is one.
    fn is_sum(&self, sum: Id, of: &dyn Fn(Id) -> Room) -> (Id, Room) {
        let n = self.node(sum);
        let number = if n.op == Op::Add { self.value(n.b) } else { None };
        let fits =
            number.and_then(|k| of(n.a).1.checked_add(k)).is_some_and(|v| v <= mask(n.width));
        number.filter(|_| fits).map_or((sum, (0, 0)), |k| (n.a, (k, k)))
    }

    /// What is added to `x` where `sum` is a sum with it that never wraps.
    fn is_sum_with(&self, sum: Id, x: Id, of: &dyn Fn(Id) -> Room) -> Option<Room> {
        let n = self.node(sum);
        if n.op != Op::Add || (n.a != x && n.b != x) {
            return None;
        }
        let (a, b) = (of(n.a), of(n.b));
        a.1.checked_add(b.1).filter(|v| *v <= mask(n.width))?;
        Some(if n.a == x { b } else { a })
    }
}
