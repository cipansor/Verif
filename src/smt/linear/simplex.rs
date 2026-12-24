//! Whether statements can all be true, by the simplex method.
//!
//! Single statements narrow what each atom can be. Here they are taken together: `x <= y`,
//! `y <= z` and `z < x` leave everything to each, and are never true at once. The search is over
//! fractions. When it ends without a point there is a sum of the statements, each some number of
//! times, that no point makes at most zero, and that sum is computed again with whole numbers.
//! So nothing depends on whether the search is right.
//!
//! What is known at some place in a function is mostly about other things than what is asked.
//! So the search begins with no statement at all, and takes one in when it is not true at the
//! point that it has come to.

use crate::smt::linear::sum::{Room, Sum, gcd};
use std::collections::BTreeMap;
use std::vec::Vec;

/// A statement with a larger number in it is looked at after all others are true, since what
/// comes of it can be too large to go on with.
const LARGE: u128 = 1 << 20;
/// The most statements times atoms.
const MOST: usize = 1 << 14;
/// How many statements are taken in at once.
const AT_ONCE: usize = 8;

/// A fraction. The lower part is above zero, and the two have no divisor in common.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Ratio(i128, i128);

impl Ratio {
    const ZERO: Ratio = Ratio(0, 1);
    const ONE: Ratio = Ratio(1, 1);

    pub(super) fn whole(n: i128) -> Ratio {
        Ratio(n, 1)
    }

    fn new(a: i128, b: i128) -> Option<Ratio> {
        if b == 1 {
            return Some(Ratio(a, 1));
        }
        let g = gcd(a, b);
        let (a, b) = (a / g, b / g);
        if b < 0 { Some(Ratio(a.checked_neg()?, b.checked_neg()?)) } else { Some(Ratio(a, b)) }
    }

    pub(super) fn plus(self, other: Ratio) -> Option<Ratio> {
        if self.1 == 1 && other.1 == 1 {
            return Some(Ratio(self.0.checked_add(other.0)?, 1));
        }
        let above = self.0.checked_mul(other.1)?.checked_add(other.0.checked_mul(self.1)?)?;
        Ratio::new(above, self.1.checked_mul(other.1)?)
    }

    fn negated(self) -> Option<Ratio> {
        Some(Ratio(self.0.checked_neg()?, self.1))
    }

    pub(super) fn times(self, other: Ratio) -> Option<Ratio> {
        Ratio::new(self.0.checked_mul(other.0)?, self.1.checked_mul(other.1)?)
    }

    fn over(self, other: Ratio) -> Option<Ratio> {
        self.times(Ratio::new(other.1, other.0)?)
    }

    fn is_less(self, other: Ratio) -> Option<bool> {
        Some(self.0.checked_mul(other.1)? < other.0.checked_mul(self.1)?)
    }

    pub(super) fn is_above_zero(self) -> bool {
        self.0 > 0
    }

    pub(super) fn is_whole(self) -> bool {
        self.1 == 1
    }

    /// The whole number at or below it.
    pub(super) fn floor(self) -> i128 {
        self.0.div_euclid(self.1)
    }
}

pub(super) enum Point {
    /// There is none, which was checked.
    None,
    /// The number of each atom.
    At(Vec<Ratio>),
    /// It was too much work, or a number did not fit.
    Unknown,
}

/// A point within all rooms where each statement that is looked at is at most zero, or one where
/// those without large numbers are, when it is too much for the others. Those that come first are
/// taken in first. The search begins at the numbers in `begin`, or the least of each room where
/// there are none.
pub(super) fn find<'a>(
    says: impl Iterator<Item = &'a Sum>,
    rooms: &[Room],
    begin: &[i128],
    steps: &mut u32,
) -> Point {
    let begin = rooms.iter().enumerate().map(|(x, (from, to))| {
        let begin = begin.get(x).map_or(*from, |n| *n.clamp(from, to));
        Ratio::whole(begin)
    });
    let begin: Vec<Ratio> = begin.collect();
    let says = says.filter_map(|s| looked_at(s, rooms));
    let (mut left, mut large): (Vec<Sum>, Vec<Sum>) = says.partition(|s| s.largest() <= LARGE);
    let mut table = Table::default();
    // Where all but the large ones are true.
    let mut almost = None;
    while *steps > 0 {
        *steps -= 1;
        match table.step() {
            Some(Step::On) => {}
            Some(Step::Stuck(row)) => {
                return match table.is_never(row, rooms) {
                    Some(true) => Point::None,
                    _ => Point::Unknown,
                };
            }
            Some(Step::Done) => {
                let point = table.point(&begin);
                let mut more = wrong_at(&point, &mut left);
                if more.is_empty() {
                    more = wrong_at(&point, &mut large);
                    if more.is_empty() {
                        return Point::At(point);
                    }
                    almost = Some(point);
                }
                if more.into_iter().any(|s| table.take_in(s, rooms, &begin).is_none()) {
                    break;
                }
            }
            None => break,
        }
    }
    almost.map_or(Point::Unknown, Point::At)
}

/// Take out some that are above zero at a point.
fn wrong_at(point: &[Ratio], says: &mut Vec<Sum>) -> Vec<Sum> {
    let mut wrong = Vec::new();
    says.retain(|s| {
        let is_wrong = wrong.len() < AT_ONCE && s.at(point).is_none_or(Ratio::is_above_zero);
        if is_wrong {
            wrong.push(s.clone());
        }
        !is_wrong
    });
    wrong
}

/// What is left of a statement where some atoms are known, if it is of any use here.
fn looked_at(s: &Sum, rooms: &[Room]) -> Option<Sum> {
    let mut s = s.open(rooms)?;
    s.tighten();
    // That something holds in one of two cases is nothing before the case is known.
    let is_case = |(x, n): &(u32, i128)| {
        let (from, to) = rooms[*x as usize];
        n.unsigned_abs() > LARGE && to.checked_sub(from) == Some(1)
    };
    // Single statements are enough for one that is about one atom.
    let is_of_use = s.room(rooms)?.1 > 0 && s.of.len() > 1;
    (is_of_use && !s.of.iter().any(is_case)).then_some(s)
}

impl Sum {
    fn largest(&self) -> u128 {
        self.of.iter().map(|(_, n)| n.unsigned_abs()).max().unwrap_or(0)
    }

    /// What it comes to at a point.
    pub(super) fn at(&self, point: &[Ratio]) -> Option<Ratio> {
        self.of.iter().try_fold(Ratio::whole(self.plus), |sum, (x, n)| {
            sum.plus(point[*x as usize].times(Ratio::whole(*n))?)
        })
    }
}

enum Step {
    On,
    Done,
    /// The number of this row is out of its room, and nothing can change that.
    Stuck(usize),
}

/// What one of the numbers in the table is.
enum Number {
    Atom,
    /// What the atoms of a statement come to, all of them without the number that is added.
    Said(Sum),
}

/// The atoms, and for each statement what its atoms come to. Those in `rows` are computed from
/// those in `columns`.
#[derive(Default)]
struct Table {
    is: Vec<Number>,
    from: Vec<Option<i128>>,
    to: Vec<i128>,
    now: Vec<Ratio>,
    rows: Vec<usize>,
    columns: Vec<usize>,
    times: Vec<Vec<Ratio>>,
    /// Which number an atom is.
    place: BTreeMap<u32, usize>,
}

impl Table {
    fn add(&mut self, is: Number, from: Option<i128>, to: i128, now: Ratio) -> usize {
        self.is.push(is);
        self.from.push(from);
        self.to.push(to);
        self.now.push(now);
        self.is.len() - 1
    }

    /// Look at one more statement.
    fn take_in(&mut self, s: Sum, rooms: &[Room], begin: &[Ratio]) -> Option<()> {
        for (x, _) in &s.of {
            if !self.place.contains_key(x) {
                let (from, to) = rooms[*x as usize];
                let at = self.add(Number::Atom, Some(from), to, begin[*x as usize]);
                self.place.insert(*x, at);
                self.columns.push(at);
                self.times.iter_mut().for_each(|row| row.push(Ratio::ZERO));
            }
        }
        if (self.rows.len() + 1) * self.columns.len() > MOST {
            return None;
        }
        let mut row = std::vec![Ratio::ZERO; self.columns.len()];
        let mut sum = Ratio::ZERO;
        for (x, n) in &s.of {
            let (at, n) = (self.place[x], Ratio::whole(*n));
            sum = sum.plus(self.now[at].times(n)?)?;
            if let Some(c) = self.columns.iter().position(|y| *y == at) {
                row[c] = row[c].plus(n)?;
                continue;
            }
            // It is computed from others itself.
            let r = self.rows.iter().position(|y| *y == at)?;
            for (one, m) in row.iter_mut().zip(&self.times[r]) {
                *one = one.plus(m.times(n)?)?;
            }
        }
        let most = s.plus.checked_neg()?;
        let at = self.add(Number::Said(s), None, most, sum);
        self.rows.push(at);
        self.times.push(row);
        Some(())
    }

    /// Put the first number that is out of its room at the edge of it. Taking the first one,
    /// and the first that can make up for it, never goes round in a circle.
    fn step(&mut self) -> Option<Step> {
        let mut wrong = None;
        for (r, &x) in self.rows.iter().enumerate() {
            let below = match self.from[x] {
                Some(from) => self.now[x].is_less(Ratio::whole(from))?,
                None => false,
            };
            let above = Ratio::whole(self.to[x]).is_less(self.now[x])?;
            if (below || above) && wrong.is_none_or(|(_, y, _)| x < y) {
                wrong = Some((r, x, below));
            }
        }
        let Some((r, x, below)) = wrong else { return Some(Step::Done) };
        let edge = if below { self.from[x]? } else { self.to[x] };
        let mut by = None;
        for (c, &y) in self.columns.iter().enumerate() {
            let n = self.times[r][c];
            if n == Ratio::ZERO {
                continue;
            }
            // Whether it has to go up for that.
            let up = n.is_above_zero() == below;
            let can = match (up, self.from[y]) {
                (true, _) => self.now[y].is_less(Ratio::whole(self.to[y]))?,
                (false, Some(from)) => Ratio::whole(from).is_less(self.now[y])?,
                (false, None) => true,
            };
            if can && by.is_none_or(|(_, z)| y < z) {
                by = Some((c, y));
            }
        }
        let Some((c, y)) = by else { return Some(Step::Stuck(r)) };
        self.exchange(r, c, x, y, Ratio::whole(edge))?;
        Some(Step::On)
    }

    /// Let the number of a row be `edge`, and compute that of a column from it from now on.
    fn exchange(&mut self, r: usize, c: usize, x: usize, y: usize, edge: Ratio) -> Option<()> {
        let n = self.times[r][c];
        let more = edge.plus(self.now[x].negated()?)?.over(n)?;
        self.now[x] = edge;
        self.now[y] = self.now[y].plus(more)?;
        for (i, z) in self.rows.iter().enumerate() {
            if i != r && self.times[i][c] != Ratio::ZERO {
                self.now[*z] = self.now[*z].plus(self.times[i][c].times(more)?)?;
            }
        }
        // x = … + n * y, so y = x / n - …
        let less = Ratio::ONE.over(n)?.negated()?;
        for (i, m) in self.times[r].iter_mut().enumerate() {
            *m = if i == c { less.negated()? } else { m.times(less)? };
        }
        let row = self.times[r].clone();
        for (i, other) in self.times.iter_mut().enumerate() {
            let m = other[c];
            if i == r || m == Ratio::ZERO {
                continue;
            }
            other[c] = Ratio::ZERO;
            for (one, n) in other.iter_mut().zip(&row) {
                if *n != Ratio::ZERO {
                    *one = one.plus(n.times(m)?)?;
                }
            }
        }
        self.rows[r] = y;
        self.columns[c] = x;
        Some(())
    }

    fn point(&self, begin: &[Ratio]) -> Vec<Ratio> {
        let mut out = begin.to_vec();
        for (x, at) in &self.place {
            out[*x as usize] = self.now[*at];
        }
        out
    }

    /// Whether the statements of a row where the search ended are never true together: the sum
    /// of them, each as often as it is in that row, is above zero everywhere.
    fn is_never(&self, row: usize, rooms: &[Room]) -> Option<bool> {
        let of = |x: usize| match &self.is[x] {
            Number::Said(s) => Some(s),
            Number::Atom => None,
        };
        let mut parts: Vec<(&Sum, Ratio)> = Vec::new();
        parts.extend(of(self.rows[row]).map(|s| (s, Ratio::ONE)));
        for (n, &x) in self.times[row].iter().zip(&self.columns) {
            let n = if n.is_above_zero() { *n } else { n.negated()? };
            parts.extend(of(x).filter(|_| n != Ratio::ZERO).map(|s| (s, n)));
        }
        let mut whole = 1i128;
        for (_, n) in &parts {
            whole = (whole / gcd(whole, n.1)).checked_mul(n.1)?;
        }
        let mut sum = Sum::number(0);
        for (s, n) in parts {
            let n = n.0.checked_mul(whole / n.1)?;
            debug_assert!(n > 0);
            sum = sum.and(s, if n > 0 { n } else { return None })?;
        }
        Some(sum.room(rooms)?.0 > 0)
    }
}
