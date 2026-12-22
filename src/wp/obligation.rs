//! The claims a program makes, each on its own.

use crate::smt::{self, Pred, Verdict};
use crate::wp::stmt::Stmt;
use crate::wp::transform::{before, forget, has_meaning};

/// What a claim is about, and so what is wrong when it is false.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Rule {
    /// The postcondition is true when the program ends.
    Body,
    /// An [`Stmt::Assert`] is true whenever the program gets to it.
    Assertion,
    /// An invariant is true when the loop is reached.
    LoopEntry,
    /// An invariant is true again after going round once from any state in which it was
    /// true.
    LoopPreserve,
    /// The variant is smaller after going round once.
    LoopVariant,
    /// What a procedure requires is true where it is called.
    CallRequires,
    /// A call has no meaning: a variable of the procedure is named twice, or two that it
    /// writes stand for one variable, or one stands for an expression.
    CallFrame,
    /// Nothing makes the precondition true, so nothing was shown.
    VacuousPrecondition,
    /// The program gets to an [`Stmt::Assume`] and never past it, so nothing was shown
    /// about what follows.
    VacuousAssume,
    /// The program gets to a call and never past it: what the procedure ensures cannot be
    /// true there. Nothing was shown about what follows.
    DivergentCall,
    /// The program makes more claims than [`MAX_OBLIGATIONS`], and some were not looked at.
    ObligationOverflow,
}

/// One claim, as a formula that has to be true for every input.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Obligation {
    /// What it is about.
    pub rule: Rule,
    /// The formula.
    pub goal: Pred,
}

impl Obligation {
    /// Try to prove it. After a [`reset`](crate::smt::reset) the formula is gone, and the
    /// answer is [`Verdict::Unknown`].
    pub fn discharge(&self) -> Verdict {
        smt::prove(self.goal)
    }
}

/// The most claims one program can make.
pub const MAX_OBLIGATIONS: usize = 32;

/// A claim that is being carried to the start of the program.
#[derive(Clone, Copy)]
pub(super) struct Claim {
    pub(super) rule: Rule,
    pub(super) goal: Pred,
    /// For a statement the program might not get past. `goal` is then that nothing gets
    /// past it and this is that nothing gets to it, and it is a fault when only the first
    /// is true.
    pub(super) reach: Option<Pred>,
}

pub(super) struct Claims {
    claims: [Option<Claim>; MAX_OBLIGATIONS],
    n: usize,
    /// Whether there was one that did not fit.
    pub(super) dropped: bool,
}

impl Claims {
    /// The claims of a program, as what each asks of the state the program starts in.
    pub(super) fn of(s: &Stmt<'_>) -> Claims {
        let mut claims = Claims { claims: [None; MAX_OBLIGATIONS], n: 0, dropped: false };
        claims.collect(s);
        claims
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = &Claim> + Clone {
        self.claims.iter().flatten()
    }

    fn push(&mut self, rule: Rule, goal: Pred, reach: Option<Pred>) {
        match self.claims.get_mut(self.n) {
            Some(slot) => {
                *slot = Some(Claim { rule, goal, reach });
                self.n += 1;
            }
            None => self.dropped = true,
        }
    }

    /// Carry every claim from the one numbered `from` on over what comes before it.
    fn carry(&mut self, from: usize, f: impl Fn(Pred) -> Pred) {
        for c in self.claims[from..self.n].iter_mut().flatten() {
            c.goal = f(c.goal);
            c.reach = c.reach.map(&f);
        }
    }

    fn collect(&mut self, s: &Stmt<'_>) {
        let nothing = smt::truth(false);
        match s {
            Stmt::Assert(c) => self.push(Rule::Assertion, *c, None),
            Stmt::Assume(c) => self.push(Rule::VacuousAssume, smt::not(*c), Some(nothing)),
            Stmt::Seq { first, second } => {
                self.collect(first);
                let from = self.n;
                self.collect(second);
                self.carry(from, |q| before(first, q, false));
            }
            Stmt::If { cond, then_, else_ } => {
                let from = self.n;
                self.collect(then_);
                self.carry(from, |q| smt::implies(*cond, q));
                let from = self.n;
                self.collect(else_);
                self.carry(from, |q| smt::or(*cond, q));
            }
            Stmt::While { cond, invariant, variant, body } => {
                self.push(Rule::LoopEntry, *invariant, None);
                let from = self.n;
                self.push(Rule::LoopPreserve, before(body, *invariant, false), None);
                if let Some(v) = variant {
                    // `old` is what it was before going round.
                    let old = smt::var(smt::bits(*v));
                    let less = before(body, smt::ult(*v, old), false);
                    self.push(Rule::LoopVariant, smt::substitute(less, &[(old, *v)]), None);
                }
                self.collect(body);
                // Going round starts in any state with the invariant and the condition.
                let round = smt::and(*invariant, *cond);
                self.carry(from, |q| forget(body, smt::implies(round, q)));
            }
            Stmt::Call { proc_, actuals } => {
                if !has_meaning(proc_, actuals) {
                    return self.push(Rule::CallFrame, nothing, None);
                }
                let requires = smt::substitute(proc_.requires, actuals);
                self.push(Rule::CallRequires, requires, None);
                self.push(Rule::DivergentCall, before(s, nothing, false), Some(nothing));
            }
            Stmt::Assign { .. } | Stmt::AssignMany { .. } | Stmt::Skip => {}
        }
    }
}

/// The claims of a program, without proving them.
///
/// They are put in `out` in the order of the program, each as what it asks of the state the
/// program starts in: `pre => goal` is what has to be proved. What is returned is what
/// `post` asks of that state, how many claims there are, and whether that is all of them.
/// When it is not, `out` or the engine had no room for the rest.
pub fn obligations(
    s: &Stmt<'_>,
    post: Pred,
    out: &mut [Option<Obligation>],
) -> (Pred, usize, bool) {
    let claims = Claims::of(s);
    let made = claims.iter().filter(|c| c.reach.is_none());
    let mut n = 0;
    for (slot, c) in out.iter_mut().zip(made.clone()) {
        *slot = Some(Obligation { rule: c.rule, goal: c.goal });
        n += 1;
    }
    (before(s, post, false), n, !claims.dropped && n == made.count())
}
