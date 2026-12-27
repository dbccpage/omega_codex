//! Sparse Laurent polynomials over the exact rationals in named generators, with a rewrite
//! system used to bring an expression to a normal form before a zero test.
//!
//! Source: this is a presentation device for the exact residual checks of Lohmiller and
//! Slotine, "On computing quantum waves exactly from classical action", Proc. R. Soc. A 482:
//! 20250413 (2026), doi:10.1098/rspa.2025.0413, Lemma 3.1 and Theorem 3.2. Version read: the
//! published article as recorded in dag/derivations/evidence/classical_action_wave. No code is taken from
//! outside this repository.
//!
//! Soundness rule: [`Rewrites::normal_form`] only applies rules the caller supplies, and
//! [`Rewrites::decide`] answers [`Verdict::Zero`] exactly when the normal form is the empty
//! sum. A step-limit hit, an exponent overflow or a term-limit hit is never a verdict.
//! Whether each rule and each derivation is true of the intended real function is supplied
//! by the case (admission E-PRES), not proved here.
//!
//! Encapsulation: [`Mono`], [`Poly`] and [`Rule`] have private fields. A `Mono` never stores a
//! zero exponent, a `Poly` never stores a zero coefficient, and a `Rule` never has an empty
//! left side; only the constructors and operations of this module build them.
//!
//! One bounded arithmetic surface: every operation on `Poly` is bounded. The `*_within`
//! operations take a caller-chosen term limit and return a typed error; the infix operations
//! (`add`, `sub`, `mul`, `pow`, `sum`, `scale`, `frac`) use [`DEFAULT_TERM_LIMIT`] and, instead
//! of failing, poison the result. A poisoned polynomial carries its cause (exponent overflow,
//! term limit, zero denominator), the poison propagates through every operation and does not
//! cancel, and a poisoned polynomial never reduces to zero.
//!
//! Exponents are `i64` and every exponent operation is checked. Coefficients are `BigRational`
//! and cannot overflow (they are unbounded integers). Memory is bounded by the term limit
//! times the largest coefficient size actually reached; `BigRational` does not bound
//! coefficient size a priori, so this is not an absolute memory bound.
//!
//! Cost: a normal form stops at the step limit, the term limit or the work budget
//! ([`DEFAULT_WORK_LIMIT`] work units), whichever comes first, each with its own typed outcome.
//! A work unit is one term visit plus one per generator of the monomial plus one per 64 bits of
//! the coefficient (see [`DEFAULT_WORK_LIMIT`]); the bound is stated in these units, not in
//! seconds. [`Poly::pow`] charges every multiplication against the same kind of budget. Measured
//! times are recorded in dag/derivations/evidence/least_action/classical_action_wave_engine/report.md, as
//! measurements on named inputs in a release build.
//!
//! Termination: the step limit and the work budget each guarantee that a normal form stops
//! (with a typed outcome, not a verdict). The rule-order check in `wave` rejects obvious loops
//! but does not prove that the rules terminate by themselves (the single rule
//! `x y -> x^2 + y^2` passes it, and rewriting `x^2 y^2` never ends; only the limits stop it).
//!
//! Negative exponents are allowed, so an inverse such as `ri = r^-1` is the generator `r`
//! with exponent -1, and the relation `r * ri -> 1` holds by construction.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};
use std::collections::{BTreeMap, BTreeSet};

/// Default limit on the number of terms of an intermediate polynomial.
pub const DEFAULT_TERM_LIMIT: usize = 100_000;

/// Default limit on the number of rule applications in one normal form.
pub const DEFAULT_STEP_LIMIT: usize = 200_000;

/// Default total work budget of one normal form. One step costs the work size of the current
/// polynomial (per term: one unit, plus one per generator of its monomial, plus one per 64 bits
/// of its numerator and denominator; plus one for the polynomial) times (rules + 1): the cost
/// of finding a match and copying the polynomial. A normal form is stopped, with the typed
/// outcome ResourceLimit, once the units charged exceed this many (200 thousand), whatever the
/// step limit and the term limit allow separately; without it, 200000 steps of 100000 terms each
/// would be about 2 * 10^10 term visits per rule. Counting coefficient bits keeps a rewrite whose
/// coefficients double at every step (BigRational does not bound them a priori) quick to stop.
/// The bound is in work units; it is not a bound in seconds.
pub const DEFAULT_WORK_LIMIT: usize = 200_000;

/// Largest exponent accepted by [`Poly::pow`]; a larger one poisons the result (ResourceLimit).
/// The largest exponent any case uses is 2 (cases.rs, the cubic potential); the tests use 3.
pub const MAX_POWER: u32 = 8;

/// Why a presentation, a rule or an operation on them is refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PresentationError {
    /// A declared generator has no table entry for a variable (zero entries must be written out).
    MissingDerivative {
        /// The generator.
        generator: String,
        /// The variable of differentiation.
        var: String,
    },
    /// A generator is used (in a function, rule or table value) but never declared.
    UnknownGenerator {
        /// The generator.
        generator: String,
        /// Where it was used.
        place: String,
    },
    /// The point does not assign a generator or variable.
    IncompletePoint {
        /// The name.
        name: String,
    },
    /// The point does not satisfy a rewrite rule.
    PointViolatesRule {
        /// Index of the rule.
        rule: usize,
    },
    /// A rule cannot be evaluated at the point (zero to a negative power or an exponent over 4096).
    PointNotEvaluable {
        /// Index of the rule.
        rule: usize,
    },
    /// The derivative of a rule's difference (left side minus right side) does not reduce to zero.
    RuleIncompatible {
        /// Index of the rule.
        rule: usize,
        /// The variable of differentiation.
        var: String,
    },
    /// Rules `from` and `to` lie on a cycle (a right-hand-side monomial of one matches the next).
    RuleCycle {
        /// A rule on the cycle.
        from: usize,
        /// The next rule on the cycle.
        to: usize,
    },
    /// An exponent overflowed.
    Overflow,
    /// An intermediate polynomial would exceed the term limit.
    ResourceLimit,
    /// A rational was built with denominator zero.
    ZeroDenominator,
    /// A rule was built with an empty left side.
    EmptyRuleLeftSide,
    /// A coordinate name occurs twice.
    DuplicateCoordinate {
        /// The name.
        name: String,
    },
    /// A name is reserved (`i` is the imaginary unit, `t` is the time variable).
    ReservedName {
        /// The name.
        name: String,
    },
    /// A generator or coordinate name is not an ASCII identifier `[A-Za-z][A-Za-z0-9_]*`.
    InvalidName {
        /// The name.
        name: String,
    },
    /// A generator declaration listed a differentiation variable twice.
    DuplicateDerivative { generator: String, var: String },
    /// A built-in coordinate or time derivative disagrees with the coordinate basis.
    CoordinateDerivative { generator: String, var: String },
    /// A mutation or edit named a rule that does not exist.
    NoSuchRule {
        /// The index.
        index: usize,
    },
    /// A mutation or edit named a derivative entry that does not exist.
    NoSuchDerivative {
        /// The generator.
        generator: String,
        /// The variable.
        var: String,
    },
}

impl PresentationError {
    /// A short description for the output rows. Names inside it are written through
    /// [`json_safe`], so the text never contains a quote, a backslash or a control character
    /// and can be placed in a JSON string as it is.
    pub fn describe(&self) -> String {
        let n = |s: &str| json_safe(s);
        match self {
            PresentationError::MissingDerivative { generator, var } => {
                format!("missing_derivative:{}:{}", n(generator), n(var))
            }
            PresentationError::UnknownGenerator { generator, place } => {
                format!("unknown_generator:{}:{}", n(generator), n(place))
            }
            PresentationError::IncompletePoint { name } => format!("incomplete_point:{}", n(name)),
            PresentationError::PointViolatesRule { rule } => format!("point_violates_rule:{}", rule),
            PresentationError::PointNotEvaluable { rule } => format!("point_not_evaluable:{}", rule),
            PresentationError::RuleIncompatible { rule, var } => format!("rule_incompatible:{}:{}", rule, n(var)),
            PresentationError::RuleCycle { from, to } => format!("rule_cycle:{}:{}", from, to),
            PresentationError::Overflow => "overflow".to_string(),
            PresentationError::ResourceLimit => "resource_limit".to_string(),
            PresentationError::ZeroDenominator => "zero_denominator".to_string(),
            PresentationError::EmptyRuleLeftSide => "empty_rule_left_side".to_string(),
            PresentationError::DuplicateCoordinate { name } => format!("duplicate_coordinate:{}", n(name)),
            PresentationError::ReservedName { name } => format!("reserved_name:{}", n(name)),
            PresentationError::InvalidName { name } => format!("invalid_name:{}", n(name)),
            PresentationError::NoSuchRule { index } => format!("no_such_rule:{}", index),
            PresentationError::DuplicateDerivative { generator, var } =>
                format!("duplicate_derivative:{}:{}", n(generator), n(var)),
            PresentationError::CoordinateDerivative { generator, var } =>
                format!("coordinate_derivative:{}:{}", n(generator), n(var)),
            PresentationError::NoSuchDerivative { generator, var } => {
                format!("no_such_derivative:{}:{}", n(generator), n(var))
            }
        }
    }
}

/// The text with every character outside printable ASCII, and the quote and the backslash,
/// replaced by `~` followed by the hexadecimal code point (the tilde itself is replaced too), so
/// that the result needs no escaping in a JSON string.
pub fn json_safe(s: &str) -> String {
    let mut out = String::new();
    for c in s.chars() {
        if c.is_ascii_graphic() && c != '"' && c != '\\' && c != '~' || c == ' ' {
            out.push(c);
        } else {
            out.push_str(&format!("~{:x}~", c as u32));
        }
    }
    out
}

/// True for an ASCII identifier `[A-Za-z][A-Za-z0-9_]*`.
pub fn is_identifier(s: &str) -> bool {
    let mut chars = s.chars();
    match chars.next() {
        Some(c) if c.is_ascii_alphabetic() => chars.all(|c| c.is_ascii_alphanumeric() || c == '_'),
        _ => false,
    }
}

/// Why a polynomial could not be evaluated at a point.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvalError {
    /// A generator has no value.
    Unassigned(String),
    /// A generator with value zero occurs with a negative exponent.
    ZeroToNegativePower(String),
    /// An exponent exceeds 4096 in magnitude.
    ExponentTooLarge(String),
    /// The polynomial is poisoned (overflow, term limit or zero denominator).
    Poisoned,
}

/// A monomial: generator name to nonzero integer exponent (negative exponents allowed).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Default)]
pub struct Mono(BTreeMap<String, i64>);

impl Mono {
    /// The empty monomial, the constant 1.
    pub fn unit() -> Mono {
        Mono(BTreeMap::new())
    }

    /// The monomial with the given (generator, exponent) pairs; repeated generators add and
    /// zero exponents are dropped. Error: Overflow when an exponent overflows.
    pub fn from_pairs(pairs: &[(&str, i64)]) -> Result<Mono, PresentationError> {
        let mut out = Mono::unit();
        for (g, e) in pairs {
            let one = Mono(if *e == 0 { BTreeMap::new() } else { BTreeMap::from([((*g).to_string(), *e)]) });
            out = out.checked_mul(&one).ok_or(PresentationError::Overflow)?;
        }
        Ok(out)
    }

    /// The (generator, exponent) pairs, in generator order; no exponent is zero.
    pub fn exponents(&self) -> impl Iterator<Item = (&String, &i64)> {
        self.0.iter()
    }

    /// The exponent of a generator (0 when absent).
    pub fn exponent(&self, generator: &str) -> i64 {
        self.0.get(generator).copied().unwrap_or(0)
    }

    /// True for the constant monomial 1.
    pub fn is_unit(&self) -> bool {
        self.0.is_empty()
    }

    /// Product of two monomials (exponents add; zero exponents are dropped); `None` when an
    /// exponent overflows `i64`.
    pub fn checked_mul(&self, other: &Mono) -> Option<Mono> {
        let mut out = self.0.clone();
        for (g, e) in &other.0 {
            let n = out.get(g).copied().unwrap_or(0).checked_add(*e)?;
            if n == 0 {
                out.remove(g);
            } else {
                out.insert(g.clone(), n);
            }
        }
        Some(Mono(out))
    }
}

/// Cause of a poisoned polynomial.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
enum Poison {
    #[default]
    Clean,
    Overflow,
    ResourceLimit,
    ZeroDenominator,
}

impl Poison {
    fn error(self) -> Option<PresentationError> {
        match self {
            Poison::Clean => None,
            Poison::Overflow => Some(PresentationError::Overflow),
            Poison::ResourceLimit => Some(PresentationError::ResourceLimit),
            Poison::ZeroDenominator => Some(PresentationError::ZeroDenominator),
        }
    }

    /// The first poison, self before other.
    fn or(self, other: Poison) -> Poison {
        if self == Poison::Clean {
            other
        } else {
            self
        }
    }
}

/// A sparse Laurent polynomial: monomial to nonzero rational coefficient, and a poison cause
/// (set when an operation overflowed, hit the term limit or divided by zero; such a value is
/// never claimed zero).
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Poly {
    terms: BTreeMap<Mono, BigRational>,
    poison: Poison,
}

/// Rational from two machine integers. Error: ZeroDenominator when `d` is zero.
pub fn rat(n: i64, d: i64) -> Result<BigRational, PresentationError> {
    if d == 0 {
        return Err(PresentationError::ZeroDenominator);
    }
    Ok(BigRational::new(BigInt::from(n), BigInt::from(d)))
}

impl Poly {
    /// The zero polynomial.
    pub fn zero() -> Poly {
        Poly { terms: BTreeMap::new(), poison: Poison::Clean }
    }

    /// The constant 1.
    pub fn one() -> Poly {
        Poly::constant(BigRational::one())
    }

    /// A rational constant.
    pub fn constant(c: BigRational) -> Poly {
        Poly::term(Mono::unit(), c)
    }

    /// The integer constant n.
    pub fn int(n: i64) -> Poly {
        Poly::constant(BigRational::from(BigInt::from(n)))
    }

    /// The generator `name` to the power `e` (e may be negative).
    pub fn gen(name: &str, e: i64) -> Poly {
        let m = if e == 0 { Mono::unit() } else { Mono(BTreeMap::from([(name.to_string(), e)])) };
        Poly::term(m, BigRational::one())
    }

    /// A single term c * m (zero when c is zero).
    pub fn term(m: Mono, c: BigRational) -> Poly {
        let mut out = Poly::zero();
        out.add_term(m, c);
        out
    }

    /// True when there are no terms and the polynomial is not poisoned (literal zero, not a
    /// semantic test).
    pub fn is_empty(&self) -> bool {
        self.terms.is_empty() && self.poison == Poison::Clean
    }

    /// The error that poisoned this polynomial, if any.
    pub fn poison_error(&self) -> Option<PresentationError> {
        self.poison.error()
    }

    /// Number of terms.
    pub fn len(&self) -> usize {
        self.terms.len()
    }

    /// The terms, as (monomial, coefficient) in monomial order.
    pub fn terms(&self) -> impl Iterator<Item = (&Mono, &BigRational)> {
        self.terms.iter()
    }

    /// The monomials.
    pub fn monomials(&self) -> impl Iterator<Item = &Mono> {
        self.terms.keys()
    }

    /// The generators that occur, `i` excluded (the imaginary unit is built in).
    pub fn generators(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for m in self.terms.keys() {
            out.extend(m.0.keys().filter(|g| g.as_str() != "i").cloned());
        }
        out
    }

    fn add_term(&mut self, m: Mono, c: BigRational) {
        if c.is_zero() {
            return;
        }
        let remove = {
            let e = self.terms.entry(m.clone()).or_insert_with(BigRational::zero);
            *e += c;
            e.is_zero()
        };
        if remove {
            self.terms.remove(&m);
        }
    }

    fn poisoned_with(poison: Poison) -> Poly {
        Poly { terms: BTreeMap::new(), poison }
    }

    /// Sum; poisons with ResourceLimit above [`DEFAULT_TERM_LIMIT`] terms.
    pub fn add(&self, other: &Poly) -> Poly {
        match self.add_within(other, DEFAULT_TERM_LIMIT) {
            Ok(p) => p,
            Err(e) => Poly::poisoned_with(Poly::poison_of(&e, self.poison.or(other.poison))),
        }
    }

    fn poison_of(e: &PresentationError, inherited: Poison) -> Poison {
        if inherited != Poison::Clean {
            return inherited;
        }
        match e {
            PresentationError::Overflow => Poison::Overflow,
            PresentationError::ZeroDenominator => Poison::ZeroDenominator,
            _ => Poison::ResourceLimit,
        }
    }

    /// Negation.
    pub fn neg(&self) -> Poly {
        Poly {
            terms: self.terms.iter().map(|(m, c)| (m.clone(), -c.clone())).collect(),
            poison: self.poison,
        }
    }

    /// Difference (see [`Poly::add`]).
    pub fn sub(&self, other: &Poly) -> Poly {
        self.add(&other.neg())
    }

    /// Product; poisons with Overflow on an exponent overflow and with ResourceLimit above
    /// [`DEFAULT_TERM_LIMIT`] terms.
    pub fn mul(&self, other: &Poly) -> Poly {
        match self.mul_within(other, DEFAULT_TERM_LIMIT) {
            Ok(p) => p,
            Err(e) => Poly::poisoned_with(Poly::poison_of(&e, self.poison.or(other.poison))),
        }
    }

    /// Sum with a term limit on the result and on every partial sum.
    pub fn add_within(&self, other: &Poly, limit: usize) -> Result<Poly, PresentationError> {
        if let Some(e) = self.poison.or(other.poison).error() {
            return Err(e);
        }
        let mut out = self.clone();
        if out.terms.len() > limit {
            return Err(PresentationError::ResourceLimit);
        }
        for (m, c) in &other.terms {
            out.add_term(m.clone(), c.clone());
            if out.terms.len() > limit {
                return Err(PresentationError::ResourceLimit);
            }
        }
        Ok(out)
    }

    /// Product with a term limit checked while the product is accumulated.
    pub fn mul_within(&self, other: &Poly, limit: usize) -> Result<Poly, PresentationError> {
        if let Some(e) = self.poison.or(other.poison).error() {
            return Err(e);
        }
        let mut out = Poly::zero();
        for (m1, c1) in &self.terms {
            for (m2, c2) in &other.terms {
                let m = m1.checked_mul(m2).ok_or(PresentationError::Overflow)?;
                out.add_term(m, c1 * c2);
                if out.terms.len() > limit {
                    return Err(PresentationError::ResourceLimit);
                }
            }
        }
        Ok(out)
    }

    /// Multiplication by a rational.
    pub fn scale(&self, c: &BigRational) -> Poly {
        if c.is_zero() {
            return Poly { terms: BTreeMap::new(), poison: self.poison };
        }
        Poly { terms: self.terms.iter().map(|(m, k)| (m.clone(), k * c)).collect(), poison: self.poison }
    }

    /// Multiplication by the rational n/d; a zero `d` poisons the result (ZeroDenominator).
    pub fn frac(&self, n: i64, d: i64) -> Poly {
        match rat(n, d) {
            Ok(c) => self.scale(&c),
            Err(_) => Poly::poisoned_with(self.poison.or(Poison::ZeroDenominator)),
        }
    }

    /// The work size used by the budgets: one plus, per term, one plus the generators of its
    /// monomial plus the 64-bit words of its coefficient's numerator and denominator.
    fn work_size(&self) -> usize {
        self.terms.iter().fold(1usize, |acc, (m, c)| {
            let words = usize::try_from((c.numer().bits() + c.denom().bits()) / 64).unwrap_or(usize::MAX);
            acc.saturating_add(words.saturating_add(m.0.len()).saturating_add(1))
        })
    }

    /// Nonnegative integer power by repeated product, with a term limit on every product and a
    /// work budget: each multiplication is charged (work size of the running product times work
    /// size of `self`) before it is done, and the call stops with ResourceLimit when the total
    /// passes `work_limit`. Errors: the poison of `self` (for every `n`, zero included),
    /// ResourceLimit for `n` above [`MAX_POWER`], the work budget or the term limit, Overflow.
    pub fn pow_within(&self, n: u32, term_limit: usize, work_limit: usize) -> Result<Poly, PresentationError> {
        if let Some(e) = self.poison.error() {
            return Err(e);
        }
        if n > MAX_POWER {
            return Err(PresentationError::ResourceLimit);
        }
        let base = self.work_size();
        let mut acc = Poly::one();
        let mut work = 0usize;
        for _ in 0..n {
            work = work.saturating_add(acc.work_size().saturating_mul(base));
            if work > work_limit {
                return Err(PresentationError::ResourceLimit);
            }
            acc = acc.mul_within(self, term_limit)?;
        }
        Ok(acc)
    }

    /// Nonnegative integer power ([`Poly::pow_within`] at the default term limit and work
    /// limit); a failure poisons the result, and a poisoned `self` gives its own poison for every
    /// `n`, zero included.
    pub fn pow(&self, n: u32) -> Poly {
        match self.pow_within(n, DEFAULT_TERM_LIMIT, DEFAULT_WORK_LIMIT) {
            Ok(p) => p,
            Err(e) => Poly::poisoned_with(Poly::poison_of(&e, self.poison)),
        }
    }

    /// Sum of a list of polynomials (bounded like [`Poly::add`]).
    pub fn sum(items: &[Poly]) -> Poly {
        items.iter().fold(Poly::zero(), |acc, p| acc.add(p))
    }

    /// Evaluate at a rational assignment of every generator except `i`; the generator `i`
    /// (the imaginary unit) is evaluated exactly, giving (real part, imaginary part).
    pub fn eval_complex(&self, at: &BTreeMap<String, BigRational>) -> Result<(BigRational, BigRational), EvalError> {
        if self.poison != Poison::Clean {
            return Err(EvalError::Poisoned);
        }
        let mut re = BigRational::zero();
        let mut im = BigRational::zero();
        for (m, c) in &self.terms {
            let (v, ipow) = eval_term(m, c, at)?;
            match ipow.rem_euclid(4) {
                0 => re += v,
                1 => im += v,
                2 => re -= v,
                _ => im -= v,
            }
        }
        Ok((re, im))
    }
}

/// The value of one term without its power of `i`, and that power.
fn eval_term(
    m: &Mono,
    c: &BigRational,
    at: &BTreeMap<String, BigRational>,
) -> Result<(BigRational, i64), EvalError> {
    let mut v = c.clone();
    let mut ipow = 0i64;
    for (g, e) in &m.0 {
        if g == "i" {
            ipow = *e;
            continue;
        }
        let base = at.get(g).ok_or_else(|| EvalError::Unassigned(g.clone()))?;
        v = apply_power(v, base, *e, g)?;
    }
    Ok((v, ipow))
}

fn apply_power(v: BigRational, base: &BigRational, e: i64, name: &str) -> Result<BigRational, EvalError> {
    if base.is_zero() && e < 0 {
        return Err(EvalError::ZeroToNegativePower(name.to_string()));
    }
    if e.unsigned_abs() > 4096 {
        return Err(EvalError::ExponentTooLarge(name.to_string()));
    }
    let mut p = BigRational::one();
    for _ in 0..e.unsigned_abs() {
        p *= base.clone();
    }
    Ok(if e >= 0 { v * p } else { v / p })
}

/// A rewrite rule `lhs -> rhs`: the monomial `lhs` equals the polynomial `rhs` in the
/// presented function. It applies to a monomial `m` when, for each generator of `lhs`,
/// the exponent in `m` has the same sign and at least the magnitude of the exponent in `lhs`.
/// The left side is never empty (an empty left side would match every monomial).
#[derive(Clone, Debug)]
pub struct Rule {
    lhs: Mono,
    rhs: Poly,
}

impl Rule {
    /// A rule. Error: EmptyRuleLeftSide when the left side is the constant monomial.
    pub fn new(lhs: Mono, rhs: Poly) -> Result<Rule, PresentationError> {
        if lhs.is_unit() {
            Err(PresentationError::EmptyRuleLeftSide)
        } else {
            Ok(Rule { lhs, rhs })
        }
    }

    /// The left side.
    pub fn lhs(&self) -> &Mono {
        &self.lhs
    }

    /// The right side.
    pub fn rhs(&self) -> &Poly {
        &self.rhs
    }

    /// The polynomial `lhs - rhs`, which vanishes on the presented function.
    pub fn defect(&self) -> Poly {
        Poly::term(self.lhs.clone(), BigRational::one()).sub(&self.rhs)
    }
}

/// Why a normal form was not reached.
#[derive(Debug, PartialEq, Eq)]
pub enum RewriteError {
    /// The step limit was reached; the expression is not claimed to be zero.
    StepLimit,
    /// An exponent overflowed (or the input was poisoned); the expression is not claimed to be zero.
    Overflow,
    /// An intermediate polynomial exceeded the term limit.
    ResourceLimit,
}

/// Outcome of a zero test.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The normal form is the empty sum.
    Zero,
    /// The normal form is not empty (carried). This is not a proof that the function is
    /// nonzero (the rules may be incomplete); a case supplies a witness point for that.
    NotReducedToZero(Poly),
    /// The step limit was reached; nothing is claimed.
    Undecided,
    /// An exponent overflowed or the input was poisoned; nothing is claimed.
    Overflow,
    /// The term limit was exceeded; nothing is claimed.
    ResourceLimit,
}

/// A rewrite system: the rules are applied until no rule applies.
#[derive(Clone, Debug)]
pub struct Rewrites {
    rules: Vec<Rule>,
    step_limit: usize,
    term_limit: usize,
    work_limit: usize,
}

impl Default for Rewrites {
    fn default() -> Rewrites {
        Rewrites::new()
    }
}

fn to_rewrite_error(e: PresentationError) -> RewriteError {
    match e {
        PresentationError::ResourceLimit => RewriteError::ResourceLimit,
        _ => RewriteError::Overflow,
    }
}

impl Rewrites {
    /// An empty rewrite system with the default limits.
    pub fn new() -> Rewrites {
        Rewrites {
            rules: Vec::new(),
            step_limit: DEFAULT_STEP_LIMIT,
            term_limit: DEFAULT_TERM_LIMIT,
            work_limit: DEFAULT_WORK_LIMIT,
        }
    }

    /// Set the maximum number of rule applications before the answer is [`Verdict::Undecided`].
    pub fn set_step_limit(&mut self, limit: usize) {
        self.step_limit = limit;
    }

    /// Set the total work budget of one normal form (see [`DEFAULT_WORK_LIMIT`]).
    pub fn set_work_limit(&mut self, limit: usize) {
        self.work_limit = limit;
    }

    /// Set the maximum number of terms of any intermediate polynomial while rewriting.
    pub fn set_term_limit(&mut self, limit: usize) {
        self.term_limit = limit;
    }

    /// The term limit.
    pub fn term_limit(&self) -> usize {
        self.term_limit
    }

    /// The work budget of one normal form.
    pub fn work_limit(&self) -> usize {
        self.work_limit
    }

    /// Add `lhs -> rhs`, where `lhs` is given as (generator, exponent) pairs. Errors:
    /// EmptyRuleLeftSide, or Overflow when an exponent overflows.
    pub fn rule(&mut self, lhs: &[(&str, i64)], rhs: Poly) -> Result<(), PresentationError> {
        let rule = Rule::new(Mono::from_pairs(lhs)?, rhs)?;
        self.rules.push(rule);
        Ok(())
    }

    /// The rules, in order.
    pub fn rules(&self) -> &[Rule] {
        &self.rules
    }

    /// Remove and return rule `index`. Error: NoSuchRule.
    pub fn remove_rule(&mut self, index: usize) -> Result<Rule, PresentationError> {
        if index < self.rules.len() {
            Ok(self.rules.remove(index))
        } else {
            Err(PresentationError::NoSuchRule { index })
        }
    }

    /// Replace the right side of rule `index`. Error: NoSuchRule.
    pub fn replace_rhs(&mut self, index: usize, rhs: Poly) -> Result<(), PresentationError> {
        match self.rules.get_mut(index) {
            Some(r) => {
                r.rhs = rhs;
                Ok(())
            }
            None => Err(PresentationError::NoSuchRule { index }),
        }
    }

    /// The monomial `m / l` when `l` matches `m` (`None` when it does not match).
    fn quotient(m: &Mono, l: &Mono) -> Option<Mono> {
        let mut out = m.0.clone();
        for (g, e) in &l.0 {
            let f = m.0.get(g).copied().unwrap_or(0);
            if f == 0 || f.signum() != e.signum() || f.unsigned_abs() < e.unsigned_abs() {
                return None;
            }
            // Same sign and |f| >= |e|, so the difference cannot overflow.
            let n = f - e;
            if n == 0 {
                out.remove(g);
            } else {
                out.insert(g.clone(), n);
            }
        }
        Some(Mono(out))
    }

    /// Whether `rule` matches the monomial `m`.
    pub fn matches(rule: &Rule, m: &Mono) -> bool {
        Rewrites::quotient(m, &rule.lhs).is_some()
    }

    /// The first (monomial, coefficient, quotient, rule) that a rule matches.
    fn first_match(&self, cur: &Poly) -> Option<(Mono, BigRational, Mono, &Rule)> {
        for (m, c) in &cur.terms {
            for r in &self.rules {
                if let Some(q) = Rewrites::quotient(m, &r.lhs) {
                    return Some((m.clone(), c.clone(), q, r));
                }
            }
        }
        None
    }

    /// Apply one rewrite step to `cur` within the term limit.
    fn step(&self, cur: &Poly, m: Mono, c: BigRational, q: Mono, rule: &Rule) -> Result<Poly, RewriteError> {
        let mut next = cur.clone();
        next.add_term(m, -c.clone());
        let repl = Poly::term(q, c).mul_within(&rule.rhs, self.term_limit).map_err(to_rewrite_error)?;
        next.add_within(&repl, self.term_limit).map_err(to_rewrite_error)
    }

    /// Apply the rules until none applies, within the step limit, the term limit and the work
    /// budget. Errors: StepLimit, ResourceLimit (term limit, work budget or a ResourceLimit
    /// poison), Overflow (an exponent overflow or another poison).
    pub fn normal_form(&self, p: &Poly) -> Result<Poly, RewriteError> {
        if let Some(e) = p.poison.error() {
            return Err(to_rewrite_error(e));
        }
        if p.terms.len() > self.term_limit {
            return Err(RewriteError::ResourceLimit);
        }
        let mut cur = p.clone();
        let mut work = 0usize;
        for _ in 0..=self.step_limit {
            work = work.saturating_add(cur.work_size().saturating_mul(self.rules.len() + 1));
            if work > self.work_limit {
                return Err(RewriteError::ResourceLimit);
            }
            match self.first_match(&cur) {
                None => return Ok(cur),
                Some((m, c, q, rule)) => cur = self.step(&cur, m, c, q, rule)?,
            }
        }
        Err(RewriteError::StepLimit)
    }

    /// Typed zero test.
    pub fn decide(&self, p: &Poly) -> Verdict {
        match self.normal_form(p) {
            Ok(n) if n.is_empty() => Verdict::Zero,
            Ok(n) => Verdict::NotReducedToZero(n),
            Err(RewriteError::StepLimit) => Verdict::Undecided,
            Err(RewriteError::Overflow) => Verdict::Overflow,
            Err(RewriteError::ResourceLimit) => Verdict::ResourceLimit,
        }
    }

    /// `true` only when [`Rewrites::decide`] is [`Verdict::Zero`].
    pub fn is_zero(&self, p: &Poly) -> bool {
        self.decide(p) == Verdict::Zero
    }
}

/// Derivation table: the derivative of each generator with respect to each variable.
/// A generator with no entry for a requested variable is an error, not a constant.
#[derive(Clone, Debug)]
pub struct Derivations {
    table: BTreeMap<(String, String), Poly>,
    term_limit: usize,
}

impl Default for Derivations {
    fn default() -> Derivations {
        Derivations::new()
    }
}

impl Derivations {
    /// An empty table with the default term limit.
    pub fn new() -> Derivations {
        Derivations { table: BTreeMap::new(), term_limit: DEFAULT_TERM_LIMIT }
    }

    /// Set the maximum number of terms of any intermediate polynomial while differentiating.
    pub fn set_term_limit(&mut self, limit: usize) {
        self.term_limit = limit;
    }

    /// The term limit.
    pub fn term_limit(&self) -> usize {
        self.term_limit
    }

    /// Set D_var(generator) = value.
    pub fn set(&mut self, generator: &str, var: &str, value: Poly) {
        self.table.insert((generator.to_string(), var.to_string()), value);
    }

    /// The stored derivative D_var(generator), if any.
    pub fn get(&self, generator: &str, var: &str) -> Option<&Poly> {
        self.table.get(&(generator.to_string(), var.to_string()))
    }

    /// Every generator that has at least one table entry.
    pub fn declared_generators(&self) -> BTreeSet<String> {
        self.table.keys().map(|(g, _)| g.clone()).collect()
    }

    /// Every stored entry, as (generator, variable, value).
    pub fn entries(&self) -> impl Iterator<Item = (&String, &String, &Poly)> {
        self.table.iter().map(|((g, v), p)| (g, v, p))
    }

    /// The derivative of one term, summed into `out`.
    fn add_term_derivative(&self, out: Poly, m: &Mono, c: &BigRational, var: &str) -> Result<Poly, PresentationError> {
        let mut acc = out;
        for (g, e) in &m.0 {
            if g == "i" {
                continue;
            }
            let dg = self.get(g, var).ok_or_else(|| PresentationError::MissingDerivative {
                generator: g.clone(),
                var: var.to_string(),
            })?;
            let n = e.checked_sub(1).ok_or(PresentationError::Overflow)?;
            let mut rest = m.0.clone();
            if n == 0 {
                rest.remove(g);
            } else {
                rest.insert(g.clone(), n);
            }
            let factor = Poly::term(Mono(rest), c * BigRational::from(BigInt::from(*e)));
            acc = acc.add_within(&factor.mul_within(dg, self.term_limit)?, self.term_limit)?;
        }
        Ok(acc)
    }

    /// Derivative of a polynomial by the Leibniz rule, D(g^e) = e g^(e-1) D(g), valid for
    /// negative integer e. The imaginary unit `i` is constant. Errors: a generator with no
    /// table entry for `var` (MissingDerivative), exponent overflow or a poisoned input
    /// (Overflow, ResourceLimit, ZeroDenominator), or an intermediate polynomial above the
    /// term limit (ResourceLimit).
    pub fn d(&self, p: &Poly, var: &str) -> Result<Poly, PresentationError> {
        if let Some(e) = p.poison.error() {
            return Err(e);
        }
        let mut out = Poly::zero();
        for (m, c) in &p.terms {
            out = self.add_term_derivative(out, m, c, var)?;
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn r(n: i64, d: i64) -> BigRational {
        rat(n, d).unwrap()
    }

    #[test]
    fn laurent_arithmetic_is_exact() {
        let x = Poly::gen("x", 1);
        let xi = Poly::gen("x", -1);
        assert_eq!(x.mul(&xi), Poly::one());
        assert!(x.sub(&x).is_empty());
        let half = Poly::constant(r(1, 2));
        assert_eq!(half.add(&half), Poly::one());
    }

    #[test]
    fn zero_denominator_is_typed() {
        assert_eq!(rat(1, 0), Err(PresentationError::ZeroDenominator));
        let p = Poly::gen("x", 1).frac(1, 0);
        assert_eq!(p.poison_error(), Some(PresentationError::ZeroDenominator));
        assert!(!p.is_empty());
        assert_eq!(Rewrites::new().decide(&p), Verdict::Overflow);
        assert_eq!(p.eval_complex(&BTreeMap::new()), Err(EvalError::Poisoned));
    }

    #[test]
    fn invariants_hold_through_the_api() {
        assert_eq!(Mono::from_pairs(&[("x", 0)]).unwrap(), Mono::unit());
        assert_eq!(Mono::from_pairs(&[("x", 2), ("x", -2)]).unwrap(), Mono::unit());
        assert_eq!(Poly::gen("x", 0), Poly::one());
        assert!(Poly::constant(r(0, 1)).is_empty());
        assert_eq!(Poly::gen("x", 1).scale(&r(0, 1)), Poly::zero());
        assert_eq!(Rule::new(Mono::unit(), Poly::one()).err(), Some(PresentationError::EmptyRuleLeftSide));
        let mut rw = Rewrites::new();
        assert_eq!(rw.rule(&[], Poly::one()), Err(PresentationError::EmptyRuleLeftSide));
        assert_eq!(rw.rule(&[("x", 0)], Poly::one()), Err(PresentationError::EmptyRuleLeftSide));
        assert!(rw.rules().is_empty());
        assert_eq!(Mono::from_pairs(&[("x", i64::MAX), ("x", 1)]), Err(PresentationError::Overflow));
        assert_eq!(rw.remove_rule(0).err(), Some(PresentationError::NoSuchRule { index: 0 }));
        assert_eq!(rw.replace_rhs(3, Poly::one()), Err(PresentationError::NoSuchRule { index: 3 }));
    }

    #[test]
    fn evaluation_errors_are_distinct() {
        let at: BTreeMap<String, BigRational> =
            BTreeMap::from([("x".to_string(), r(0, 1)), ("y".to_string(), r(2, 1))]);
        assert_eq!(Poly::gen("z", 1).eval_complex(&at), Err(EvalError::Unassigned("z".into())));
        assert_eq!(Poly::gen("x", -1).eval_complex(&at), Err(EvalError::ZeroToNegativePower("x".into())));
        assert_eq!(Poly::gen("y", 5000).eval_complex(&at), Err(EvalError::ExponentTooLarge("y".into())));
        assert_eq!(Poly::gen("y", 2).eval_complex(&at), Ok((r(4, 1), r(0, 1))));
    }

    #[test]
    fn derivation_of_negative_power() {
        let mut d = Derivations::new();
        d.set("r", "x", Poly::gen("x", 1).mul(&Poly::gen("r", -1)));
        d.set("x", "x", Poly::one());
        let got = d.d(&Poly::gen("r", -1), "x").unwrap();
        assert_eq!(got, Poly::gen("x", 1).mul(&Poly::gen("r", -3)).neg());
    }

    #[test]
    fn missing_derivative_is_an_error_not_zero() {
        let mut d = Derivations::new();
        d.set("x", "x", Poly::one());
        assert_eq!(
            d.d(&Poly::gen("y", 1), "x"),
            Err(PresentationError::MissingDerivative { generator: "y".into(), var: "x".into() })
        );
        assert_eq!(
            d.d(&Poly::gen("x", 1), "t"),
            Err(PresentationError::MissingDerivative { generator: "x".into(), var: "t".into() })
        );
        assert_eq!(d.d(&Poly::gen("i", 1), "x"), Ok(Poly::zero()));
    }

    #[test]
    fn rewrite_is_sign_aware() {
        let mut rw = Rewrites::new();
        rw.rule(&[("i", 2)], Poly::int(-1)).unwrap();
        let i3 = Poly::gen("i", 3);
        assert_eq!(rw.normal_form(&i3).unwrap(), Poly::gen("i", 1).neg());
        let ineg = Poly::gen("i", -1);
        assert_eq!(rw.normal_form(&ineg).unwrap(), ineg);
    }

    #[test]
    fn step_limit_gives_undecided_not_zero() {
        let mut rw = Rewrites::new();
        rw.set_step_limit(50);
        rw.rule(&[("x", 1)], Poly::gen("x", 2)).unwrap();
        assert_eq!(rw.decide(&Poly::gen("x", 1)), Verdict::Undecided);
        assert!(!rw.is_zero(&Poly::gen("x", 1)));
        let p = Poly::gen("x", 1).sub(&Poly::gen("x", 1));
        assert_eq!(rw.decide(&p), Verdict::Zero);
    }

    #[test]
    fn rule_that_passes_the_order_check_can_still_not_terminate() {
        // x y -> x^2 + y^2: the right side contains no monomial the rule matches, yet
        // rewriting x^2 y^2 never ends. Only the step limit stops it.
        let mut rw = Rewrites::new();
        rw.set_step_limit(300);
        rw.rule(&[("x", 1), ("y", 1)], Poly::gen("x", 2).add(&Poly::gen("y", 2))).unwrap();
        let p = Poly::gen("x", 2).mul(&Poly::gen("y", 2));
        assert_eq!(rw.decide(&p), Verdict::Undecided);
    }

    #[test]
    fn term_limit_is_typed_in_rewriting_products_and_derivatives() {
        let big = Poly::sum(&[Poly::gen("a", 1), Poly::gen("b", 1), Poly::gen("c", 1)]);
        let mut rw = Rewrites::new();
        rw.set_term_limit(2);
        assert_eq!(rw.decide(&big), Verdict::ResourceLimit);
        assert!(!rw.is_zero(&big));
        let mut rw2 = Rewrites::new();
        rw2.set_term_limit(2);
        rw2.rule(&[("x", 1)], big.clone()).unwrap();
        assert_eq!(rw2.decide(&Poly::gen("x", 1)), Verdict::ResourceLimit);
        assert_eq!(big.mul_within(&big, 5), Err(PresentationError::ResourceLimit));
        assert!(big.mul_within(&big, 6).is_ok());
        assert_eq!(big.add_within(&Poly::gen("d", 1), 3), Err(PresentationError::ResourceLimit));
        let mut d = Derivations::new();
        d.set_term_limit(2);
        d.set("x", "x", big);
        assert_eq!(d.d(&Poly::gen("x", 1), "x"), Err(PresentationError::ResourceLimit));
    }

    #[test]
    fn infix_operations_are_bounded_and_poison() {
        // 317 * 317 = 100489 distinct monomials, above DEFAULT_TERM_LIMIT = 100000.
        let n = 317;
        let mut a = Poly::zero();
        for i in 0..n {
            a = a.add(&Poly::gen(&format!("g{}", i), 1));
        }
        let mut b = Poly::zero();
        for i in 0..n {
            b = b.add(&Poly::gen(&format!("h{}", i), 1));
        }
        assert!(a.poison_error().is_none() && b.poison_error().is_none());
        let p = a.mul(&b);
        assert_eq!(p.poison_error(), Some(PresentationError::ResourceLimit));
        assert_eq!(Rewrites::new().decide(&p), Verdict::ResourceLimit);
    }

    #[test]
    fn exponent_overflow_is_typed_and_poisons() {
        let big = Poly::gen("x", i64::MAX);
        let p = big.mul(&Poly::gen("x", 1));
        assert_eq!(p.poison_error(), Some(PresentationError::Overflow));
        assert!(!p.is_empty());
        let rw = Rewrites::new();
        assert_eq!(rw.decide(&p), Verdict::Overflow);
        assert_eq!(rw.decide(&p.sub(&p)), Verdict::Overflow);
        assert!(!rw.is_zero(&p.sub(&p)));
        assert_eq!(p.eval_complex(&BTreeMap::new()), Err(EvalError::Poisoned));
        let low = Poly::gen("x", i64::MIN).mul(&Poly::gen("x", -1));
        assert_eq!(low.poison_error(), Some(PresentationError::Overflow));
        let mut d = Derivations::new();
        d.set("x", "x", Poly::one());
        assert_eq!(d.d(&Poly::gen("x", i64::MIN), "x"), Err(PresentationError::Overflow));
        assert_eq!(d.d(&p, "x"), Err(PresentationError::Overflow));
        assert_eq!(big.mul_within(&Poly::gen("x", 1), 10), Err(PresentationError::Overflow));
    }

    #[test]
    fn neg_and_sub_preserve_poison_and_pow_is_bounded() {
        let p = Poly::gen("x", i64::MAX).mul(&Poly::gen("x", 1));
        assert_eq!(p.neg().poison_error(), Some(PresentationError::Overflow));
        assert_eq!(Poly::gen("y", 1).sub(&p).poison_error(), Some(PresentationError::Overflow));
        assert_eq!(p.sub(&Poly::gen("y", 1)).poison_error(), Some(PresentationError::Overflow));
        assert_eq!(p.scale(&r(2, 1)).poison_error(), Some(PresentationError::Overflow));
        assert_eq!(p.frac(2, 1).poison_error(), Some(PresentationError::Overflow));
        assert_eq!(p.scale(&r(0, 1)).poison_error(), Some(PresentationError::Overflow));
        assert!(!p.neg().is_empty());
        assert_eq!(Poly::gen("x", 1).pow(MAX_POWER + 1).poison_error(), Some(PresentationError::ResourceLimit));
        assert_eq!(Poly::gen("x", 1).pow(3), Poly::gen("x", 3));
        assert_eq!(Poly::gen("x", 1).pow(0), Poly::one());
    }

    #[test]
    fn the_imaginary_unit_evaluates_exactly() {
        let none: BTreeMap<String, BigRational> = BTreeMap::new();
        assert_eq!(Poly::gen("i", 1).eval_complex(&none), Ok((r(0, 1), r(1, 1))));
        assert_eq!(Poly::gen("i", 2).eval_complex(&none), Ok((r(-1, 1), r(0, 1))));
        assert_eq!(Poly::gen("i", 3).eval_complex(&none), Ok((r(0, 1), r(-1, 1))));
        assert_eq!(Poly::gen("i", 4).eval_complex(&none), Ok((r(1, 1), r(0, 1))));
        assert_eq!(Poly::gen("i", -1).eval_complex(&none), Ok((r(0, 1), r(-1, 1))));
        assert_eq!(Poly::gen("i", 1).scale(&r(3, 1)).eval_complex(&none), Ok((r(0, 1), r(3, 1))));
    }

    #[test]
    fn work_budget_is_exact_on_a_terminating_rewrite() {
        // x -> y on the polynomial x: the first pass costs work_size(x) * (rules + 1) =
        // (1 + (1 + 0 + 1)) * 2 = 6 units (one term, one generator, no coefficient word), the
        // second pass (on y, no match) costs 6 more. The budget is exactly 12 units.
        let build = |limit: usize| {
            let mut rw = Rewrites::new();
            rw.set_work_limit(limit);
            rw.rule(&[("x", 1)], Poly::gen("y", 1)).unwrap();
            rw
        };
        assert_eq!(build(12).normal_form(&Poly::gen("x", 1)), Ok(Poly::gen("y", 1)));
        assert_eq!(build(11).normal_form(&Poly::gen("x", 1)), Err(RewriteError::ResourceLimit));
        assert_eq!(build(11).decide(&Poly::gen("x", 1)), Verdict::ResourceLimit);
        // Generators count: x y -> z on x*y costs (1 + (1 + 0 + 2)) * 2 = 8 for the first pass
        // and 6 for the pass on z: 14 units.
        let mut rw = Rewrites::new();
        rw.set_work_limit(13);
        rw.rule(&[("x", 1), ("y", 1)], Poly::gen("z", 1)).unwrap();
        let xy = Poly::gen("x", 1).mul(&Poly::gen("y", 1));
        assert_eq!(rw.normal_form(&xy), Err(RewriteError::ResourceLimit));
        rw.set_work_limit(14);
        assert_eq!(rw.normal_form(&xy), Ok(Poly::gen("z", 1)));
        assert_eq!(DEFAULT_WORK_LIMIT, 200_000);
        assert_eq!(Rewrites::new().work_limit(), DEFAULT_WORK_LIMIT);
    }

    #[test]
    fn work_budget_counts_coefficient_words() {
        // 2^64 x -> 2^64 y: the coefficient has 65 + 1 bits (numerator and denominator), one
        // 64-bit word, so one pass costs (1 + (1 + 1 + 1)) * 2 = 8 units and two passes 16.
        let big = BigRational::from(BigInt::from(1u128 << 64));
        let start = Poly::term(Mono::from_pairs(&[("x", 1)]).unwrap(), big.clone());
        let mut rw = Rewrites::new();
        rw.rule(&[("x", 1)], Poly::gen("y", 1)).unwrap();
        rw.set_work_limit(16);
        assert_eq!(rw.normal_form(&start), Ok(Poly::term(Mono::from_pairs(&[("y", 1)]).unwrap(), big)));
        rw.set_work_limit(15);
        assert_eq!(rw.normal_form(&start), Err(RewriteError::ResourceLimit));
    }

    #[test]
    fn work_budget_stops_a_divergent_rewrite() {
        // x -> x^2 + x^3 never terminates and the polynomial grows; the budget answers with
        // ResourceLimit. The limit is small so the test is quick even if the budget code changes.
        let mut small = Rewrites::new();
        small.set_work_limit(2_000);
        small.rule(&[("x", 1)], Poly::gen("x", 2).add(&Poly::gen("x", 3))).unwrap();
        assert_eq!(small.decide(&Poly::gen("x", 1)), Verdict::ResourceLimit);
        let mut tiny = Rewrites::new();
        tiny.set_work_limit(10);
        tiny.rule(&[("x", 1)], Poly::gen("x", 2).add(&Poly::gen("x", 3))).unwrap();
        assert_eq!(tiny.decide(&Poly::gen("x", 1)), Verdict::ResourceLimit);
    }

    #[test]
    fn add_within_checks_the_size_of_the_first_summand() {
        let big = Poly::sum(&[Poly::gen("a", 1), Poly::gen("b", 1), Poly::gen("c", 1)]);
        assert_eq!(big.add_within(&Poly::zero(), 2), Err(PresentationError::ResourceLimit));
        assert_eq!(big.add_within(&Poly::zero(), 3), Ok(big.clone()));
    }

    #[test]
    fn a_poisoned_power_stays_poisoned_for_every_exponent() {
        let p = Poly::gen("x", i64::MAX).mul(&Poly::gen("x", 1));
        assert_eq!(p.poison_error(), Some(PresentationError::Overflow));
        for n in [0u32, 1, 2, MAX_POWER, MAX_POWER + 1] {
            assert_eq!(p.pow(n).poison_error(), Some(PresentationError::Overflow), "n = {}", n);
            assert_eq!(p.pow_within(n, 10, 10), Err(PresentationError::Overflow), "n = {}", n);
        }
        assert_eq!(Rewrites::new().decide(&p.pow(0).sub(&Poly::one())), Verdict::Overflow);
        assert!(!Rewrites::new().is_zero(&p.pow(0).sub(&Poly::one())));
        let z = Poly::gen("x", 1).frac(1, 0);
        assert_eq!(z.pow(0).poison_error(), Some(PresentationError::ZeroDenominator));
    }

    #[test]
    fn pow_is_charged_against_the_work_budget() {
        // (1 + x + y)^MAX_POWER is exact: 45 terms.
        let base = Poly::one().add(&Poly::gen("x", 1)).add(&Poly::gen("y", 1));
        let p = base.pow(MAX_POWER);
        assert!(p.poison_error().is_none());
        assert_eq!(p.len(), 45);
        assert_eq!(base.pow(2).len(), 6);
        // A wide base squared costs more than DEFAULT_WORK_LIMIT: ResourceLimit, quickly.
        let mut wide = Poly::zero();
        for k in 0..450 {
            wide = wide.add(&Poly::gen(&format!("g{}", k), 1));
        }
        assert_eq!(wide.pow(2).poison_error(), Some(PresentationError::ResourceLimit));
        assert_eq!(wide.pow_within(1, DEFAULT_TERM_LIMIT, DEFAULT_WORK_LIMIT), Ok(wide.clone()));
        // Exact accounting: base has work size 1 + (1) + (1 + 1) + (1 + 1) = 6 (the unit term has
        // no generator), the running product 1 has work size 2; the first multiplication costs 12.
        assert_eq!(base.pow_within(1, 100, 12), Ok(base.clone()));
        assert_eq!(base.pow_within(1, 100, 11), Err(PresentationError::ResourceLimit));
        assert_eq!(base.pow_within(MAX_POWER + 1, 100, usize::MAX), Err(PresentationError::ResourceLimit));
    }

    #[test]
    fn nonzero_normal_form_is_reported_with_the_form() {
        let rw = Rewrites::new();
        assert_eq!(rw.decide(&Poly::gen("x", 1)), Verdict::NotReducedToZero(Poly::gen("x", 1)));
        assert!(!rw.is_zero(&Poly::gen("x", 1)));
        assert!(rw.is_zero(&Poly::zero()));
    }
}
