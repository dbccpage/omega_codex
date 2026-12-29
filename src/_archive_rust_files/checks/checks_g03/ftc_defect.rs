//! Discretization defect carriers: Result(a) = value + E(a) with |E(a)| <= C a^p.
//!
//! What is computed (exact rationals throughout).
//!  1. Carriers. A carrier holds a discrete value (an interval), a spacing a > 0, an order
//!     p >= 1, a declared constant C >= 0 and a declared observable; its continuum enclosure
//!     is the discrete interval widened by C a^p. Mesh refinement takes a coarse and a finer
//!     carrier of the same order and the same observable, requires the two enclosures to
//!     meet and returns their intersection. The observable is the common-referent premise:
//!     two valid carriers of different values, e.g. [-1, 1] about 0 and [1, 3] about 2, meet
//!     in {1}, which contains neither value, so refinement refuses carriers whose observables
//!     differ. Equal names are a declaration, not a demonstration that two carriers concern
//!     the same quantity. Trapezoid carriers do not use names: their observable is a
//!     `PolynomialIntegral`, the integrand by its exact coefficients, and the rule evaluates
//!     that polynomial. A carrier's fields are private and fixed at construction; a
//!     solver-made carrier records the inputs it was computed from, and `refine` re-derives
//!     it from them and refuses a carrier that differs, or whose declared M2 is below |f''|
//!     at a grid point. Evidence is computed: CERTIFIED only when made by
//!     `trapezoid_certified` (M2 is the polynomial's own bound), DECLARED otherwise. `refine`
//!     returns a `Refined` whose evidence is the weaker of its two inputs.
//!  2. Trapezoid rule on [0, 1], C = M2 / 12 with M2 a bound on |f''|.
//!     `trapezoid_certified` uses M2 = sum_{j>=2} j (j-1) |c_j|, a bound on |f''| over [0, 1]
//!     since 0 <= x^(j-2) <= 1 there.
//!     - f(x) = x^2, M2 = 2: the error T_N - 1/3 equals h^2 / 6 exactly for N = 1..64, so
//!       the enclosure contains 1/3 and is tight (1/3 is its lower end).
//!     - f(x) = x^3, M2 = 6: the error equals h^2 / 4, inside the bound h^2 / 2.
//!     - f(x) = x^4, M2 = 12: the enclosure contains 1/5 for N = 1..64.
//!
//! Negative cases, each must be refused: an understated constant (M2 = 1 for x^2) misses
//! 1/3 and its refinement from N = 1 to N = 4 is refused; a non-positive spacing, an order
//! 0, a negative constant, an empty observable name, and a "coarse" carrier finer than the
//! "fine" one; carriers of different orders; carriers of different observables; n = 0; a
//! carrier assembled without the construction checks (retargeted to another polynomial); a
//! hand-made carrier claiming trapezoid inputs; a declared M2 relabelled as certified; a
//! false M2 labelled certified.
//!
//! Source: atlas/finite_to_continuum/code/discretization_defect.py (carrier, mesh
//! refinement, trapezoid solver). Not carried: Discrete1DHamiltonianSolver.
//!
//! Bound: N in 1..64 and the polynomials listed.
//!
//! A pass shows: on the listed cases, the defect algebra is sound when the declared constant
//! is a true bound, and is refused or wrong when it is not. A pass does not show: that a
//! declared constant is true for any other observable (OWED: declared regularity), or any
//! continuum limit.
//!
//! Against the Python original: entries that were refused there for being a binary
//! approximation, a bool, or an anonymous function cannot be written with these types, and
//! field assignment is ruled out by privacy, so those refusals are not counted here.

use crate::pyjson::J;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeMap;

pub type Rat = BigRational;
pub const LABEL: &str = "FINITE_COMPUTATION";
pub const BOUND: &str =
    "trapezoid N = 1..64 on x^2, x^3, x^4, and x^3 - x^2 with certified M2; refinement chain N = 1, 2, 4, ..., 64";

pub fn f(a: i64, b: i64) -> Rat {
    Rat::new(BigInt::from(a), BigInt::from(b))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DefectError(pub String);

fn refuse<T>(msg: impl Into<String>) -> Result<T, DefectError> {
    Err(DefectError(msg.into()))
}

/// Closed rational interval [lo, hi] with lo <= hi.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Interval {
    lo: Rat,
    hi: Rat,
}

impl Interval {
    pub fn new(lo: Rat, hi: Rat) -> Result<Interval, DefectError> {
        if lo > hi {
            return refuse(format!("lower bound {lo} exceeds upper bound {hi}"));
        }
        Ok(Interval { lo, hi })
    }
    pub fn point(x: Rat) -> Interval {
        Interval { lo: x.clone(), hi: x }
    }
    pub fn lo(&self) -> &Rat {
        &self.lo
    }
    pub fn hi(&self) -> &Rat {
        &self.hi
    }
    pub fn contains(&self, x: &Rat) -> bool {
        &self.lo <= x && x <= &self.hi
    }
    pub fn intersects(&self, other: &Interval) -> bool {
        !(self.hi < other.lo || other.hi < self.lo)
    }
    pub fn intersect(&self, other: &Interval) -> Result<Interval, DefectError> {
        if !self.intersects(other) {
            return refuse(format!("{self:?} and {other:?} are disjoint"));
        }
        Interval::new(self.lo.clone().max(other.lo.clone()), self.hi.clone().min(other.hi.clone()))
    }
    fn widened(&self, by: &Rat) -> Interval {
        Interval { lo: &self.lo - by, hi: &self.hi + by }
    }
}

/// The observable: the integral over [0, 1] of the polynomial sum_j c_j x^j. Trailing zero
/// coefficients are dropped, so two specifications are equal exactly when they denote the
/// same polynomial.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PolynomialIntegral {
    coeffs: Vec<Rat>,
}

impl PolynomialIntegral {
    pub fn new(coeffs: &[Rat]) -> Result<PolynomialIntegral, DefectError> {
        let mut cs = coeffs.to_vec();
        while cs.last().is_some_and(Zero::is_zero) {
            cs.pop();
        }
        if cs.is_empty() {
            return refuse("the zero polynomial is not an observable here");
        }
        Ok(PolynomialIntegral { coeffs: cs })
    }
    pub fn from_ints(coeffs: &[i64]) -> Result<PolynomialIntegral, DefectError> {
        PolynomialIntegral::new(&coeffs.iter().map(|&c| f(c, 1)).collect::<Vec<_>>())
    }
    pub fn coeffs(&self) -> &[Rat] {
        &self.coeffs
    }
    pub fn eval(&self, x: &Rat) -> Rat {
        self.coeffs.iter().rev().fold(Rat::zero(), |acc, c| acc * x + c)
    }
    /// A bound on |f''| over [0, 1]: sum_{j >= 2} j (j - 1) |c_j|. It may exceed sup |f''|.
    pub fn m2_bound(&self) -> Rat {
        self.coeffs
            .iter()
            .enumerate()
            .skip(2)
            .fold(Rat::zero(), |acc, (j, c)| acc + f((j * (j - 1)) as i64, 1) * c.abs())
    }
    pub fn second_derivative(&self, x: &Rat) -> Rat {
        (2..self.coeffs.len()).rev().fold(Rat::zero(), |acc, j| acc * x + f((j * (j - 1)) as i64, 1) * &self.coeffs[j])
    }
    /// max |f''| over x = 0, 1/8, ..., 1: a lower bound on sup |f''|, so a smaller M2 is false.
    pub fn m2_refuting_floor(&self) -> Rat {
        (0..9).map(|i| self.second_derivative(&f(i, 8)).abs()).max().unwrap_or_else(Rat::zero)
    }
    pub fn exact_value(&self) -> Rat {
        self.coeffs.iter().enumerate().fold(Rat::zero(), |acc, (j, c)| acc + c / f(j as i64 + 1, 1))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Observable {
    Polynomial(PolynomialIntegral),
    /// A declared name for the one exact value the carrier is about.
    Name(String),
}

impl From<&PolynomialIntegral> for Observable {
    fn from(p: &PolynomialIntegral) -> Observable {
        Observable::Polynomial(p.clone())
    }
}

impl From<&str> for Observable {
    fn from(name: &str) -> Observable {
        Observable::Name(name.to_string())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Evidence {
    Certified,
    Declared,
}

/// A value of a recorded input.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum InputValue {
    Int(i64),
    Exact(Rat),
    Text(String),
}

/// Recorded inputs of a computed carrier: (key, value) pairs in order.
pub type Inputs = Vec<(String, InputValue)>;

pub fn trapezoid_inputs(n: i64, m2: &Rat, m2_source: &str) -> Inputs {
    vec![
        ("n".to_string(), InputValue::Int(n)),
        ("m2".to_string(), InputValue::Exact(m2.clone())),
        ("m2_source".to_string(), InputValue::Text(m2_source.to_string())),
    ]
}

/// The fields of a carrier, for assembling one without the construction checks.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CarrierParts {
    pub ident: String,
    pub observable: Observable,
    pub spacing: Rat,
    pub value: Interval,
    pub order: i64,
    pub constant: Rat,
    pub inputs: Option<Inputs>,
    pub enclosure: Interval,
    pub evidence: Evidence,
}

/// A defect carrier. Every field, the enclosure and the evidence included, is fixed at
/// construction and private.
///
/// Evidence is computed, never passed. A carrier whose inputs record a trapezoid computation
/// is checked against that computation at construction. It is CERTIFIED only when that
/// computation used the polynomial's own M2 bound. Every other carrier is DECLARED: its
/// enclosure holds only if its declared constant is true, which nothing here establishes.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Carrier {
    parts: CarrierParts,
}

pub fn trapezoid_value(p: &PolynomialIntegral, n: i64) -> Rat {
    let ends = (p.eval(&Rat::zero()) + p.eval(&Rat::one())) / f(2, 1);
    let inner = (1..n).fold(Rat::zero(), |acc, i| acc + p.eval(&f(i, n)));
    f(1, n) * (ends + inner)
}

fn pow(x: &Rat, n: i64) -> Rat {
    (0..n).fold(Rat::one(), |acc, _| acc * x)
}

/// CERTIFIED or DECLARED; an error if recorded inputs do not reproduce the fields.
fn evidence_of(
    ident: &str,
    observable: &Observable,
    spacing: &Rat,
    value: &Interval,
    order: i64,
    constant: &Rat,
    inputs: Option<&Inputs>,
) -> Result<Evidence, DefectError> {
    let Some(inputs) = inputs else { return Ok(Evidence::Declared) };
    let Observable::Polynomial(poly) = observable else {
        return refuse(format!("{ident}: recorded inputs without a computable observable"));
    };
    let keys: Vec<&str> = inputs.iter().map(|(k, _)| k.as_str()).collect();
    if keys != ["n", "m2", "m2_source"] {
        return refuse(format!("{ident}: inputs must be exactly n, m2 and m2_source"));
    }
    let (n, m2, source) = match (&inputs[0].1, &inputs[1].1, &inputs[2].1) {
        (InputValue::Int(n), InputValue::Exact(m2), InputValue::Text(s)) => (*n, m2.clone(), s.as_str()),
        (InputValue::Int(n), InputValue::Int(m2), InputValue::Text(s)) => (*n, f(*m2, 1), s.as_str()),
        _ => return refuse(format!("{ident}: recorded inputs have the wrong types")),
    };
    if n < 1 || m2.is_negative() {
        return refuse(format!("{ident}: recorded n or m2 out of range"));
    }
    match source {
        "certified" => {
            if m2 != poly.m2_bound() {
                return refuse(format!(
                    "{ident}: certified_m2_mismatch: M2 {m2} is not the bound {} of its polynomial",
                    poly.m2_bound()
                ));
            }
        }
        "declared" => {}
        other => return refuse(format!("{ident}: unknown m2_source {other:?}")),
    }
    let recomputed = (format!("trapezoid_N{n}"), f(1, n), Interval::point(trapezoid_value(poly, n)), 2, &m2 / f(12, 1));
    if (ident, spacing, value, order, constant) != (recomputed.0.as_str(), &recomputed.1, &recomputed.2, recomputed.3, &recomputed.4)
    {
        return refuse(format!("{ident}: carrier differs from the computation its inputs record"));
    }
    Ok(if source == "certified" { Evidence::Certified } else { Evidence::Declared })
}

impl Carrier {
    pub fn new(
        ident: &str,
        observable: impl Into<Observable>,
        spacing: Rat,
        value: Interval,
        order: i64,
        constant: Rat,
        inputs: Option<Inputs>,
    ) -> Result<Carrier, DefectError> {
        let observable = observable.into();
        if matches!(&observable, Observable::Name(n) if n.is_empty()) {
            return refuse("observable must be a PolynomialIntegral or a non-empty declared name");
        }
        if !spacing.is_positive() {
            return refuse("spacing must be positive");
        }
        if order < 1 {
            return refuse("order must be >= 1");
        }
        if constant.is_negative() {
            return refuse("constant must be non-negative");
        }
        let evidence = evidence_of(ident, &observable, &spacing, &value, order, &constant, inputs.as_ref())?;
        let enclosure = value.widened(&(&constant * pow(&spacing, order)));
        Ok(Carrier {
            parts: CarrierParts { ident: ident.to_string(), observable, spacing, value, order, constant, inputs, enclosure, evidence },
        })
    }

    /// Assemble a carrier from raw fields with no check at all. This stands for a carrier
    /// altered behind the constructor; `refine` re-derives every carrier and refuses one
    /// that does not reproduce.
    pub fn from_parts_unchecked(parts: CarrierParts) -> Carrier {
        Carrier { parts }
    }
    pub fn parts(&self) -> CarrierParts {
        self.parts.clone()
    }
    pub fn ident(&self) -> &str {
        &self.parts.ident
    }
    pub fn observable(&self) -> &Observable {
        &self.parts.observable
    }
    pub fn spacing(&self) -> &Rat {
        &self.parts.spacing
    }
    pub fn value(&self) -> &Interval {
        &self.parts.value
    }
    pub fn order(&self) -> i64 {
        self.parts.order
    }
    pub fn constant(&self) -> &Rat {
        &self.parts.constant
    }
    pub fn inputs(&self) -> Option<&Inputs> {
        self.parts.inputs.as_ref()
    }
    pub fn enclosure(&self) -> &Interval {
        &self.parts.enclosure
    }
    pub fn evidence(&self) -> Evidence {
        self.parts.evidence
    }
    pub fn defect_bound(&self) -> Rat {
        &self.parts.constant * pow(&self.parts.spacing, self.parts.order)
    }
}

/// Re-run the construction check on a carrier (it may have been assembled unchecked).
pub fn rederived(c: &Carrier) -> Result<(), DefectError> {
    let p = &c.parts;
    let evidence = evidence_of(&p.ident, &p.observable, &p.spacing, &p.value, p.order, &p.constant, p.inputs.as_ref())?;
    if evidence != p.evidence {
        return refuse(format!("{}: recorded evidence {:?} is not {evidence:?}", p.ident, p.evidence));
    }
    if p.enclosure != p.value.widened(&c.defect_bound()) {
        return refuse(format!("{}: enclosure is not value widened by C a^p", p.ident));
    }
    if let (Some(inputs), Observable::Polynomial(poly)) = (&p.inputs, &p.observable) {
        let declared = inputs.iter().any(|(k, v)| k == "m2_source" && v == &InputValue::Text("declared".into()));
        let m2 = &p.constant * f(12, 1);
        if declared && m2 < poly.m2_refuting_floor() {
            return refuse(format!(
                "{}: declared M2 {m2} is below |f''| at a grid point ({}): the declaration is false",
                p.ident,
                poly.m2_refuting_floor()
            ));
        }
    }
    Ok(())
}

/// The result of a mesh refinement: an enclosure and the weaker evidence of its two inputs.
/// CERTIFIED only if both carriers are; otherwise DECLARED, conditional on the declared
/// constants listed in `conditions`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refined {
    enclosure: Interval,
    evidence: Evidence,
    conditions: Vec<String>,
}

impl Refined {
    pub fn new(enclosure: Interval, coarse: &Carrier, fine: &Carrier) -> Refined {
        let conditions: Vec<String> = [coarse, fine]
            .iter()
            .filter(|c| c.evidence() != Evidence::Certified)
            .map(|c| format!("{}: declared constant C = {} bounds the defect", c.ident(), c.constant()))
            .collect();
        let evidence = if conditions.is_empty() { Evidence::Certified } else { Evidence::Declared };
        Refined { enclosure, evidence, conditions }
    }
    pub fn enclosure(&self) -> &Interval {
        &self.enclosure
    }
    pub fn evidence(&self) -> Evidence {
        self.evidence
    }
    pub fn conditions(&self) -> &[String] {
        &self.conditions
    }
}

pub fn refine(coarse: &Carrier, fine: &Carrier) -> Result<Refined, DefectError> {
    rederived(coarse)?;
    rederived(fine)?;
    if coarse.observable() != fine.observable() {
        return refuse("carriers declare different observables: no common referent");
    }
    if coarse.spacing() <= fine.spacing() {
        return refuse("coarse spacing must exceed fine spacing");
    }
    if coarse.order() != fine.order() {
        return refuse("orders differ");
    }
    if !coarse.enclosure().intersects(fine.enclosure()) {
        return refuse("enclosures are disjoint: the declared constant is too small");
    }
    Ok(Refined::new(coarse.enclosure().intersect(fine.enclosure())?, coarse, fine))
}

/// The trapezoid carrier with an explicit M2 source ("declared" or "certified"). A source
/// "certified" is accepted only when M2 is the polynomial's own bound.
pub fn trapezoid_with_source(p: &PolynomialIntegral, n: i64, m2: &Rat, m2_source: &str) -> Result<Carrier, DefectError> {
    if n < 1 {
        return refuse("n must be >= 1");
    }
    if m2.is_negative() {
        return refuse("m2 must be non-negative");
    }
    Carrier::new(
        &format!("trapezoid_N{n}"),
        p,
        f(1, n),
        Interval::point(trapezoid_value(p, n)),
        2,
        m2 / f(12, 1),
        Some(trapezoid_inputs(n, m2, m2_source)),
    )
}

/// DECLARED trapezoid carrier: n panels (>= 1), M2 a declared exact bound on |f''|. There is
/// no way to mark a declared M2 as certified here.
pub fn trapezoid(p: &PolynomialIntegral, n: i64, m2: &Rat) -> Result<Carrier, DefectError> {
    trapezoid_with_source(p, n, m2, "declared")
}

/// CERTIFIED trapezoid carrier: M2 is the polynomial's own bound, never a caller's value.
pub fn trapezoid_certified(p: &PolynomialIntegral, n: i64) -> Result<Carrier, DefectError> {
    trapezoid_with_source(p, n, &p.m2_bound(), "certified")
}

pub fn x2() -> PolynomialIntegral {
    PolynomialIntegral::from_ints(&[0, 0, 1]).unwrap()
}
pub fn x3() -> PolynomialIntegral {
    PolynomialIntegral::from_ints(&[0, 0, 0, 1]).unwrap()
}
pub fn x4() -> PolynomialIntegral {
    PolynomialIntegral::from_ints(&[0, 0, 0, 0, 1]).unwrap()
}
/// f'' = 6x - 2, sup |f''| = 4, certified M2 = 8.
pub fn x3_minus_x2() -> PolynomialIntegral {
    PolynomialIntegral::from_ints(&[0, 0, -1, 1]).unwrap()
}

/// name -> (polynomial, exact integral, declared M2).
pub fn cases() -> Vec<(&'static str, PolynomialIntegral, Rat, Rat)> {
    vec![("x2", x2(), f(1, 3), f(2, 1)), ("x3", x3(), f(1, 4), f(6, 1)), ("x4", x4(), f(1, 5), f(12, 1))]
}

pub const EXPECTED: [(&str, i64); 14] = [
    ("x2_contained", 64),
    ("x3_contained", 64),
    ("x4_contained", 64),
    ("x2_tight", 64),
    ("x3_error_is_h2_over_4", 64),
    ("refinement_steps", 6),
    ("refinement_keeps_value", 6),
    ("defect_ratio_4", 6),
    ("understated_misses", 64),
    ("certified_m2_equals_declared", 3),
    ("certified_contained", 256),
    ("certified_refinements", 6),
    ("declared_refinements_conditional", 7),
    ("refused_claims", 15),
];

/// The two operations the check exercises, replaceable so that a test can run the check
/// against a broken variant and see it fail.
pub struct Ops {
    pub trapezoid: Box<dyn Fn(&PolynomialIntegral, i64, &Rat) -> Result<Carrier, DefectError>>,
    pub refine: Box<dyn Fn(&Carrier, &Carrier) -> Result<Refined, DefectError>>,
}

impl Default for Ops {
    fn default() -> Ops {
        Ops { trapezoid: Box::new(trapezoid), refine: Box::new(refine) }
    }
}

pub struct CheckResult {
    pub ok: bool,
    /// (count, expected, got) for every count that differs.
    pub mismatches: Vec<(String, Option<i64>, i64)>,
    pub counts: BTreeMap<String, i64>,
}

impl CheckResult {
    /// The result as the script prints it (keys sorted).
    pub fn to_json(&self) -> J {
        let mismatches = self
            .mismatches
            .iter()
            .map(|(k, e, g)| {
                J::obj(vec![("count", J::s(k)), ("expected", e.map(J::int).unwrap_or(J::Null)), ("got", J::int(*g))])
            })
            .collect();
        let mut out =
            J::obj(vec![("ok", J::Bool(self.ok)), ("mismatches", J::Arr(mismatches)), ("label", J::s(LABEL)), ("bound", J::s(BOUND))]);
        for (k, v) in &self.counts {
            out.set(k, J::int(*v));
        }
        out.sorted_keys()
    }
}

fn count(it: impl Iterator<Item = bool>) -> i64 {
    it.filter(|b| *b).count() as i64
}

pub fn run_checks() -> CheckResult {
    run_checks_with(&Ops::default())
}

pub fn run_checks_with(ops: &Ops) -> CheckResult {
    let mut counts: BTreeMap<String, i64> = BTreeMap::new();
    let trap = |p: &PolynomialIntegral, n: i64, m2: i64| (ops.trapezoid)(p, n, &f(m2, 1));
    let series = |p: &PolynomialIntegral, m2: i64| -> Vec<Carrier> { (1..65).filter_map(|n| trap(p, n, m2).ok()).collect() };
    for (name, p, exact, m2) in cases() {
        assert_eq!(p.exact_value(), exact);
        let carriers = series(&p, m2.to_integer().try_into().unwrap_or(0));
        counts.insert(format!("{name}_contained"), count(carriers.iter().map(|c| c.enclosure().contains(&exact))));
        if name == "x2" {
            counts.insert(
                "x2_tight".into(),
                count(carriers.iter().map(|c| {
                    c.value().lo() - &exact == pow(c.spacing(), 2) / f(6, 1) && c.enclosure().lo() == &exact
                })),
            );
        }
        if name == "x3" {
            counts.insert(
                "x3_error_is_h2_over_4".into(),
                count(carriers.iter().map(|c| c.value().lo() - &exact == pow(c.spacing(), 2) / f(4, 1))),
            );
        }
    }
    let chain: Vec<Carrier> = (0..7).filter_map(|k| trap(&x2(), 1 << k, 2).ok()).collect();
    let (mut steps, mut keeps, mut ratio) = (0, 0, 0);
    let third = f(1, 3);
    for (c, d) in chain.iter().zip(chain.iter().skip(1)) {
        let Ok(r) = (ops.refine)(c, d) else { continue };
        steps += 1;
        // the fine enclosure lies inside the coarse one here, so the refined interval must be
        // exactly the fine enclosure, with lower end 1/3 (a hull or a superset fails this)
        keeps += (r.enclosure() == d.enclosure() && r.enclosure().lo() == &third) as i64;
        ratio += (c.defect_bound() == f(4, 1) * d.defect_bound()) as i64;
    }
    counts.insert("refinement_steps".into(), steps);
    counts.insert("refinement_keeps_value".into(), keeps);
    counts.insert("defect_ratio_4".into(), ratio);
    let under = series(&x2(), 1);
    counts.insert("understated_misses".into(), count(under.iter().map(|c| !c.enclosure().contains(&third))));

    let mut refused = 0;
    let refuses = |r: Result<Refined, DefectError>| r.is_err() as i64;
    let zero = || Interval::point(Rat::zero());
    let one = Rat::one;
    if under.len() > 3 {
        refused += refuses((ops.refine)(&under[0], &under[3]));
    }
    // a non-positive spacing, an order 0, a negative constant, an empty observable name
    for (obs, spacing, order, constant) in [("o", f(0, 1), 2, one()), ("o", one(), 0, one()), ("o", one(), 2, f(-1, 1)), ("", one(), 2, one())] {
        refused += Carrier::new("bad", obs, spacing, zero(), order, constant, None).is_err() as i64;
    }
    if chain.len() > 3 {
        refused += refuses((ops.refine)(&chain[3], &chain[1]));
    }
    if let (Ok(p1), Ok(p2)) =
        (Carrier::new("p1", "o", f(1, 2), zero(), 1, one(), None), Carrier::new("p2", "o", f(1, 4), zero(), 2, one(), None))
    {
        refused += refuses((ops.refine)(&p1, &p2));
    }
    // two valid carriers of different values (0 in [-1, 1], 2 in [1, 3]) meet in {1}
    let a = Carrier::new("A", "value_zero", f(1, 2), Interval::new(f(-1, 2), f(1, 2)).unwrap(), 1, one(), None).unwrap();
    let b = Carrier::new("B", "value_two", f(1, 4), Interval::new(f(5, 4), f(11, 4)).unwrap(), 1, one(), None).unwrap();
    assert_eq!(a.enclosure(), &Interval::new(f(-1, 1), f(1, 1)).unwrap());
    assert_eq!(b.enclosure(), &Interval::new(f(1, 1), f(3, 1)).unwrap());
    refused += refuses((ops.refine)(&a, &b));
    if let (Some(c1), Ok(cube4)) = (chain.get(1), trap(&x3(), 4, 6)) {
        refused += refuses((ops.refine)(c1, &cube4));
    }
    // x^2 at N = 1 and x^3 at N = 2 are each valid ([1/3, 2/3] holds 1/3, [3/16, 7/16] holds
    // 1/4) and meet in [1/3, 7/16], which misses 1/4; they are two observables
    if let (Ok(sq), Ok(cu)) = (trap(&x2(), 1, 2), trap(&x3(), 2, 6)) {
        if sq.enclosure().intersect(cu.enclosure()).ok() == Interval::new(f(1, 3), f(7, 16)).ok() {
            refused += refuses((ops.refine)(&sq, &cu));
        }
    }
    refused += trap(&x2(), 0, 2).is_err() as i64;
    // a carrier retargeted behind the constructor: refine re-derives it from its inputs. At
    // N = 1 the x^2 and x^3 trapezoid values coincide (1/2), so the retargeted carrier equals
    // trapezoid(X3, 1, 2); what refuses it is that M2 = 2 is refuted for x^3 (f''(1) = 6)
    if let (Ok(base), Ok(cu)) = (trap(&x2(), 1, 2), trap(&x3(), 2, 6)) {
        let mut parts = base.parts();
        parts.observable = Observable::Polynomial(x3());
        refused += refuses((ops.refine)(&Carrier::from_parts_unchecked(parts), &cu));
    }
    // a hand-made carrier claiming trapezoid inputs it was not computed from
    let claimed = Carrier::new(
        "trapezoid_N1",
        &x2(),
        one(),
        Interval::point(f(1, 3)),
        2,
        f(1, 6),
        Some(trapezoid_inputs(1, &f(2, 1), "declared")),
    );
    refused += match (claimed, trap(&x2(), 2, 2)) {
        (Ok(c), Ok(d)) => refuses((ops.refine)(&c, &d)),
        (Err(_), _) => 1,
        _ => 0,
    };
    // a declared M2 relabelled as certified
    let relabelled = trap(&x3(), 1, 1).and_then(|c| {
        Carrier::new("trapezoid_N1", &x3(), one(), c.value().clone(), 2, f(1, 12), Some(trapezoid_inputs(1, &one(), "certified")))
    });
    refused += match (relabelled, trapezoid_certified(&x3(), 2)) {
        (Ok(c), Ok(d)) => refuses((ops.refine)(&c, &d)),
        (Err(_), _) => 1,
        _ => 0,
    };
    // "certified" cannot be a caller's label: a false M2 marked certified (x^2 with M2 = 0 at
    // N = 4 would enclose only 11/32, missing 1/3) is refused before any carrier exists
    refused += trapezoid_with_source(&x2(), 4, &Rat::zero(), "certified").is_err() as i64;
    counts.insert("refused_claims".into(), refused);

    // a refinement is CERTIFIED only if both carriers are; the declared chain, and a
    // hand-made constant-0 carrier [1/2, 1/2] refined against a certified one, stay conditional
    let fifth = f(1, 5);
    let cert_chain: Vec<Carrier> = (0..7).filter_map(|k| trapezoid_certified(&x4(), 1 << k).ok()).collect();
    counts.insert(
        "certified_refinements".into(),
        count(cert_chain.iter().zip(cert_chain.iter().skip(1)).map(|(c, d)| {
            (ops.refine)(c, d).is_ok_and(|r| {
                r.evidence() == Evidence::Certified && r.enclosure().contains(&fifth) && r.conditions().is_empty()
            })
        })),
    );
    let mut conditional = count(chain.iter().zip(chain.iter().skip(1)).map(|(c, d)| {
        (ops.refine)(c, d).is_ok_and(|r| r.evidence() == Evidence::Declared && r.conditions().len() == 2)
    }));
    let half = Interval::point(f(1, 2));
    if let (Ok(certified), Ok(handmade)) =
        (trapezoid_certified(&x2(), 1), Carrier::new("fabricated", &x2(), f(1, 2), half.clone(), 2, Rat::zero(), None))
    {
        conditional += (ops.refine)(&certified, &handmade).is_ok_and(|r| {
            r.enclosure() == &half
                && r.evidence() == Evidence::Declared
                && r.conditions() == ["fabricated: declared constant C = 0 bounds the defect"]
        }) as i64;
    }
    counts.insert("declared_refinements_conditional".into(), conditional);
    // certified M2 = sum j (j - 1) |c_j|: equals the declared bound on x^2, x^3, x^4, and the
    // certified carriers enclose the exact integral for N = 1..64 on those and on x^3 - x^2
    counts.insert("certified_m2_equals_declared".into(), count(cases().iter().map(|(_, p, _, m2)| &p.m2_bound() == m2)));
    let mut contained = 0;
    for p in [x2(), x3(), x4(), x3_minus_x2()] {
        contained += count((1..65).map(|n| trapezoid_certified(&p, n).is_ok_and(|c| c.enclosure().contains(&p.exact_value()))));
    }
    counts.insert("certified_contained".into(), contained);

    let expected: BTreeMap<&str, i64> = EXPECTED.into_iter().collect();
    let mut mismatches: Vec<(String, Option<i64>, i64)> = counts
        .iter()
        .filter(|(k, v)| expected.get(k.as_str()) != Some(v))
        .map(|(k, v)| (k.clone(), expected.get(k.as_str()).copied(), *v))
        .collect();
    for (k, e) in &expected {
        if !counts.contains_key(*k) {
            mismatches.push((k.to_string(), Some(*e), 0));
        }
    }
    CheckResult { ok: mismatches.is_empty(), mismatches, counts }
}
