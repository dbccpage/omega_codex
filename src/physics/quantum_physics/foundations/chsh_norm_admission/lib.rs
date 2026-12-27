//! Exact CHSH admission controls on two-dimensional norm/dual pairs.
//! AuthorityEffect: None.
//!
//! These are finite correlator witnesses, not a reconstruction of a physical
//! state/effect/composition theory. In particular, l1 geometry does not impose a
//! nonnegative global joint table. The l2 witness attains 2*sqrt(2); this replay
//! does not prove a general norm bound or select Hilbert geometry from primitives.
//! Only exact rationals and exact Q(sqrt(2)) values exist here; floating point and
//! booleans cannot reach the arithmetic because the types do not admit them.
//!
//! Replaces the Python module `chsh_norm_admission.py` (removed); `tests/replay.rs` ports
//! its test corpus. The general bounds are Lean theorems in lean4/CHSHNormAdmission.lean.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde_json::{json, Value};
use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Mul, Neg, Sub};

pub type Q = BigRational;

/// Build the rational n/d.
pub fn q(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

/// a + b*sqrt(2), ordered at the positive real embedding, without floats.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Qsqrt2 {
    pub a: Q,
    pub b: Q,
}

impl Qsqrt2 {
    pub fn new(a: Q, b: Q) -> Self {
        Self { a, b }
    }
    pub fn rational(a: Q) -> Self {
        Self { a, b: Q::zero() }
    }
    pub fn int(n: i64) -> Self {
        Self::rational(q(n, 1))
    }
    pub fn zero() -> Self {
        Self::int(0)
    }
    pub fn one() -> Self {
        Self::int(1)
    }
    pub fn root_two() -> Self {
        Self::new(Q::zero(), Q::one())
    }

    /// Sign at the positive real embedding.
    pub fn sign(&self) -> i32 {
        let sgn = |x: &Q| match x.cmp(&Q::zero()) {
            Ordering::Less => -1,
            Ordering::Equal => 0,
            Ordering::Greater => 1,
        };
        let (sa, sb) = (sgn(&self.a), sgn(&self.b));
        if sa == 0 {
            return sb;
        }
        if sb == 0 || sa == sb {
            return sa;
        }
        // Opposite signs: compare a^2 with 2 b^2; equality cannot occur for nonzero rationals.
        let difference = &self.a * &self.a - q(2, 1) * &self.b * &self.b;
        sgn(&difference) * sa
    }

    pub fn abs(&self) -> Self {
        if self.sign() < 0 {
            -self.clone()
        } else {
            self.clone()
        }
    }

    /// Exact quotient; refuses division by zero.
    pub fn div(&self, other: &Self) -> Result<Self, AdmissionError> {
        let denominator = &other.a * &other.a - q(2, 1) * &other.b * &other.b;
        if denominator.is_zero() {
            return Err(AdmissionError::new("division by zero in Q(sqrt(2))"));
        }
        Ok(self * &Self::new(&other.a / &denominator, -&other.b / &denominator))
    }

    pub fn serialized(&self) -> Value {
        json!({"rational": self.a.to_string(), "sqrt2_coefficient": self.b.to_string()})
    }
}

impl From<i64> for Qsqrt2 {
    fn from(n: i64) -> Self {
        Self::int(n)
    }
}

impl Add for &Qsqrt2 {
    type Output = Qsqrt2;
    fn add(self, o: &Qsqrt2) -> Qsqrt2 {
        Qsqrt2::new(&self.a + &o.a, &self.b + &o.b)
    }
}
impl Sub for &Qsqrt2 {
    type Output = Qsqrt2;
    fn sub(self, o: &Qsqrt2) -> Qsqrt2 {
        Qsqrt2::new(&self.a - &o.a, &self.b - &o.b)
    }
}
impl Mul for &Qsqrt2 {
    type Output = Qsqrt2;
    fn mul(self, o: &Qsqrt2) -> Qsqrt2 {
        Qsqrt2::new(&self.a * &o.a + q(2, 1) * &self.b * &o.b, &self.a * &o.b + &self.b * &o.a)
    }
}
impl Add for Qsqrt2 {
    type Output = Qsqrt2;
    fn add(self, o: Qsqrt2) -> Qsqrt2 {
        &self + &o
    }
}
impl Sub for Qsqrt2 {
    type Output = Qsqrt2;
    fn sub(self, o: Qsqrt2) -> Qsqrt2 {
        &self - &o
    }
}
impl Mul for Qsqrt2 {
    type Output = Qsqrt2;
    fn mul(self, o: Qsqrt2) -> Qsqrt2 {
        &self * &o
    }
}
impl Neg for Qsqrt2 {
    type Output = Qsqrt2;
    fn neg(self) -> Qsqrt2 {
        Qsqrt2::new(-self.a, -self.b)
    }
}
impl PartialOrd for Qsqrt2 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Qsqrt2 {
    fn cmp(&self, other: &Self) -> Ordering {
        (self - other).sign().cmp(&0)
    }
}

/// A refused input; the text says which admission failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmissionError(pub String);

impl AdmissionError {
    fn new(message: impl Into<String>) -> Self {
        Self(message.into())
    }
}

impl fmt::Display for AdmissionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for AdmissionError {}

type R<T> = Result<T, AdmissionError>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Norm {
    L1,
    L2,
    Linfty,
}

impl Norm {
    pub fn name(self) -> &'static str {
        match self {
            Norm::L1 => "l1",
            Norm::L2 => "l2",
            Norm::Linfty => "linfty",
        }
    }
    pub fn dual(self) -> Norm {
        match self {
            Norm::L1 => Norm::Linfty,
            Norm::L2 => Norm::L2,
            Norm::Linfty => Norm::L1,
        }
    }
}

pub type Vector = [Qsqrt2; 2];
pub type Row = [Qsqrt2; 4];
pub type Behavior = [Row; 4];

pub const OUTCOMES: [i64; 2] = [-1, 1];

/// The 16 deterministic assignments (a0, a1, b0, b1), first coordinate slowest.
pub fn local_assignments() -> Vec<[i64; 4]> {
    let mut out = Vec::with_capacity(16);
    for a0 in OUTCOMES {
        for a1 in OUTCOMES {
            for b0 in OUTCOMES {
                for b1 in OUTCOMES {
                    out.push([a0, a1, b0, b1]);
                }
            }
        }
    }
    out
}

pub fn vector(u: impl Into<Qsqrt2>, v: impl Into<Qsqrt2>) -> Vector {
    [u.into(), v.into()]
}

pub fn norm_squared(x: &Vector, norm: Norm) -> Qsqrt2 {
    let [u, v] = x;
    let length = match norm {
        Norm::L2 => return &(u * u) + &(v * v),
        Norm::L1 => &u.abs() + &v.abs(),
        Norm::Linfty => u.abs().max(v.abs()),
    };
    &length * &length
}

pub fn require_unit_ball(x: &Vector, norm: Norm) -> R<()> {
    if norm_squared(x, norm) > Qsqrt2::one() {
        return Err(AdmissionError::new(format!("vector is outside the {} unit ball", norm.name())));
    }
    Ok(())
}

/// Squared-norm parallelogram left side minus right side.
pub fn parallelogram_defect(u: &Vector, v: &Vector, norm: Norm) -> Qsqrt2 {
    let plus = [&u[0] + &v[0], &u[1] + &v[1]];
    let minus = [&u[0] - &v[0], &u[1] - &v[1]];
    let left = &norm_squared(&plus, norm) + &norm_squared(&minus, norm);
    let right = &Qsqrt2::int(2) * &(&norm_squared(u, norm) + &norm_squared(v, norm));
    &left - &right
}

pub fn require_parallelogram(u: &Vector, v: &Vector, norm: Norm) -> R<()> {
    if parallelogram_defect(u, v, norm) != Qsqrt2::zero() {
        return Err(AdmissionError::new("the supplied pair fails the squared-norm parallelogram identity"));
    }
    Ok(())
}

/// E_xy = f_x(b_y); states belong to E, effects to its actual dual ball.
pub fn norm_dual_correlations(norm: Norm, states: &[Vector; 2], effects: &[Vector; 2]) -> R<Row> {
    for v in states {
        require_unit_ball(v, norm)?;
    }
    for f in effects {
        require_unit_ball(f, norm.dual())?;
    }
    let pair = |f: &Vector, v: &Vector| &(&f[0] * &v[0]) + &(&f[1] * &v[1]);
    let result = [
        pair(&effects[0], &states[0]),
        pair(&effects[0], &states[1]),
        pair(&effects[1], &states[0]),
        pair(&effects[1], &states[1]),
    ];
    if result.iter().any(|value| value.abs() > Qsqrt2::one()) {
        return Err(AdmissionError::new("correlator outside [-1,1]"));
    }
    Ok(result)
}

/// Correlators in 00, 01, 10, 11 order.
pub fn chsh(c: &Row) -> Qsqrt2 {
    &(&(&c[0] + &c[1]) + &c[2]) - &c[3]
}

fn sum(values: &[Qsqrt2]) -> Qsqrt2 {
    values.iter().fold(Qsqrt2::zero(), |acc, v| &acc + v)
}

/// Four contexts; each row ordered (--, -+, +-, ++). Checks every no-signalling marginal.
pub fn validate_behavior(rows: &Behavior) -> R<()> {
    let (zero, one) = (Qsqrt2::zero(), Qsqrt2::one());
    if rows.iter().flatten().any(|p| *p < zero || *p > one) {
        return Err(AdmissionError::new("probabilities must lie in [0,1]"));
    }
    if rows.iter().any(|row| sum(row) != one) {
        return Err(AdmissionError::new("each context must be normalized"));
    }
    for x in 0..2 {
        for a in 0..2 {
            if sum(&rows[2 * x][2 * a..2 * a + 2]) != sum(&rows[2 * x + 1][2 * a..2 * a + 2]) {
                return Err(AdmissionError::new("Alice marginal signals"));
            }
        }
    }
    for y in 0..2 {
        for b in 0..2 {
            if &rows[y][b] + &rows[y][2 + b] != &rows[2 + y][b] + &rows[2 + y][2 + b] {
                return Err(AdmissionError::new("Bob marginal signals"));
            }
        }
    }
    Ok(())
}

/// Unbiased binary behavior p(a,b|x,y) = (1 + a*b*E_xy)/4.
pub fn behavior_from_correlations(c: &Row) -> R<Behavior> {
    if c.iter().any(|value| value.abs() > Qsqrt2::one()) {
        return Err(AdmissionError::new("four correlations in [-1,1] are required"));
    }
    let quarter = Qsqrt2::rational(q(1, 4));
    let rows = c.clone().map(|value| {
        let mut row = Vec::with_capacity(4);
        for a in OUTCOMES {
            for b in OUTCOMES {
                row.push(&(&Qsqrt2::one() + &(&Qsqrt2::int(a * b) * &value)) * &quarter);
            }
        }
        <Row>::try_from(row).expect("four outcomes")
    });
    validate_behavior(&rows)?;
    Ok(rows)
}

pub fn behavior_correlations(rows: &Behavior) -> R<Row> {
    validate_behavior(rows)?;
    Ok(rows.clone().map(|r| &(&(&r[0] - &r[1]) - &r[2]) + &r[3]))
}

pub fn deterministic_correlations(assignment: &[i64; 4]) -> R<Row> {
    if assignment.iter().any(|v| !OUTCOMES.contains(v)) {
        return Err(AdmissionError::new("four integer signs are required"));
    }
    let [a0, a1, b0, b1] = *assignment;
    Ok([a0 * b0, a0 * b1, a1 * b0, a1 * b1].map(Qsqrt2::int))
}

/// A nonnegative rational global table on the 16 joint assignments.
pub fn local_mixture(weights: &[Q]) -> R<Behavior> {
    let total: Q = weights.iter().fold(Q::zero(), |acc, w| acc + w);
    if weights.len() != 16 || weights.iter().any(|w| w.is_negative()) || total != Q::one() {
        return Err(AdmissionError::new("16 nonnegative normalized joint weights are required"));
    }
    let assignments = local_assignments();
    let mut rows = Vec::with_capacity(4);
    for x in 0..2 {
        for y in 0..2 {
            let mut row = Vec::with_capacity(4);
            for a in OUTCOMES {
                for b in OUTCOMES {
                    let p = assignments
                        .iter()
                        .zip(weights)
                        .filter(|(s, _)| s[x] == a && s[2 + y] == b)
                        .fold(Q::zero(), |acc, (_, w)| acc + w);
                    row.push(Qsqrt2::rational(p));
                }
            }
            rows.push(<Row>::try_from(row).expect("four outcomes"));
        }
    }
    let behavior = <Behavior>::try_from(rows).expect("four contexts");
    validate_behavior(&behavior)?;
    if chsh(&behavior_correlations(&behavior)?).abs() > Qsqrt2::int(2) {
        return Err(AdmissionError::new("positive joint-table CHSH bound failed"));
    }
    Ok(behavior)
}

fn ser_row(values: &[Qsqrt2]) -> Value {
    Value::Array(values.iter().map(Qsqrt2::serialized).collect())
}

/// The three fixed witnesses: (norm, states, effects).
pub fn fixtures() -> [(Norm, [Vector; 2], [Vector; 2]); 3] {
    let d = Qsqrt2::new(Q::zero(), q(1, 2));
    [
        (Norm::L1, [vector(1, 0), vector(0, 1)], [vector(1, 1), vector(1, -1)]),
        (Norm::L2, [vector(1, 0), vector(0, 1)], [[d.clone(), d.clone()], [d.clone(), -d]]),
        (Norm::Linfty, [vector(1, 1), vector(1, -1)], [vector(1, 0), vector(0, 1)]),
    ]
}

/// JSON-ready finite evidence, with every field recomputed from the actual witnesses.
pub fn replay() -> R<Value> {
    let mut witnesses = serde_json::Map::new();
    for (norm, states, effects) in fixtures() {
        let correlations = norm_dual_correlations(norm, &states, &effects)?;
        let behavior = behavior_from_correlations(&correlations)?;
        witnesses.insert(
            norm.name().into(),
            json!({
                "dual_norm": norm.dual().name(),
                "states": states.iter().map(|v| ser_row(v)).collect::<Vec<_>>(),
                "effects": effects.iter().map(|v| ser_row(v)).collect::<Vec<_>>(),
                "state_norm_squared": states.iter().map(|v| norm_squared(v, norm).serialized()).collect::<Vec<_>>(),
                "effect_dual_norm_squared": effects.iter().map(|f| norm_squared(f, norm.dual()).serialized()).collect::<Vec<_>>(),
                "correlations": ser_row(&correlations),
                "behavior": behavior.iter().map(|r| ser_row(r)).collect::<Vec<_>>(),
                "chsh": chsh(&correlations).serialized(),
                "basis_parallelogram_defect": parallelogram_defect(&vector(1, 0), &vector(0, 1), norm).serialized(),
            }),
        );
    }
    let assignments = local_assignments();
    let mut local_values = Vec::with_capacity(16);
    for a in &assignments {
        local_values.push(chsh(&deterministic_correlations(a)?).serialized());
    }
    // All vertices and a strictly positive, nonuniform mixture are replayed.
    for i in 0..16 {
        let vertex: Vec<Q> = (0..16).map(|j| q(i64::from(i == j), 1)).collect();
        local_mixture(&vertex)?;
    }
    let weights: Vec<Q> = (1..=16).map(|i| q(i, 136)).collect();
    let mixture = local_mixture(&weights)?;
    Ok(json!({
        "schema": "chsh-norm-admission/1",
        "scope": "Exact finite norm/dual correlator witnesses; no physical reconstruction or unconditional norm theorem.",
        "witnesses": witnesses,
        "local_assignments": assignments,
        "local_chsh_values": local_values,
        "positive_mixture_weights": weights.iter().map(ToString::to_string).collect::<Vec<_>>(),
        "positive_mixture_behavior": mixture.iter().map(|r| ser_row(r)).collect::<Vec<_>>(),
        "positive_mixture_chsh": chsh(&behavior_correlations(&mixture)?).serialized(),
    }))
}
