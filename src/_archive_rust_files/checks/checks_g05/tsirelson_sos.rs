//! Exact checks for the Tsirelson bound by an operator sum of squares: the rational
//! `Q(i)` instance, the `Q(zeta_8)` certificate, the norm-admission controls, the deficit of
//! the rational value and the conductor of `sqrt 2`. Every figure is FINITE_COMPUTATION.
//!
//! Port of the former `scripts/check_tsirelson_sos.py`. Sources of the statements
//! (read-only references, reconstructed from the stated claims; no legacy data file is
//! loaded and nothing is copied):
//! - PFP 8050c66900899771766f33e8f5fdd200b7dd9120,
//!   `code/rust/core_quantum_physics/src/composition_quantum_bound.rs` and its tests: the
//!   instance A = Z, X and B = (3Z +- 4X)/5 on Phi+ (CHSH 14/5, s^2 = 196/25, variance slack
//!   plus operator slack 4/25; the split computed here is variance 0, operator 4/25), the PR
//!   box refused by s^2 <= 8, the non-involution 2X refused.
//! - TFQM 127b1519ded2786543d727ecb666dcdf079c1795, `code/python/src/qm/page_wootters.py`
//!   (QM-218 part (b)): Q(zeta_8) with s2 = z - z^3, the Landau identity and the SOS
//!   4I - s2 B = W1^dagger W1 + W2^dagger W2.
//! - TFQM 127b1519..., `code/python/tests/test_chsh_norm_admission.py`: l1 and l-infinity
//!   witnesses reach 4, the l2 witness reaches 2 sqrt 2 over Q(sqrt 2), the parallelogram
//!   defect, the signed PR global section refused as a joint law.
//! - TFQM 127b1519..., `code/rust/src/qm/campaigns/quantum_correlation.rs`: the deficit
//!   2 sqrt 2 - 14/5 has minimal polynomial 25x^2 + 140x - 4; attaining 2 sqrt 2 needs
//!   sqrt 2, which lies in Q(zeta_n) iff 8 | n.
//!
//! Operator certificate. For Hermitian involutions with commuting legs, with
//! p = A0 A1 B0 B1 and q = A0 A1 B1 B0, the identity
//! 8I - S^2 = (I + p)^dagger (I + p) + (I - q)^dagger (I - q) holds (it uses neither i nor
//! 1/2); it is checked here on every operator instance, and the Lean module
//! fm/lean/Math/WitnessedDifference/TsirelsonOperatorSOS.lean carries it in any ring with a star
//! map (additive, product-reversing, unital).
//!
//! Conductor. For each n in 1..N_MAX the check returns a certificate, re-checked exactly:
//! if 8 | n, the element zeta^(n/8) - zeta^(3n/8) squares to 2 modulo the cyclotomic
//! polynomial Phi_n; otherwise a prime p = 1 (mod n) with p = +-3 (mod 8). The negative
//! certificate rests on a cited fact that is not re-derived here: a prime p = 1 (mod n)
//! splits completely in Q(zeta_n), so if sqrt 2 were in Q(zeta_n) then 2 would be a square
//! mod p, while p = +-3 (mod 8) makes 2 a non-square (checked here by Euler's criterion).
//! The general statement for all n is the cited theorem; only 1..N_MAX is computed.
//!
//! Not checked: real or complex states, the operator order S^2 <= 8 on general matrices,
//! any claim beyond these finite instances.
//!
//! Differences from the Python script: scalars are exact by type, so the control
//! `refusal:float_entry` has no counterpart and is dropped (9 refusals, not 10).
//!
//! Usage: `check_tsirelson_sos [--json]`. Exit status 0 exactly when every valid control is
//! accepted and every adversarial control is refused.

use crate::cycle_balance_phi1 as cb;
use crate::jsonw::{self, frac_str, J};
use cb::{dot, mat_mul, mat_vec, refuse, Refusal, Q, Z};
use num_traits::{One, Signed, Zero};
use std::ops::{Add, Mul, Neg, Sub};

pub const N_MAX: u64 = 48;

// ---------------------------------------------------------------- exact scalars
/// A commutative ring with a conjugation, containing Q.
pub trait Scalar:
    Clone + PartialEq + Zero + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> + Neg<Output = Self>
{
    fn from_q(x: Q) -> Self;
    fn conj(&self) -> Self;
    fn of(x: i64) -> Self {
        Self::from_q(cb::q(x))
    }
}

/// Gaussian rational a + b i.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QI {
    pub re: Q,
    pub im: Q,
}

impl QI {
    pub fn new(re: Q, im: Q) -> Self {
        QI { re, im }
    }
}

impl Add for QI {
    type Output = QI;
    fn add(self, o: QI) -> QI {
        QI::new(self.re + o.re, self.im + o.im)
    }
}
impl Neg for QI {
    type Output = QI;
    fn neg(self) -> QI {
        QI::new(-self.re, -self.im)
    }
}
impl Sub for QI {
    type Output = QI;
    fn sub(self, o: QI) -> QI {
        self + (-o)
    }
}
impl Mul for QI {
    type Output = QI;
    fn mul(self, o: QI) -> QI {
        QI::new(&self.re * &o.re - &self.im * &o.im, &self.re * &o.im + &self.im * &o.re)
    }
}
impl Zero for QI {
    fn zero() -> Self {
        QI::new(Q::zero(), Q::zero())
    }
    fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }
}
impl Scalar for QI {
    fn from_q(x: Q) -> Self {
        QI::new(x, Q::zero())
    }
    fn conj(&self) -> Self {
        QI::new(self.re.clone(), -self.im.clone())
    }
}

/// c0 + c1 z + c2 z^2 + c3 z^3 in Q(zeta_8), z^4 = -1.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Z8 {
    pub c: [Q; 4],
}

impl Z8 {
    pub fn new(c0: Q, c1: Q, c2: Q, c3: Q) -> Self {
        Z8 { c: [c0, c1, c2, c3] }
    }
}

impl Add for Z8 {
    type Output = Z8;
    fn add(self, o: Z8) -> Z8 {
        let [a0, a1, a2, a3] = self.c;
        let [b0, b1, b2, b3] = o.c;
        Z8::new(a0 + b0, a1 + b1, a2 + b2, a3 + b3)
    }
}
impl Neg for Z8 {
    type Output = Z8;
    fn neg(self) -> Z8 {
        let [a0, a1, a2, a3] = self.c;
        Z8::new(-a0, -a1, -a2, -a3)
    }
}
impl Sub for Z8 {
    type Output = Z8;
    fn sub(self, o: Z8) -> Z8 {
        self + (-o)
    }
}
impl Mul for Z8 {
    type Output = Z8;
    fn mul(self, o: Z8) -> Z8 {
        let mut out = [Q::zero(), Q::zero(), Q::zero(), Q::zero()];
        for (i, a) in self.c.iter().enumerate() {
            for (j, b) in o.c.iter().enumerate() {
                let k = i + j;
                if k < 4 {
                    out[k] += a * b;
                } else {
                    out[k - 4] -= a * b;
                }
            }
        }
        Z8 { c: out }
    }
}
impl Zero for Z8 {
    fn zero() -> Self {
        Z8::new(Q::zero(), Q::zero(), Q::zero(), Q::zero())
    }
    fn is_zero(&self) -> bool {
        self.c.iter().all(|x| x.is_zero())
    }
}
impl Scalar for Z8 {
    fn from_q(x: Q) -> Self {
        Z8::new(x, Q::zero(), Q::zero(), Q::zero())
    }
    fn conj(&self) -> Self {
        let [c0, c1, c2, c3] = self.c.clone();
        Z8::new(c0, -c3, -c2, -c1)
    }
}

/// s2 = z - z^3, a square root of 2 in Q(zeta_8).
pub fn s2() -> Z8 {
    Z8::new(cb::q(0), cb::q(1), cb::q(0), cb::q(-1))
}
/// 1 / s2.
pub fn inv_s2() -> Z8 {
    Z8::new(cb::q(0), cb::qf(1, 2), cb::q(0), cb::qf(-1, 2))
}

/// a + b sqrt 2, ordered at the positive real embedding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QS2 {
    pub a: Q,
    pub b: Q,
}

impl QS2 {
    pub fn new(a: Q, b: Q) -> Self {
        QS2 { a, b }
    }
    pub fn of(x: i64) -> Self {
        QS2::new(cb::q(x), Q::zero())
    }
    pub fn from_q(x: Q) -> Self {
        QS2::new(x, Q::zero())
    }
    /// -1, 0 or 1: the sign of a + b sqrt 2 as a real number.
    pub fn sign(&self) -> i32 {
        let sg = |x: &Q| x.is_positive() as i32 - x.is_negative() as i32;
        let (a, b) = (&self.a, &self.b);
        if b.is_zero() {
            return sg(a);
        }
        if a.is_zero() {
            return sg(b);
        }
        if a.is_positive() && b.is_positive() {
            return 1;
        }
        if a.is_negative() && b.is_negative() {
            return -1;
        }
        // a and b have opposite signs: compare a^2 with 2 b^2 (never equal for rationals)
        let d = a * a - cb::q(2) * b * b;
        sg(&d) * if a.is_positive() { 1 } else { -1 }
    }
    pub fn abs(&self) -> QS2 {
        if self.sign() < 0 {
            -self.clone()
        } else {
            self.clone()
        }
    }
    /// Python `repr`: `{a}+{b}r2`.
    pub fn repr(&self) -> String {
        format!("{}+{}r2", frac_str(&self.a), frac_str(&self.b))
    }
}

impl Add for QS2 {
    type Output = QS2;
    fn add(self, o: QS2) -> QS2 {
        QS2::new(self.a + o.a, self.b + o.b)
    }
}
impl Neg for QS2 {
    type Output = QS2;
    fn neg(self) -> QS2 {
        QS2::new(-self.a, -self.b)
    }
}
impl Sub for QS2 {
    type Output = QS2;
    fn sub(self, o: QS2) -> QS2 {
        self + (-o)
    }
}
impl Mul for QS2 {
    type Output = QS2;
    fn mul(self, o: QS2) -> QS2 {
        QS2::new(&self.a * &o.a + cb::q(2) * &self.b * &o.b, &self.a * &o.b + &self.b * &o.a)
    }
}
impl Zero for QS2 {
    fn zero() -> Self {
        QS2::of(0)
    }
    fn is_zero(&self) -> bool {
        self.a.is_zero() && self.b.is_zero()
    }
}

pub fn root2() -> QS2 {
    QS2::new(cb::q(0), cb::q(1))
}

// ---------------------------------------------------------------- matrices
pub type Mat<T> = Vec<Vec<T>>;

fn check_matrix<T>(m: &Mat<T>, name: &str) -> Result<(), Refusal> {
    if m.is_empty() {
        return refuse(format!("{name}: not a nonempty matrix"));
    }
    if m.iter().any(|r| r.len() != m.len()) {
        return refuse(format!("{name}: not square"));
    }
    Ok(())
}

pub fn eye<T: Scalar>(n: usize) -> Mat<T> {
    (0..n).map(|i| (0..n).map(|j| T::of((i == j) as i64)).collect()).collect()
}

pub fn madd<T: Scalar>(a: &Mat<T>, b: &Mat<T>) -> Mat<T> {
    a.iter().zip(b).map(|(r, s)| r.iter().zip(s).map(|(x, y)| x.clone() + y.clone()).collect()).collect()
}

pub fn msub<T: Scalar>(a: &Mat<T>, b: &Mat<T>) -> Mat<T> {
    a.iter().zip(b).map(|(r, s)| r.iter().zip(s).map(|(x, y)| x.clone() - y.clone()).collect()).collect()
}

pub fn scale<T: Scalar>(c: &T, a: &Mat<T>) -> Mat<T> {
    a.iter().map(|r| r.iter().map(|x| c.clone() * x.clone()).collect()).collect()
}

pub fn dagger<T: Scalar>(a: &Mat<T>) -> Mat<T> {
    let n = a.len();
    (0..n).map(|i| (0..n).map(|j| a[j][i].conj()).collect()).collect()
}

pub fn kron<T: Scalar>(a: &Mat<T>, b: &Mat<T>) -> Mat<T> {
    let nb = b.len();
    let n = a.len() * nb;
    (0..n).map(|i| (0..n).map(|j| a[i / nb][j / nb].clone() * b[i % nb][j % nb].clone()).collect()).collect()
}

pub fn comm<T: Scalar>(a: &Mat<T>, b: &Mat<T>) -> Mat<T> {
    msub(&mat_mul(a, b), &mat_mul(b, a))
}

pub fn trace<T: Scalar>(a: &Mat<T>) -> T {
    (0..a.len()).fold(T::zero(), |s, i| s + a[i][i].clone())
}

pub fn chsh_operator<T: Scalar>(a0: &Mat<T>, a1: &Mat<T>, b0: &Mat<T>, b1: &Mat<T>) -> Mat<T> {
    madd(&mat_mul(a0, &madd(b0, b1)), &mat_mul(a1, &msub(b0, b1)))
}

/// Refuse unless the settings are Hermitian involutions with commuting legs; return
/// (S, S^2) after checking the Landau identity and the sum-of-squares certificate.
pub fn certify_operator_model<T: Scalar>(alice: [&Mat<T>; 2], bob: [&Mat<T>; 2]) -> Result<(Mat<T>, Mat<T>), Refusal> {
    let (a0, a1, b0, b1) = (alice[0], alice[1], bob[0], bob[1]);
    let named = [("A0", a0), ("A1", a1), ("B0", b0), ("B1", b1)];
    for (name, m) in named {
        check_matrix(m, name)?;
    }
    let n = a0.len();
    if [a1, b0, b1].iter().any(|m| m.len() != n) {
        return refuse("settings have different dimensions");
    }
    let id = eye::<T>(n);
    for (name, m) in named {
        if mat_mul(m, m) != id {
            return refuse(format!("{name} is not an involution"));
        }
        if dagger(m) != *m {
            return refuse(format!("{name} is not Hermitian"));
        }
    }
    for x in [a0, a1] {
        for y in [b0, b1] {
            if mat_mul(x, y) != mat_mul(y, x) {
                return refuse("an Alice setting does not commute with a Bob setting");
            }
        }
    }
    let s = chsh_operator(a0, a1, b0, b1);
    let s2m = mat_mul(&s, &s);
    if s2m != msub(&scale(&T::of(4), &id), &mat_mul(&comm(a0, a1), &comm(b0, b1))) {
        return refuse("Landau identity failed");
    }
    let p = mat_mul(&mat_mul(a0, a1), &mat_mul(b0, b1));
    let q = mat_mul(&mat_mul(a0, a1), &mat_mul(b1, b0));
    verify_sos_certificate(&s2m, &madd(&id, &p), &msub(&id, &q))?;
    Ok((s, s2m))
}

/// 8I - S^2 = U^dagger U + V^dagger V, exactly.
pub fn verify_sos_certificate<T: Scalar>(s2m: &Mat<T>, u: &Mat<T>, v: &Mat<T>) -> Result<(), Refusal> {
    let n = s2m.len();
    let lhs = msub(&scale(&T::of(8), &eye::<T>(n)), s2m);
    let rhs = madd(&mat_mul(&dagger(u), u), &mat_mul(&dagger(v), v));
    if lhs != rhs {
        return refuse("sum-of-squares certificate for 8I - S^2 failed");
    }
    Ok(())
}

/// Necessary condition for an operator model: CHSH^2 <= 8.
pub fn require_squared_chsh_bound(v: &Q) -> Result<(), Refusal> {
    let sq = v * v;
    if sq > cb::q(8) {
        return refuse(format!("CHSH value {} has square {} > 8", frac_str(v), frac_str(&sq)));
    }
    Ok(())
}

// ---------------------------------------------------------------- fixtures
pub const Z2: [[i64; 2]; 2] = [[1, 0], [0, -1]];
pub const X2: [[i64; 2]; 2] = [[0, 1], [1, 0]];
pub const I2: [[i64; 2]; 2] = [[1, 0], [0, 1]];

/// An integer matrix in the scalar ring T.
pub fn lift<T: Scalar>(m: &[[i64; 2]; 2]) -> Mat<T> {
    m.iter().map(|r| r.iter().map(|&x| T::of(x)).collect()).collect()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RationalInstance {
    pub chsh: Q,
    pub chsh_sq: Q,
    pub second_moment: Q,
    pub variance_slack: Q,
    pub operator_slack: Q,
}

/// The PFP Q(i) instance; `alice1` replaces A1 (for the refusal control).
pub fn rational_instance(alice1: Option<Mat<QI>>) -> Result<RationalInstance, Refusal> {
    let (z, x, i2) = (lift::<QI>(&Z2), lift::<QI>(&X2), lift::<QI>(&I2));
    let a1 = alice1.unwrap_or_else(|| x.clone());
    let (alice0, alice1) = (kron(&z, &i2), kron(&a1, &i2));
    let (c35, c45) = (QI::from_q(cb::qf(3, 5)), QI::from_q(cb::qf(4, 5)));
    let b0 = madd(&scale(&c35, &z), &scale(&c45, &x));
    let b1 = msub(&scale(&c35, &z), &scale(&c45, &x));
    let (bob0, bob1) = (kron(&i2, &b0), kron(&i2, &b1));
    let (s_op, s2m) = certify_operator_model([&alice0, &alice1], [&bob0, &bob1])?;
    let phi = [QI::of(1), QI::of(0), QI::of(0), QI::of(1)];
    let outer: Mat<QI> = phi.iter().map(|u| phi.iter().map(|v| u.clone() * v.conj()).collect()).collect();
    let rho = scale(&QI::from_q(cb::qf(1, 2)), &outer);
    let s = trace(&mat_mul(&rho, &s_op));
    let s2 = trace(&mat_mul(&rho, &s2m));
    if !s.im.is_zero() || !s2.im.is_zero() {
        return refuse("expectation of a Hermitian operator is not real");
    }
    let (s, s2) = (s.re, s2.re);
    let variance = &s2 - &s * &s;
    let operator = cb::q(8) - &s2;
    if variance.is_negative() || operator.is_negative() {
        return refuse("negative slack");
    }
    Ok(RationalInstance { chsh_sq: &s * &s, chsh: s, second_moment: s2, variance_slack: variance, operator_slack: operator })
}

/// Alice Z, X and Bob (Z +- X)/s2 over Q(zeta_8): (A0, A1, B0, B1).
pub fn zeta8_instance() -> (Mat<Z8>, Mat<Z8>, Mat<Z8>, Mat<Z8>) {
    let (z, x, i2) = (lift::<Z8>(&Z2), lift::<Z8>(&X2), lift::<Z8>(&I2));
    let b0 = kron(&i2, &scale(&inv_s2(), &madd(&z, &x)));
    let b1 = kron(&i2, &scale(&inv_s2(), &msub(&z, &x)));
    (kron(&z, &i2), kron(&x, &i2), b0, b1)
}

/// The unit ball a dual effect must lie in.
pub fn dual_norm(norm: &str) -> Result<&'static str, Refusal> {
    match norm {
        "l1" => Ok("linf"),
        "l2" => Ok("l2"),
        "linf" => Ok("l1"),
        _ => refuse("norm must be l1, l2 or linf"),
    }
}

pub type V2 = [QS2; 2];

pub fn v2(a: i64, b: i64) -> V2 {
    [QS2::of(a), QS2::of(b)]
}

/// The squared norm of a vector of Q(sqrt 2)^2.
pub fn norm_sq(v: &V2, norm: &str) -> Result<QS2, Refusal> {
    let (u, w) = (&v[0], &v[1]);
    let t = match norm {
        "l2" => return Ok(u.clone() * u.clone() + w.clone() * w.clone()),
        "l1" => u.abs() + w.abs(),
        "linf" => {
            if (u.abs() - w.abs()).sign() >= 0 {
                u.abs()
            } else {
                w.abs()
            }
        }
        _ => return refuse("norm must be l1, l2 or linf"),
    };
    Ok(t.clone() * t)
}

/// |u+v|^2 + |u-v|^2 - 2(|u|^2 + |v|^2).
pub fn parallelogram_defect(u: &V2, v: &V2, norm: &str) -> Result<QS2, Refusal> {
    let plus = [u[0].clone() + v[0].clone(), u[1].clone() + v[1].clone()];
    let minus = [u[0].clone() - v[0].clone(), u[1].clone() - v[1].clone()];
    Ok(norm_sq(&plus, norm)? + norm_sq(&minus, norm)? - QS2::of(2) * (norm_sq(u, norm)? + norm_sq(v, norm)?))
}

/// CHSH of states in the unit ball of `norm` read by effects in the dual unit ball.
pub fn norm_witness(norm: &str, states: &[V2; 2], effects: &[V2; 2]) -> Result<QS2, Refusal> {
    let dual = dual_norm(norm)?;
    for v in states {
        if (norm_sq(v, norm)? - QS2::of(1)).sign() > 0 {
            return refuse(format!("state outside the {norm} unit ball"));
        }
    }
    for f in effects {
        if (norm_sq(f, dual)? - QS2::of(1)).sign() > 0 {
            return refuse(format!("effect outside the {dual} unit ball"));
        }
    }
    let e = |f: usize, v: usize| dot(&effects[f][..], &states[v][..]);
    Ok(e(0, 0) + e(0, 1) + e(1, 0) - e(1, 1))
}

/// The 16 deterministic assignments (a0, a1, b0, b1) in {-1, 1}^4, a0 slowest.
pub fn vertices() -> Vec<[i64; 4]> {
    let mut out = Vec::new();
    for a0 in [-1, 1] {
        for a1 in [-1, 1] {
            for b0 in [-1, 1] {
                for b1 in [-1, 1] {
                    out.push([a0, a1, b0, b1]);
                }
            }
        }
    }
    out
}

pub fn vertex_chsh(v: &[i64; 4]) -> i64 {
    let [a0, a1, b0, b1] = *v;
    a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1
}

/// CHSH of a joint law on the 16 deterministic assignments; refuses anything that is not
/// 16 nonnegative weights summing to 1.
pub fn local_mixture_chsh(weights: &[Q]) -> Result<Q, Refusal> {
    let total_weight = weights.iter().fold(Q::zero(), |s, x| s + x);
    if weights.len() != 16 || weights.iter().any(|x| x.is_negative()) || !total_weight.is_one() {
        return refuse("16 nonnegative normalized joint weights are required");
    }
    Ok(weights.iter().zip(vertices()).fold(Q::zero(), |t, (w, v)| t + w * cb::q(vertex_chsh(&v))))
}

pub fn is_square(n: u64) -> bool {
    let r = isqrt(n);
    r * r == n
}

fn isqrt(n: u64) -> u64 {
    let mut r = 0u64;
    while (r + 1) * (r + 1) <= n {
        r += 1;
    }
    r
}

// ---------------------------------------------------------------- conductor
/// Integer polynomials as coefficient lists, low degree first.
pub type Poly = Vec<Z>;

/// Remainder of `a` by the monic polynomial `m`, with trailing zeros removed.
pub fn poly_mod(a: &Poly, m: &Poly) -> Poly {
    let mut a = a.clone();
    while a.len() >= m.len() {
        let c = a[a.len() - 1].clone();
        if !c.is_zero() {
            let shift = a.len() - m.len();
            for (i, mc) in m.iter().enumerate() {
                a[shift + i] -= &c * mc;
            }
        }
        a.pop();
    }
    while a.last().map_or(false, |x| x.is_zero()) {
        a.pop();
    }
    a
}

pub fn poly_mul(a: &Poly, b: &Poly) -> Poly {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let mut out = vec![Z::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            out[i + j] += x * y;
        }
    }
    out
}

/// Quotient of `a` by the monic `m`; Refusal when the division leaves a remainder.
pub fn poly_div_exact(a: &Poly, m: &Poly) -> Result<Poly, Refusal> {
    if a.len() < m.len() {
        return refuse("inexact cyclotomic division");
    }
    let mut a = a.clone();
    let mut q = vec![Z::zero(); a.len() - m.len() + 1];
    for k in (0..q.len()).rev() {
        let c = a[k + m.len() - 1].clone();
        for (i, mc) in m.iter().enumerate() {
            a[k + i] -= &c * mc;
        }
        q[k] = c;
    }
    if a.iter().any(|x| !x.is_zero()) {
        return refuse("inexact cyclotomic division");
    }
    Ok(q)
}

/// The cyclotomic polynomial Phi_n: x^n - 1 divided by Phi_d for every proper divisor d.
pub fn cyclotomic(n: u64) -> Result<Poly, Refusal> {
    if n < 1 {
        return refuse("n must be a positive int");
    }
    let mut p = vec![Z::zero(); n as usize + 1];
    p[0] = -Z::one();
    p[n as usize] = Z::one();
    for d in 1..n {
        if n % d == 0 {
            p = poly_div_exact(&p, &cyclotomic(d)?)?;
        }
    }
    Ok(p)
}

pub fn is_prime(p: u64) -> bool {
    p >= 2 && (2..=isqrt(p)).all(|d| p % d != 0)
}

fn pow_mod(base: u64, mut exp: u64, m: u64) -> u64 {
    let (mut result, mut b) = (1u128 % m as u128, base as u128 % m as u128);
    while exp > 0 {
        if exp & 1 == 1 {
            result = result * b % m as u128;
        }
        b = b * b % m as u128;
        exp >>= 1;
    }
    result as u64
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sqrt2Certificate {
    /// An integer polynomial in zeta_n that squares to 2 modulo Phi_n.
    Member(Poly),
    /// A prime p = 1 (mod n) modulo which 2 is not a square.
    NonMember(u64),
}

impl Sqrt2Certificate {
    pub fn is_member(&self) -> bool {
        matches!(self, Sqrt2Certificate::Member(_))
    }
}

pub fn sqrt2_certificate(n: u64) -> Result<Sqrt2Certificate, Refusal> {
    if n < 1 {
        return refuse("n must be a positive int");
    }
    if n % 8 == 0 {
        let k = (n / 8) as usize;
        let mut elt = vec![Z::zero(); 3 * k + 1];
        elt[k] = Z::one();
        elt[3 * k] = -Z::one();
        return Ok(Sqrt2Certificate::Member(elt));
    }
    let mut p = n + 1;
    while !(is_prime(p) && p % n == 1 % n && matches!(p % 8, 3 | 5)) {
        p += n;
    }
    Ok(Sqrt2Certificate::NonMember(p))
}

pub fn verify_sqrt2_certificate(n: u64, cert: &Sqrt2Certificate) -> Result<(), Refusal> {
    if n < 1 {
        return refuse("n must be a positive int");
    }
    match cert {
        Sqrt2Certificate::Member(data) => {
            if poly_mod(&poly_mul(data, data), &cyclotomic(n)?) != vec![Z::from(2)] {
                return refuse(format!("certificate does not square to 2 modulo Phi_{n}"));
            }
        }
        Sqrt2Certificate::NonMember(p) => {
            let p = *p;
            if !is_prime(p) || p % n != 1 % n {
                return refuse("nonmember certificate must be a prime p = 1 mod n");
            }
            // Euler: 2 is a non-square mod p
            if pow_mod(2, (p - 1) / 2, p) != p - 1 {
                return refuse(format!("2 is a square mod {p}"));
            }
        }
    }
    Ok(())
}

// ---------------------------------------------------------------- cases
fn rf<T>(r: Result<T, Refusal>) -> Result<T, String> {
    r.map_err(|e| format!("Refusal: {e}"))
}

fn ensure(cond: bool, what: &str) -> Result<(), String> {
    cb::ensure(cond, || what.to_string())
}

fn case_rational_instance() -> Result<J, String> {
    let r = rf(rational_instance(None))?;
    ensure(r.chsh == cb::qf(14, 5) && r.chsh_sq == cb::qf(196, 25), "chsh = 14/5, chsh^2 = 196/25")?;
    ensure(&r.variance_slack + &r.operator_slack == cb::qf(4, 25), "slacks sum to 4/25")?;
    ensure(r.variance_slack.is_zero() && r.operator_slack == cb::qf(4, 25), "variance 0, operator 4/25")?;
    ensure(r.chsh > cb::q(2), "chsh > 2")?;
    rf(require_squared_chsh_bound(&r.chsh))?;
    Ok(J::obj([
        ("chsh", J::s(frac_str(&r.chsh))),
        ("chsh_sq", J::s(frac_str(&r.chsh_sq))),
        ("second_moment", J::s(frac_str(&r.second_moment))),
        ("variance_slack", J::s(frac_str(&r.variance_slack))),
        ("operator_slack", J::s(frac_str(&r.operator_slack))),
    ]))
}

fn case_zeta8_certificate() -> Result<J, String> {
    let (s2v, inv) = (s2(), inv_s2());
    ensure(
        s2v.clone() * s2v.clone() == Z8::of(2) && s2v.conj() == s2v && s2v.clone() * inv.clone() == Z8::of(1),
        "s2^2 = 2, s2 real, s2 * s2^-1 = 1",
    )?;
    let (a0, a1, b0, b1) = zeta8_instance();
    let (b, _b2) = rf(certify_operator_model([&a0, &a1], [&b0, &b1]))?;
    let id = eye::<Z8>(4);
    let w1 = msub(&scale(&inv, &madd(&a0, &a1)), &b0);
    let w2 = msub(&scale(&inv, &msub(&a0, &a1)), &b1);
    let sos = madd(&mat_mul(&dagger(&w1), &w1), &mat_mul(&dagger(&w2), &w2));
    if sos != msub(&scale(&Z8::of(4), &id), &scale(&s2v, &b)) {
        return Err("Refusal: 4I - s2 B = W1^dagger W1 + W2^dagger W2 failed".into());
    }
    let two_s2 = Z8::of(2) * s2v.clone();
    if msub(&scale(&two_s2, &id), &b) != scale(&inv, &sos) {
        return Err("Refusal: 2 s2 I - B = s2^-1 (W1^dagger W1 + W2^dagger W2) failed".into());
    }
    let phi = vec![Z8::of(1), Z8::of(0), Z8::of(0), Z8::of(1)];
    let want: Vec<Z8> = phi.iter().map(|c| two_s2.clone() * c.clone()).collect();
    ensure(mat_vec(&b, &phi) == want, "B phi = 2 s2 phi")?;
    ensure(
        mat_vec(&w1, &phi).iter().chain(mat_vec(&w2, &phi).iter()).all(|c| c.is_zero()),
        "W1 phi = W2 phi = 0",
    )?;
    let ket00 = vec![Z8::of(1), Z8::of(0), Z8::of(0), Z8::of(0)];
    let val = ket00.iter().zip(mat_vec(&b, &ket00)).fold(Z8::zero(), |s, (u, v)| s + u.conj() * v);
    ensure(val == s2v, "<00|B|00> = s2")?;
    Ok(J::obj([
        ("bell_eigenvalue", J::s("2 s2")),
        ("product_state_value", J::s("s2")),
        ("certificates", J::i(3)),
    ]))
}

fn case_norm_admission() -> Result<J, String> {
    let half = QS2::new(cb::q(0), cb::qf(1, 2));
    let basis = [v2(1, 0), v2(0, 1)];
    let diag = [v2(1, 1), v2(1, -1)];
    let l1 = rf(norm_witness("l1", &basis, &diag))?;
    let linf = rf(norm_witness("linf", &diag, &basis))?;
    let l2 = rf(norm_witness("l2", &basis, &[[half.clone(), half.clone()], [half.clone(), -half]]))?;
    ensure(
        l1 == QS2::of(4) && linf == QS2::of(4) && l2 == QS2::of(2) * root2() && l2.clone() * l2.clone() == QS2::of(8),
        "l1 = linf = 4, l2 = 2 sqrt 2",
    )?;
    let mut defects = Vec::new();
    for (n, want) in [("l1", 4), ("linf", -2), ("l2", 0)] {
        let d = rf(parallelogram_defect(&basis[0], &basis[1], n))?;
        ensure(d == QS2::of(want), "basis parallelogram defects 4, -2, 0")?;
        defects.push((n, J::s(d.repr())));
    }
    let u = [QS2::from_q(cb::qf(3, 5)), QS2::from_q(cb::qf(4, 5))];
    let v = [root2(), QS2::of(-1)];
    ensure(rf(parallelogram_defect(&u, &v, "l2"))?.is_zero(), "l2 defect vanishes on a second pair")?;
    Ok(J::obj([
        ("l1", J::s(l1.repr())),
        ("linf", J::s(linf.repr())),
        ("l2", J::s(l2.repr())),
        ("basis_defects", J::obj(defects)),
    ]))
}

fn case_classical_vertices() -> Result<J, String> {
    let values: Vec<i64> = vertices().iter().map(vertex_chsh).collect();
    ensure(
        values.iter().filter(|&&v| v == 2).count() == 8 && values.iter().filter(|&&v| v == -2).count() == 8,
        "eight vertices at 2 and eight at -2",
    )?;
    let weights: Vec<Q> = (1..17).map(|i| cb::qf(i, 136)).collect();
    let mix = rf(local_mixture_chsh(&weights))?;
    ensure(mix.abs() <= cb::q(2), "|mixture| <= 2")?;
    let mut distinct = values.clone();
    distinct.sort();
    distinct.dedup();
    Ok(J::obj([
        ("vertex_values", J::arr(distinct.into_iter().map(J::i))),
        ("positive_mixture", J::s(frac_str(&mix))),
    ]))
}

fn case_deficit_polynomial() -> Result<J, String> {
    let x = QS2::of(2) * root2() - QS2::from_q(cb::qf(14, 5));
    ensure(x.sign() > 0, "14/5 < 2 sqrt 2")?;
    let value = QS2::of(25) * x.clone() * x.clone() + QS2::of(140) * x.clone() - QS2::of(4);
    ensure(value.is_zero(), "25x^2 + 140x - 4 = 0")?;
    let disc: u64 = 140 * 140 + 4 * 25 * 4;
    ensure(disc == 20000 && !is_square(disc), "25x^2 + 140x - 4 is irreducible over Q")?;
    ensure(!x.b.is_zero(), "x is not rational, so the quadratic is its minimal polynomial")?;
    Ok(J::obj([
        ("deficit", J::s(x.repr())),
        ("minimal_polynomial", J::s("25*x^2 + 140*x - 4")),
        ("discriminant", J::i(disc)),
    ]))
}

fn case_conductor_eight() -> Result<J, String> {
    let mut members = Vec::new();
    for n in 1..=N_MAX {
        let cert = rf(sqrt2_certificate(n))?;
        rf(verify_sqrt2_certificate(n, &cert))?;
        if cert.is_member() != (n % 8 == 0) {
            return Err(format!("Refusal: wrong verdict at n = {n}"));
        }
        if cert.is_member() {
            members.push(n);
        }
    }
    Ok(J::obj([
        ("range", J::arr([J::i(1), J::i(N_MAX)])),
        ("members", J::arr(members.into_iter().map(J::i))),
    ]))
}

fn case_zeta8_carries_sqrt2() -> Result<J, String> {
    // s2 = z - z^3 is the n = 8 member certificate
    ensure(
        rf(sqrt2_certificate(8))? == Sqrt2Certificate::Member(cb::ivec(&[0, 1, 0, -1])),
        "the n = 8 certificate is z - z^3",
    )?;
    Ok(J::obj([("s2", J::s("z - z^3"))]))
}

// ---------------------------------------------------------------- refusals
fn refuse_pr_box() -> Result<(), Refusal> {
    let pr = [1i64, 1, 1, -1];
    let value = pr[0] + pr[1] + pr[2] - pr[3];
    if value != 4 {
        return Ok(()); // broken setup: reported as not refused
    }
    require_squared_chsh_bound(&cb::q(value))
}

fn refuse_pr_signed_section() -> Result<(), Refusal> {
    let weights: Vec<Q> = vertices().iter().map(|v| cb::qf(1 + vertex_chsh(v), 16)).collect();
    let negative = weights.iter().filter(|w| **w == cb::qf(-1, 16)).count();
    if !weights.iter().fold(Q::zero(), |s, x| s + x).is_one() || negative != 8 {
        return Ok(()); // broken setup: reported as not refused
    }
    local_mixture_chsh(&weights).map(|_| ())
}

fn refuse_non_involution() -> Result<(), Refusal> {
    rational_instance(Some(scale(&QI::of(2), &lift::<QI>(&X2)))).map(|_| ())
}

fn refuse_noncommuting_legs() -> Result<(), Refusal> {
    let (z, x, i2) = (lift::<QI>(&Z2), lift::<QI>(&X2), lift::<QI>(&I2));
    certify_operator_model([&kron(&z, &i2), &kron(&x, &i2)], [&kron(&x, &i2), &kron(&i2, &z)]).map(|_| ())
}

fn refuse_non_hermitian() -> Result<(), Refusal> {
    // an involution that is not Hermitian
    let j = vec![vec![QI::of(1), QI::of(1)], vec![QI::of(0), QI::of(-1)]];
    let (z, x, i2) = (lift::<QI>(&Z2), lift::<QI>(&X2), lift::<QI>(&I2));
    certify_operator_model([&kron(&j, &i2), &kron(&x, &i2)], [&kron(&i2, &z), &kron(&i2, &x)]).map(|_| ())
}

fn refuse_l2_with_l1_effects() -> Result<(), Refusal> {
    norm_witness("l2", &[v2(1, 0), v2(0, 1)], &[v2(1, 1), v2(1, -1)]).map(|_| ())
}

fn refuse_forged_certificate() -> Result<(), Refusal> {
    let (z, x, i2) = (lift::<QI>(&Z2), lift::<QI>(&X2), lift::<QI>(&I2));
    let (a0, a1, b0, b1) = (kron(&z, &i2), kron(&x, &i2), kron(&i2, &z), kron(&i2, &x));
    let s = chsh_operator(&a0, &a1, &b0, &b1);
    let id = eye::<QI>(4);
    let q = mat_mul(&mat_mul(&a0, &a1), &mat_mul(&b1, &b0));
    let p = mat_mul(&mat_mul(&a0, &a1), &mat_mul(&b0, &b1));
    verify_sos_certificate(&mat_mul(&s, &s), &madd(&id, &p), &madd(&id, &q)) // sign of q flipped
}

fn refuse_forged_conductor() -> Result<(), Refusal> {
    verify_sqrt2_certificate(12, &Sqrt2Certificate::Member(cb::ivec(&[0, 1, 0, -1])))
}

fn refuse_wrong_nonmember_prime() -> Result<(), Refusal> {
    verify_sqrt2_certificate(8, &Sqrt2Certificate::NonMember(17))
}

type ValidCase = (&'static str, fn() -> Result<J, String>);
type RefusalCase = (&'static str, fn() -> Result<(), Refusal>);

pub const VALID: [ValidCase; 7] = [
    ("valid:rational_qi_instance_14_5", case_rational_instance),
    ("valid:zeta8_sos_certificate", case_zeta8_certificate),
    ("valid:norm_admission_witnesses", case_norm_admission),
    ("valid:classical_vertices_and_mixture", case_classical_vertices),
    ("valid:deficit_minimal_polynomial", case_deficit_polynomial),
    ("valid:conductor_eight_1_to_48", case_conductor_eight),
    ("valid:zeta8_element_is_conductor_certificate", case_zeta8_carries_sqrt2),
];

pub const REFUSALS: [RefusalCase; 9] = [
    ("refusal:pr_box_squared_bound", refuse_pr_box),
    ("refusal:pr_signed_global_section", refuse_pr_signed_section),
    ("refusal:non_involution_2X", refuse_non_involution),
    ("refusal:noncommuting_legs", refuse_noncommuting_legs),
    ("refusal:non_hermitian_involution", refuse_non_hermitian),
    ("refusal:l2_with_l1_dual_effects", refuse_l2_with_l1_effects),
    ("refusal:forged_sos_certificate", refuse_forged_certificate),
    ("refusal:forged_conductor_12", refuse_forged_conductor),
    ("refusal:nonmember_prime_at_8", refuse_wrong_nonmember_prime),
];

/// One control. `detail` is a JSON object for an accepted valid control and a string otherwise.
#[derive(Clone, Debug)]
pub struct Case {
    pub case: &'static str,
    pub expect: &'static str,
    pub ok: bool,
    pub detail: J,
}

pub fn run_cases() -> Vec<Case> {
    let mut out = Vec::new();
    for (name, f) in VALID {
        let (detail, ok) = match f() {
            Ok(d) => (d, true),
            Err(e) => (J::s(format!("valid control failed: {e}")), false),
        };
        out.push(Case { case: name, expect: "accept", ok, detail });
    }
    for (name, f) in REFUSALS {
        let (detail, ok) = match f() {
            Ok(()) => (J::s("NOT refused"), false),
            Err(e) => (J::s(format!("refused: {e}")), true),
        };
        out.push(Case { case: name, expect: "refuse", ok, detail });
    }
    out
}

/// Python `repr` of a report detail (strings are plain ASCII without quotes or backslashes).
pub fn py_repr(v: &J) -> String {
    match v {
        J::Null => "None".into(),
        J::Bool(b) => if *b { "True" } else { "False" }.into(),
        J::Int(i) => i.to_string(),
        J::Num(t) => t.clone(),
        J::Str(s) => format!("'{s}'"),
        J::Arr(a) => format!("[{}]", a.iter().map(py_repr).collect::<Vec<_>>().join(", ")),
        J::Obj(m) => {
            format!("{{{}}}", m.iter().map(|(k, x)| format!("'{k}': {}", py_repr(x))).collect::<Vec<_>>().join(", "))
        }
    }
}

pub fn main(args: &[String]) -> i32 {
    let json = match cb::parse_json_flag("check_tsirelson_sos", args) {
        Ok(j) => j,
        Err(code) => return code,
    };
    let res = run_cases();
    let good = res.iter().all(|r| r.ok);
    if json {
        let cases = res.iter().map(|r| {
            J::obj([
                ("case", J::s(r.case)),
                ("expect", J::s(r.expect)),
                ("ok", J::Bool(r.ok)),
                ("detail", r.detail.clone()),
            ])
        });
        let rep = J::obj([("label", J::s("FINITE_COMPUTATION")), ("ok", J::Bool(good)), ("cases", J::arr(cases))]);
        println!("{}", jsonw::dumps_indent(&rep, 1));
    } else {
        for r in &res {
            let detail = match &r.detail {
                J::Str(s) => s.clone(),
                other => py_repr(other),
            };
            println!("{} {}: {}", if r.ok { "ok  " } else { "FAIL" }, r.case, detail);
        }
        let na = res.iter().filter(|r| r.expect == "accept").count();
        let nr = res.iter().filter(|r| r.expect == "refuse").count();
        println!(
            "summary: {}/{} cases ok ({} valid accepted, {} adversarial refused) FINITE_COMPUTATION: {}",
            res.iter().filter(|r| r.ok).count(),
            res.len(),
            na,
            nr,
            if good { "PASS" } else { "FAIL" }
        );
    }
    if good {
        0
    } else {
        1
    }
}
