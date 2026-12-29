//! Runnable regression check behind VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL (Smolin 2015).
//!
//! What is checked. On a declared list of instances, in one, two and three space dimensions,
//! with exact rational arithmetic only (no floating point):
//!
//! (1) the Euler-Lagrange expression dL/drho - sum_c d_c (dL/d rho_c) of L = (hbar^2/8m) |grad rho|^2 / rho,
//!     evaluated on rho = a^2, equals Q = -(hbar^2/2m) Lap a / a;
//! (2) the Schroedinger residual i hbar psi_t + (hbar^2/2m) Lap psi - V psi of psi = a exp(iS/hbar),
//!     divided by the phase, equals -a (S_t + |grad S|^2/2m + V + Q) + (i hbar / 2a)(rho_t + div(rho grad S/m)),
//!     split into its real and its imaginary part;
//! (3) without Q in the Hamilton-Jacobi bracket the real part of the residual differs from the
//!     classical bracket term by -Q a, and for the stationary instances (S = -e t, V = e, a static, so the
//!     classical bracket and the continuity term vanish) the real part is -Q a and the imaginary part is 0.
//!
//! Every identity is multiplied through by the power of a (or rho) that clears the denominators, so
//! each check is an equality of polynomials in x, y, z, t with rational coefficients. The phase is never
//! expanded by hand: the derivative of f exp(iS/hbar) is computed from the product rule with
//! d(exp(iS/hbar)) = (i d S / hbar) exp(iS/hbar), on pairs (real part, imaginary part).
//!
//! What is not checked. These are identities on the listed polynomial instances, not a proof for all
//! functions. The general ring identities are in `lean4/VarietyFisher.lean`. The partial derivatives
//! dL/d rho and dL/d rho_c are written out here by hand, so reading the Euler-Lagrange expression as the
//! functional derivative of the integral of L is an admission, not something this file tests. Nodal
//! amplitudes (a = 0) are not covered, because the identities are cleared by powers of a. The large-N
//! limit that produces the Fisher term in the source is not touched.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};
use std::collections::BTreeMap;
use std::ops::{Add, Mul, Sub};

type Exp = [u32; 4];

fn q(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

/// Sparse polynomial over the rationals in x, y, z, t (variable indices 0..4). Zero coefficients are never stored,
/// so structural equality is equality of polynomials.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Poly {
    terms: BTreeMap<Exp, BigRational>,
}

impl Poly {
    fn zero() -> Poly {
        Poly { terms: BTreeMap::new() }
    }

    /// Build from (numerator, denominator, exponents of x, y, z, t).
    fn from_terms(list: &[(i64, i64, Exp)]) -> Poly {
        let mut p = Poly::zero();
        for &(n, d, e) in list {
            p.add_term(e, q(n, d));
        }
        p
    }

    fn constant(c: BigRational) -> Poly {
        let mut p = Poly::zero();
        p.add_term([0; 4], c);
        p
    }

    fn add_term(&mut self, e: Exp, c: BigRational) {
        if c.is_zero() {
            return;
        }
        let entry = self.terms.entry(e).or_insert_with(BigRational::zero);
        *entry += c;
        if entry.is_zero() {
            self.terms.remove(&e);
        }
    }

    fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    fn scale(&self, c: &BigRational) -> Poly {
        let mut out = Poly::zero();
        for (e, k) in &self.terms {
            out.add_term(*e, k * c);
        }
        out
    }

    fn neg(&self) -> Poly {
        self.scale(&-BigRational::one())
    }

    /// Partial derivative with respect to variable `v` (0 = x, 1 = y, 2 = z, 3 = t).
    fn diff(&self, v: usize) -> Poly {
        let mut out = Poly::zero();
        for (e, k) in &self.terms {
            if e[v] > 0 {
                let mut e2 = *e;
                e2[v] -= 1;
                out.add_term(e2, k * BigRational::from_integer(BigInt::from(e[v])));
            }
        }
        out
    }

    /// The polynomial with the variable `v` set to 0.
    fn at_zero(&self, v: usize) -> Poly {
        let mut out = Poly::zero();
        for (e, k) in &self.terms {
            if e[v] == 0 {
                out.add_term(*e, k.clone());
            }
        }
        out
    }

    fn pow(&self, n: u32) -> Poly {
        let mut out = Poly::constant(BigRational::one());
        for _ in 0..n {
            out = &out * self;
        }
        out
    }
}

impl<'a> Add<&'a Poly> for &'a Poly {
    type Output = Poly;
    fn add(self, o: &Poly) -> Poly {
        let mut out = self.clone();
        for (e, k) in &o.terms {
            out.add_term(*e, k.clone());
        }
        out
    }
}

impl<'a> Sub<&'a Poly> for &'a Poly {
    type Output = Poly;
    fn sub(self, o: &Poly) -> Poly {
        let mut out = self.clone();
        for (e, k) in &o.terms {
            out.add_term(*e, -k.clone());
        }
        out
    }
}

impl<'a> Mul<&'a Poly> for &'a Poly {
    type Output = Poly;
    fn mul(self, o: &Poly) -> Poly {
        let mut out = Poly::zero();
        for (e1, k1) in &self.terms {
            for (e2, k2) in &o.terms {
                let e = [e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2], e1[3] + e2[3]];
                out.add_term(e, k1 * k2);
            }
        }
        out
    }
}

const T: usize = 3;

/// Laplacian in the first `d` coordinates.
fn lap(f: &Poly, d: usize) -> Poly {
    let mut out = Poly::zero();
    for c in 0..d {
        out = &out + &f.diff(c).diff(c);
    }
    out
}

fn grad_sq(f: &Poly, d: usize) -> Poly {
    let mut out = Poly::zero();
    for c in 0..d {
        let g = f.diff(c);
        out = &out + &(&g * &g);
    }
    out
}

/// A declared instance: amplitude, phase, potential and the constants hbar and m.
struct Inst {
    a: Poly,
    s: Poly,
    v: Poly,
    hbar: BigRational,
    m: BigRational,
    d: usize,
}

fn amplitudes() -> Vec<Poly> {
    vec![
        // 1 + x^2 + y^2 + z^2 + t y
        Poly::from_terms(&[
            (1, 1, [0, 0, 0, 0]),
            (1, 1, [2, 0, 0, 0]),
            (1, 1, [0, 2, 0, 0]),
            (1, 1, [0, 0, 2, 0]),
            (1, 1, [0, 1, 0, 1]),
        ]),
        // 2 + x^2 + t x^2 + y^2/2 + z^2
        Poly::from_terms(&[
            (2, 1, [0, 0, 0, 0]),
            (1, 1, [2, 0, 0, 0]),
            (1, 1, [2, 0, 0, 1]),
            (1, 2, [0, 2, 0, 0]),
            (1, 1, [0, 0, 2, 0]),
        ]),
        // 3 + x^3 - t y^2 + 2 z^2 + x y
        Poly::from_terms(&[
            (3, 1, [0, 0, 0, 0]),
            (1, 1, [3, 0, 0, 0]),
            (-1, 1, [0, 2, 0, 1]),
            (2, 1, [0, 0, 2, 0]),
            (1, 1, [1, 1, 0, 0]),
        ]),
        // 1/2 + x y + x^3 + t^2 x^2 + y^2 z + z^3
        Poly::from_terms(&[
            (1, 2, [0, 0, 0, 0]),
            (1, 1, [1, 1, 0, 0]),
            (1, 1, [3, 0, 0, 0]),
            (1, 1, [2, 0, 0, 2]),
            (1, 1, [0, 2, 1, 0]),
            (1, 1, [0, 0, 3, 0]),
        ]),
    ]
}

fn phases() -> Vec<Poly> {
    vec![
        // x^2 + t y + z^3
        Poly::from_terms(&[(1, 1, [2, 0, 0, 0]), (1, 1, [0, 1, 0, 1]), (1, 1, [0, 0, 3, 0])]),
        // t x^2 + y z + x/3
        Poly::from_terms(&[(1, 1, [2, 0, 0, 1]), (1, 1, [0, 1, 1, 0]), (1, 3, [1, 0, 0, 0])]),
        // x^3/2 + t y - x z^2 + t^2
        Poly::from_terms(&[(1, 2, [3, 0, 0, 0]), (1, 1, [0, 1, 0, 1]), (-1, 1, [1, 0, 2, 0]), (1, 1, [0, 0, 0, 2])]),
    ]
}

fn potentials() -> Vec<Poly> {
    vec![
        // x^2 + y z + t
        Poly::from_terms(&[(1, 1, [2, 0, 0, 0]), (1, 1, [0, 1, 1, 0]), (1, 1, [0, 0, 0, 1])]),
        // t x y / 3 + z^2 - 2
        Poly::from_terms(&[(1, 3, [1, 1, 0, 1]), (1, 1, [0, 0, 2, 0]), (-2, 1, [0, 0, 0, 0])]),
    ]
}

/// (hbar, m), none of them 1.
fn constants() -> Vec<(BigRational, BigRational)> {
    vec![(q(3, 2), q(2, 3)), (q(2, 1), q(5, 1)), (q(1, 3), q(7, 2))]
}

fn instances() -> Vec<Inst> {
    let mut out = Vec::new();
    for d in 1..=3 {
        for a in amplitudes() {
            for s in phases() {
                for v in potentials() {
                    for (hbar, m) in constants() {
                        out.push(Inst { a: a.clone(), s: s.clone(), v: v.clone(), hbar, m, d });
                    }
                }
            }
        }
    }
    out
}

/// Stationary instances: S = -e t, V = e (constants hbar, m as above), a independent of t.
fn stationary_instances() -> Vec<Inst> {
    let mut out = Vec::new();
    for d in 1..=3 {
        for a in amplitudes() {
            for (hbar, m) in constants() {
                for e in [q(3, 2), q(-5, 7)] {
                    out.push(Inst {
                        a: a.at_zero(T),
                        s: Poly::from_terms(&[(1, 1, [0, 0, 0, 1])]).scale(&-e.clone()),
                        v: Poly::constant(e),
                        hbar: hbar.clone(),
                        m: m.clone(),
                        d,
                    });
                }
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------------------------
// Item (1): Euler-Lagrange derivative of k (grad rho)^2 / rho, k = coefficient.
// ---------------------------------------------------------------------------------------------

/// rho^2 times (dL/d rho - sum_c d_c dL/d rho_c) for L = k |grad rho|^2 / rho on rho = a^2, as a polynomial.
/// dL/d rho = -k P / rho^2 with P = |grad rho|^2, dL/d rho_c = 2 k rho_c / rho, and
/// d_c (N / rho) = (rho d_c N - N d_c rho) / rho^2.
fn el_times_rho_squared(a: &Poly, k: &BigRational, d: usize) -> Poly {
    let rho = a * a;
    let p = grad_sq(&rho, d);
    let mut out = p.scale(&-k.clone());
    for c in 0..d {
        let n = rho.diff(c).scale(&(k * q(2, 1)));
        let dq = &(&rho * &n.diff(c)) - &(&n * &rho.diff(c));
        out = &out - &dq;
    }
    out
}

/// rho^2 Q = a^4 Q = -(hbar^2/2m) a^3 Lap a.
fn q_times_rho_squared(a: &Poly, hbar: &BigRational, m: &BigRational, d: usize) -> Poly {
    let c = -(hbar * hbar) / (m * q(2, 1));
    (&a.pow(3) * &lap(a, d)).scale(&c)
}

fn fisher_coefficient(hbar: &BigRational, m: &BigRational, denominator: i64) -> BigRational {
    hbar * hbar / (m * q(denominator, 1))
}

fn el_identity_holds(i: &Inst, denominator: i64) -> bool {
    let k = fisher_coefficient(&i.hbar, &i.m, denominator);
    el_times_rho_squared(&i.a, &k, i.d) == q_times_rho_squared(&i.a, &i.hbar, &i.m, i.d)
}

// ---------------------------------------------------------------------------------------------
// Item (2) and (3): the residual of a exp(iS/hbar).
// ---------------------------------------------------------------------------------------------

type Pair = (Poly, Poly);

/// d_v (f exp(iS/hbar)) / exp(iS/hbar) for f = u + i w: (u_v - w S_v/hbar, w_v + u S_v/hbar).
fn d_phase(f: &Pair, v: usize, s: &Poly, hbar: &BigRational) -> Pair {
    let sv = s.diff(v).scale(&(BigRational::one() / hbar));
    (&f.0.diff(v) - &(&f.1 * &sv), &f.1.diff(v) + &(&f.0 * &sv))
}

/// (real part, imaginary part) of (i hbar psi_t + (hbar^2/2m) Lap psi - V psi) / exp(iS/hbar), psi = a exp(iS/hbar).
fn residual(i: &Inst) -> (Poly, Poly) {
    let psi: Pair = (i.a.clone(), Poly::zero());
    let pt = d_phase(&psi, T, &i.s, &i.hbar);
    let mut lap_re = Poly::zero();
    let mut lap_im = Poly::zero();
    for c in 0..i.d {
        let second = d_phase(&d_phase(&psi, c, &i.s, &i.hbar), c, &i.s, &i.hbar);
        lap_re = &lap_re + &second.0;
        lap_im = &lap_im + &second.1;
    }
    let half = &i.hbar * &i.hbar / (&i.m * q(2, 1));
    // i hbar (u + i w) = -hbar w + i hbar u
    let re = &(&pt.1.scale(&-i.hbar.clone()) + &lap_re.scale(&half)) - &(&i.v * &i.a);
    let im = &pt.0.scale(&i.hbar) + &lap_im.scale(&half);
    (re, im)
}

/// S_t + |grad S|^2 / 2m + V, the classical Hamilton-Jacobi bracket.
fn hj_classical(i: &Inst) -> Poly {
    let kin = grad_sq(&i.s, i.d).scale(&(BigRational::one() / (&i.m * q(2, 1))));
    &(&i.s.diff(T) + &kin) + &i.v
}

/// rho_t + div(rho grad S / m) with rho = a^2.
fn continuity(i: &Inst) -> Poly {
    let rho = &i.a * &i.a;
    let mut out = rho.diff(T);
    for c in 0..i.d {
        out = &out + &(&rho * &i.s.diff(c)).diff(c).scale(&(BigRational::one() / &i.m));
    }
    out
}

/// a Q = -(hbar^2/2m) Lap a, the numerator of Q over a.
fn q_numerator(i: &Inst) -> Poly {
    lap(&i.a, i.d).scale(&(-(&i.hbar * &i.hbar) / (&i.m * q(2, 1))))
}

/// Real part of (2), times a: a Re = -a^2 (HJ) - [with Q] a (aQ).
fn real_part_identity_holds(i: &Inst, include_q: bool) -> bool {
    let (re, _) = residual(i);
    let a2 = &i.a * &i.a;
    let mut rhs = (&a2 * &hj_classical(i)).neg();
    if include_q {
        rhs = &rhs - &(&i.a * &q_numerator(i));
    }
    &i.a * &re == rhs
}

/// Imaginary part of (2), times 2a: 2a Im = sign * hbar * (rho_t + div(rho grad S / m)).
fn imaginary_part_identity_holds(i: &Inst, sign: i64) -> bool {
    let (_, im) = residual(i);
    let lhs = (&i.a * &im).scale(&q(2, 1));
    lhs == continuity(i).scale(&(&i.hbar * q(sign, 1)))
}

/// Item (3) in the general form, times a: a (Re + a HJ) = -a (aQ), i.e. Re + a HJ = -Q a.
fn without_q_difference_is_minus_qa(i: &Inst) -> bool {
    let (re, _) = residual(i);
    let lhs = &i.a * &(&re + &(&i.a * &hj_classical(i)));
    lhs == (&i.a * &q_numerator(i)).neg()
}

// ---------------------------------------------------------------------------------------------
// Tests.
// ---------------------------------------------------------------------------------------------

#[test]
fn polynomial_type_basics() {
    let x = Poly::from_terms(&[(1, 1, [1, 0, 0, 0])]);
    let one = Poly::constant(BigRational::one());
    // (x + 1)^2 = x^2 + 2x + 1, its derivative is 2x + 2, and p - p = 0 stores no terms.
    let p = &x + &one;
    let sq = &p * &p;
    assert_eq!(sq, Poly::from_terms(&[(1, 1, [2, 0, 0, 0]), (2, 1, [1, 0, 0, 0]), (1, 1, [0; 4])]));
    assert_eq!(sq.diff(0), Poly::from_terms(&[(2, 1, [1, 0, 0, 0]), (2, 1, [0; 4])]));
    assert!(sq.diff(1).is_zero());
    assert!((&sq - &sq).is_zero());
    assert_eq!(p.pow(3).diff(0), (&p * &p).scale(&q(3, 1)));
    let xt = Poly::from_terms(&[(1, 1, [1, 0, 0, 1])]);
    assert_eq!(xt.at_zero(T), Poly::zero());
    assert_eq!(xt.diff(T), x);
}

#[test]
fn instance_list_meets_the_declared_requirements() {
    let amps = amplitudes();
    assert!(amps.len() >= 4);
    for a in &amps {
        assert!(a.terms.contains_key(&[0; 4]), "amplitude needs a nonzero constant term");
        assert!(!a.diff(T).is_zero(), "amplitude should depend on t");
    }
    assert!(phases().len() >= 3);
    assert!(phases().iter().all(|s| !s.diff(T).is_zero()));
    assert!(potentials().len() >= 2);
    assert!(constants().iter().any(|(h, m)| *h != q(1, 1) && *m != q(1, 1)));
    assert_eq!(instances().len(), 3 * 4 * 3 * 2 * 3);
    // The checks must not be vacuous: Q and the continuity term are nonzero on every instance.
    for i in instances() {
        assert!(!q_numerator(&i).is_zero());
        assert!(!continuity(&i).is_zero());
    }
}

#[test]
fn euler_lagrange_of_fisher_term_is_q_in_one_two_three_dimensions() {
    for i in instances() {
        assert!(el_identity_holds(&i, 8), "d = {}", i.d);
    }
}

#[test]
fn residual_splits_into_hamilton_jacobi_with_q_and_continuity() {
    for i in instances() {
        assert!(real_part_identity_holds(&i, true), "real part, d = {}", i.d);
        assert!(imaginary_part_identity_holds(&i, 1), "imaginary part, d = {}", i.d);
    }
}

#[test]
fn without_q_the_real_part_is_minus_q_a() {
    for i in instances() {
        assert!(without_q_difference_is_minus_qa(&i), "d = {}", i.d);
        // The imaginary part is unchanged by dropping Q from the bracket.
        assert!(imaginary_part_identity_holds(&i, 1));
    }
    // Stationary instances: the classical bracket and the continuity term vanish, so the real part
    // is -Q a = (hbar^2/2m) Lap a and the imaginary part is 0, with no clearing needed.
    for i in stationary_instances() {
        assert!(hj_classical(&i).is_zero());
        assert!(continuity(&i).is_zero());
        let (re, im) = residual(&i);
        assert!(!q_numerator(&i).is_zero());
        assert_eq!(re, q_numerator(&i).neg(), "d = {}", i.d);
        assert!(im.is_zero());
    }
}

#[test]
fn controls_fail() {
    // Item (1): the coefficient 1/4 in place of 1/8 breaks the identity; 1/8 passes.
    for i in instances() {
        assert!(el_identity_holds(&i, 8));
        assert!(!el_identity_holds(&i, 4), "d = {}", i.d);
    }
    // Item (2): with Q left out the real part identity fails; with Q it passes.
    for i in instances() {
        assert!(real_part_identity_holds(&i, true));
        assert!(!real_part_identity_holds(&i, false), "d = {}", i.d);
    }
    // Item (2): the continuity term with the wrong sign fails; with the right sign it passes.
    for i in instances() {
        assert!(imaginary_part_identity_holds(&i, 1));
        assert!(!imaginary_part_identity_holds(&i, -1), "d = {}", i.d);
    }
    // Item (3): on the stationary instances the real part is not 0 (that would be the case without Q)
    // and not +Q a.
    for i in stationary_instances() {
        let (re, _) = residual(&i);
        assert!(!re.is_zero());
        assert_ne!(re, q_numerator(&i));
    }
}
