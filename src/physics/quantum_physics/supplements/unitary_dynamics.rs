//! Rational rotations from Pythagorean triples, orbits under a unitary, and the
//! two-squares criterion on the norm ratio of two vectors.
//!
//! Port of `code/python/src/wdp/quantum_supplements/unitary_dynamics.py` and
//! `unitary_reach.py` (a one-line alias, kept as [`verify_two_squares_reachability`]).
//!
//! [`check_ray_reachability`] decides whether `N(v1) / N(v2)` is a norm from `Q(i)`,
//! i.e. a sum of two rational squares. For `n/d` in lowest terms this holds iff every
//! prime `p = 3 mod 4` has even exponent in `n d`; the factorisation is by trial
//! division, so cost grows with the square root of `n d`. The field `reachable` is that
//! criterion. The Lean module `RationalUnitaryReachability.lean`
//! (`ray_reachable_iff_gaussian_norm`) states that this criterion is equivalent to ray
//! reachability in its setting; this function neither constructs a unitary nor checks
//! the Lean statement.

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

use super::core::{refuse, square, GMatrix, Gq, Outcome, RefusalCode, Q};
use super::linalg_utils::{gmat_dagger, gmat_eye, gmat_mul};

/// `[[a/c, -b/c], [b/c, a/c]]` for `a^2 + b^2 = c^2`, `c != 0`.
pub fn pythagorean_unitary_2x2(a: &BigInt, b: &BigInt, c: &BigInt) -> Outcome<GMatrix> {
    if c.is_zero() {
        return refuse(RefusalCode::InvalidInput, "Hypotenuse c cannot be zero");
    }
    if a * a + b * b != c * c {
        return refuse(
            RefusalCode::CertificateMismatch,
            format!("{a}^2 + {b}^2 != {c}^2"),
        );
    }
    let f = |x: &BigInt| Gq::real(Q::new(x.clone(), c.clone()));
    let u = vec![vec![f(a), f(&-b)], vec![f(b), f(a)]];
    if gmat_mul(&gmat_dagger(&u)?, &u)? != gmat_eye(2) {
        return refuse(RefusalCode::CertificateMismatch, "Constructed matrix is not unitary");
    }
    Ok(u)
}

/// Whether the integer `m >= 1` is a sum of two integer squares: every prime
/// `p = 3 mod 4` divides it to an even power. Trial division.
pub fn is_sum_of_two_squares(m: &BigInt) -> bool {
    if !m.is_positive() {
        return m.is_zero();
    }
    let mut rest = m.clone();
    let mut d = BigInt::from(2);
    let four = BigInt::from(4);
    let three = BigInt::from(3);
    while &d * &d <= rest {
        let mut e = 0u64;
        while (&rest % &d).is_zero() {
            rest /= &d;
            e += 1;
        }
        if e % 2 == 1 && d.mod_floor(&four) == three {
            return false;
        }
        d += 1;
    }
    !(rest > BigInt::one() && rest.mod_floor(&four) == three)
}

/// Whether a positive rational is a sum of two rational squares.
pub fn is_sum_of_two_squares_rational(x: &Q) -> bool {
    x.is_positive() && is_sum_of_two_squares(&(x.numer() * x.denom()))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReachabilityCertificate {
    pub v1: Vec<Gq>,
    pub v2: Vec<Gq>,
    pub reachable: bool,
    pub norm_sq_1: Q,
    pub norm_sq_2: Q,
    pub ratio_sq: Q,
    pub prime_factorization_satisfies: bool,
}

pub fn check_ray_reachability(v1: &[Gq], v2: &[Gq]) -> Outcome<ReachabilityCertificate> {
    if v1.len() != v2.len() || v1.is_empty() {
        return refuse(
            RefusalCode::InvalidInput,
            "Vectors must have matching non-zero lengths",
        );
    }
    let n1: Q = v1.iter().map(Gq::norm_sq).sum();
    let n2: Q = v2.iter().map(Gq::norm_sq).sum();
    if n1.is_zero() || n2.is_zero() {
        return refuse(RefusalCode::InvalidInput, "Vectors must be nonzero");
    }
    let ratio = &n1 / &n2;
    let ok = is_sum_of_two_squares_rational(&ratio);
    Ok(ReachabilityCertificate {
        v1: v1.to_vec(),
        v2: v2.to_vec(),
        reachable: ok,
        norm_sq_1: n1,
        norm_sq_2: n2,
        ratio_sq: ratio,
        prime_factorization_satisfies: ok,
    })
}

/// Alias kept from `unitary_reach.py`.
pub fn verify_two_squares_reachability(v1: &[Gq], v2: &[Gq]) -> Outcome<ReachabilityCertificate> {
    check_ray_reachability(v1, v2)
}

/// `[psi, U psi, ..., U^steps psi]` after checking `U^dagger U = I`.
pub fn discrete_unitary_orbit(u: &[Vec<Gq>], state: &[Gq], steps: usize) -> Outcome<Vec<Vec<Gq>>> {
    let dim = square(u, "U")?;
    if dim != state.len() {
        return refuse(
            RefusalCode::InvalidInput,
            "Matrix dimension must match state vector length",
        );
    }
    if gmat_mul(&gmat_dagger(u)?, u)? != gmat_eye(dim) {
        return refuse(RefusalCode::CertificateMismatch, "Matrix U is not unitary");
    }
    let mut orbit = vec![state.to_vec()];
    for _ in 0..steps {
        let cur = orbit.last().map(Vec::as_slice).unwrap_or(&[]);
        let next: Vec<Gq> = (0..dim)
            .map(|i| {
                (0..dim).fold(Gq::zero(), |acc, j| &acc + &(&u[i][j] * &cur[j]))
            })
            .collect();
        orbit.push(next);
    }
    Ok(orbit)
}
