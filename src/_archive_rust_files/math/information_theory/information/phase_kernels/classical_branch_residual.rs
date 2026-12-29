//! DER-11514 (`OWE-3012..3018`). Classical-branch residual and Madelung identity over `Q(i)[[x]]`.
//!
//! Mirrors `fm/lean/Math/PhaseKernels/ClassicalBranchResidual.lean`:
//! - exact formal power series over `Q(i)` truncated at degree `cap`;
//! - 1D stationary/time-dependent Madelung identity and stationary Gaussian-at-rest series
//!   `a(x) = sum_{m>=0} (-1/(4 sigma^2))^m / m! * x^(2m)`, where `H = 0` and `C = 0` at `phi = 0, V = 0`,
//!   while the Schrodinger residual at `x = 0` equals `-hbar^2 / (4 m sigma^2) != 0`;
//! - plane-wave envelope `a(x) = a0` gives zero Bohmian numerator `S[a0] = 0`;
//! - finite integer Dirichlet step `D(a_prev, a_curr + e, a_next) - D(a_prev, a_curr, a_next)
//!   == -2 e (a_next + a_prev - 2 a_curr) + 2 e^2`.
//! Exact `BigRational` and `i128` arithmetic only; zero floating point.

use super::qi_matrix_cayley::{qi_add, qi_mul, qi_sub, qi_zero, Qi};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};

pub fn rat_i64(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

pub fn rat_frac(num: i64, den: i64) -> BigRational {
    BigRational::new(BigInt::from(num), BigInt::from(den))
}

pub fn qi_real(r: BigRational) -> Qi {
    (r, BigRational::zero())
}

pub fn qi_imag(im: BigRational) -> Qi {
    (BigRational::zero(), im)
}

/// Truncated formal power series `sum_{k=0}^{coeffs.len()-1} coeffs[k] x^k` over `Q(i)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TruncSeriesQi {
    pub coeffs: Vec<Qi>,
}

impl TruncSeriesQi {
    pub fn zero(len: usize) -> Self {
        Self {
            coeffs: vec![qi_zero(); len],
        }
    }

    pub fn constant(len: usize, c: Qi) -> Self {
        let mut coeffs = vec![qi_zero(); len];
        if len > 0 {
            coeffs[0] = c;
        }
        Self { coeffs }
    }

    pub fn add(&self, rhs: &Self) -> Self {
        let len = self.coeffs.len().min(rhs.coeffs.len());
        Self {
            coeffs: (0..len)
                .map(|k| qi_add(&self.coeffs[k], &rhs.coeffs[k]))
                .collect(),
        }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        let len = self.coeffs.len().min(rhs.coeffs.len());
        Self {
            coeffs: (0..len)
                .map(|k| qi_sub(&self.coeffs[k], &rhs.coeffs[k]))
                .collect(),
        }
    }

    pub fn scale(&self, z: &Qi) -> Self {
        Self {
            coeffs: self.coeffs.iter().map(|c| qi_mul(z, c)).collect(),
        }
    }

    /// Cauchy product truncated to `len = min(self.len, rhs.len)`.
    pub fn mul(&self, rhs: &Self) -> Self {
        let len = self.coeffs.len().min(rhs.coeffs.len());
        let mut coeffs = vec![qi_zero(); len];
        for i in 0..len {
            for j in 0..(len - i) {
                let prod = qi_mul(&self.coeffs[i], &rhs.coeffs[j]);
                coeffs[i + j] = qi_add(&coeffs[i + j], &prod);
            }
        }
        Self { coeffs }
    }

    /// Formal derivative `(d/dx) f` (length shrinks by 1 so every output coefficient is exact!).
    pub fn deriv(&self) -> Self {
        if self.coeffs.len() <= 1 {
            return Self { coeffs: vec![] };
        }
        let out_len = self.coeffs.len() - 1;
        let coeffs = (0..out_len)
            .map(|k| {
                let factor = qi_real(BigRational::from_integer(BigInt::from(k) + BigInt::from(1)));
                qi_mul(&factor, &self.coeffs[k + 1])
            })
            .collect();
        Self { coeffs }
    }
}

/// Exact truncated Gaussian-at-rest formal series
/// `a(x) = sum_{m >= 0} (-1 / (4 sigma^2))^m / m! * x^(2m)` up to degree `len - 1`.
pub fn gauss_series(sigma: &BigRational, len: usize) -> TruncSeriesQi {
    assert!(
        !sigma.is_zero(),
        "gauss_series requires nonzero width sigma != 0"
    );
    let four = rat_i64(4);
    let neg_one = rat_i64(-1);
    let base = &neg_one / (&four * sigma * sigma);
    let mut coeffs = vec![qi_zero(); len];
    let mut pow_b = BigRational::one();
    let mut fact = BigInt::from(1);
    let mut m = 0usize;
    while let Some(deg) = m.checked_mul(2).filter(|&d| d < len) {
        let fact_rat = BigRational::from_integer(fact.clone());
        coeffs[deg] = qi_real(&pow_b / &fact_rat);
        m += 1;
        pow_b *= &base;
        fact *= BigInt::from(m);
    }
    TruncSeriesQi { coeffs }
}

/// Stationary 1D Schrodinger residual `+(hbar^2 / (2 m)) a''(x) - V(x) a(x)` at `phi = 0, dt = 0`
/// (matching `schrodRes` in `fm/lean/Math/PhaseKernels/ClassicalBranchResidual.lean`: `i hbar dt psi + (hbar^2/(2m)) dx^2 psi - V psi`).
/// Output has `len - 2` exact coefficients.
pub fn stationary_schrod_residual(
    mass: &BigRational,
    hbar: &BigRational,
    v_pot: &TruncSeriesQi,
    a_env: &TruncSeriesQi,
) -> TruncSeriesQi {
    assert!(
        !mass.is_zero(),
        "stationary_schrod_residual requires nonzero mass != 0"
    );
    let a_xx = a_env.deriv().deriv();
    assert!(
        v_pot.coeffs.len() >= a_xx.coeffs.len(),
        "stationary_schrod_residual requires v_pot truncation length >= a_env.len() - 2"
    );
    let kin_scale = qi_real((hbar * hbar) / (rat_i64(2) * mass));
    let kin_term = a_xx.scale(&kin_scale);
    let va = v_pot.mul(a_env);
    kin_term.sub(&va)
}

/// Exact integer Dirichlet local energy `(a_next - a_curr)^2 + (a_curr - a_prev)^2`.
pub fn local_dirichlet(a_prev: i128, a_curr: i128, a_next: i128) -> i128 {
    let d_r = a_next.checked_sub(a_curr).expect("local_dirichlet d_r overflow");
    let d_l = a_curr.checked_sub(a_prev).expect("local_dirichlet d_l overflow");
    d_r.checked_mul(d_r)
        .and_then(|r2| d_l.checked_mul(d_l).and_then(|l2| r2.checked_add(l2)))
        .expect("local_dirichlet energy overflow")
}

/// Discrete 1D second difference `a_next + a_prev - 2 * a_curr`.
pub fn discrete_laplacian(a_prev: i128, a_curr: i128, a_next: i128) -> i128 {
    let two_curr = a_curr
        .checked_mul(2)
        .expect("discrete_laplacian 2*a_curr overflow");
    a_next
        .checked_add(a_prev)
        .and_then(|s| s.checked_sub(two_curr))
        .expect("discrete_laplacian overflow")
}
