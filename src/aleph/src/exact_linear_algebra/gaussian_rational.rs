//! Exact Gaussian Rationals `Q(i)` and Discrete Bianchi Holonomies.
//!
//! AuthorityEffect: None.

use crate::error::AlephError;
use crate::exact_rational::ExactRational;
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GaussianRational {
    pub re: ExactRational,
    pub im: ExactRational,
}

impl GaussianRational {
    pub const fn new(re: ExactRational, im: ExactRational) -> Self {
        Self { re, im }
    }

    pub const fn zero() -> Self {
        Self {
            re: ExactRational::ZERO,
            im: ExactRational::ZERO,
        }
    }

    pub const fn one() -> Self {
        Self {
            re: ExactRational::ONE,
            im: ExactRational::ZERO,
        }
    }

    pub const fn i() -> Self {
        Self {
            re: ExactRational::ZERO,
            im: ExactRational::ONE,
        }
    }

    pub fn add(&self, other: &Self) -> Result<Self, AlephError> {
        Ok(Self {
            re: self.re.checked_add(other.re)?,
            im: self.im.checked_add(other.im)?,
        })
    }

    pub fn sub(&self, other: &Self) -> Result<Self, AlephError> {
        Ok(Self {
            re: self.re.checked_sub(other.re)?,
            im: self.im.checked_sub(other.im)?,
        })
    }

    pub fn mul(&self, other: &Self) -> Result<Self, AlephError> {
        let rr = self.re.checked_mul(other.re)?;
        let ii = self.im.checked_mul(other.im)?;
        let ri = self.re.checked_mul(other.im)?;
        let ir = self.im.checked_mul(other.re)?;
        Ok(Self {
            re: rr.checked_sub(ii)?,
            im: ri.checked_add(ir)?,
        })
    }

    pub fn conj(&self) -> Result<Self, AlephError> {
        Ok(Self {
            re: self.re,
            im: self.im.checked_neg()?,
        })
    }

    pub fn norm_sq(&self) -> Result<ExactRational, AlephError> {
        let r2 = self.re.checked_mul(self.re)?;
        let i2 = self.im.checked_mul(self.im)?;
        r2.checked_add(i2)
    }

    pub fn inv(&self) -> Result<Self, AlephError> {
        let n = self.norm_sq()?;
        if n.is_zero() {
            return Err(AlephError::DivisionByZero(
                "cannot invert zero GaussianRational".to_string(),
            ));
        }
        let neg_im = self.im.checked_neg()?;
        Ok(Self {
            re: self.re.checked_div(n)?,
            im: neg_im.checked_div(n)?,
        })
    }

    pub fn is_one(&self) -> bool {
        self.re.is_one() && self.im.is_zero()
    }

    pub fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }
}

/// 4D Simplex Frame Transformation Matrix over Gaussian Rationals.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Simplex4DFrame {
    pub rotation_matrix: [[GaussianRational; 4]; 4],
}

impl Simplex4DFrame {
    pub fn identity() -> Self {
        let mut m = [[GaussianRational::zero(); 4]; 4];
        for (idx, row) in m.iter_mut().enumerate() {
            row[idx] = GaussianRational::one();
        }
        Self { rotation_matrix: m }
    }

    pub fn mul(&self, other: &Self) -> Result<Self, AlephError> {
        let mut out = [[GaussianRational::zero(); 4]; 4];
        for (r, out_row) in out.iter_mut().enumerate() {
            for (c, cell) in out_row.iter_mut().enumerate() {
                let mut sum = GaussianRational::zero();
                for k in 0..4 {
                    let term = self.rotation_matrix[r][k].mul(&other.rotation_matrix[k][c])?;
                    sum = sum.add(&term)?;
                }
                *cell = sum;
            }
        }
        Ok(Self {
            rotation_matrix: out,
        })
    }

    /// Conjugate transpose (Hermitian adjoint).
    pub fn adjoint(&self) -> Result<Self, AlephError> {
        let mut out = [[GaussianRational::zero(); 4]; 4];
        for (r, out_row) in out.iter_mut().enumerate() {
            for (c, cell) in out_row.iter_mut().enumerate() {
                *cell = self.rotation_matrix[c][r].conj()?;
            }
        }
        Ok(Self {
            rotation_matrix: out,
        })
    }

    pub fn is_identity(&self) -> bool {
        for r in 0..4 {
            for c in 0..4 {
                let expected = if r == c {
                    GaussianRational::one()
                } else {
                    GaussianRational::zero()
                };
                if self.rotation_matrix[r][c] != expected {
                    return false;
                }
            }
        }
        true
    }
}

/// Verifies path-ordered discrete Bianchi closure:
/// `prod_{k=1}^m (P_k * R_{t_k} * P_k^-1) = I_4`.
pub fn verify_bianchi_closure(
    loop_transports: &[(Simplex4DFrame, Simplex4DFrame)],
) -> Result<bool, AlephError> {
    let mut product = Simplex4DFrame::identity();
    for (p_k, r_tk) in loop_transports {
        let p_inv = p_k.adjoint()?;
        let transported_hinge = p_k.mul(r_tk)?.mul(&p_inv)?;
        product = product.mul(&transported_hinge)?;
    }
    Ok(product.is_identity())
}
