//! Finite determinant, signed-pair, and Gaussian-rational matrix algebra.
//!
//! `AuthorityEffect: None`. Arithmetic is limited by the integer representations.
//! No causal triangulation, sign-problem solution, or M-theory model is implemented.

use crate::error::AlephError;
use crate::exact_linear_algebra::GaussianRational;
use crate::exact_rational::ExactRational;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Computes the exact determinant of an `n x n` integer matrix using the
/// fraction-free Bareiss algorithm.
pub fn bareiss_determinant(matrix: &[Vec<i64>]) -> Result<i64, AlephError> {
    let n = matrix.len();
    if n == 0 {
        return Ok(1);
    }
    for row in matrix {
        if row.len() != n {
            return Err(AlephError::DimensionMismatch {
                expected: n,
                actual: row.len(),
                context: "bareiss_determinant square matrix".to_string(),
            });
        }
    }
    if n == 1 {
        return Ok(matrix[0][0]);
    }

    let mut m: Vec<Vec<i128>> = matrix
        .iter()
        .map(|r| r.iter().map(|&v| v as i128).collect())
        .collect();

    let mut sign: i128 = 1;
    let mut prev_pivot: i128 = 1;

    for k in 0..n - 1 {
        if m[k][k] == 0 {
            let mut swap_row = None;
            for (r, row) in m.iter().enumerate().skip(k + 1) {
                if row[k] != 0 {
                    swap_row = Some(r);
                    break;
                }
            }
            match swap_row {
                Some(r) => {
                    m.swap(k, r);
                    sign = -sign;
                }
                None => return Ok(0),
            }
        }

        let pivot = m[k][k];

        for i in k + 1..n {
            for j in k + 1..n {
                let left = m[i][j]
                    .checked_mul(pivot)
                    .ok_or_else(|| AlephError::ArithmeticOverflow("Bareiss left mul overflow".to_string()))?;
                let right = m[i][k]
                    .checked_mul(m[k][j])
                    .ok_or_else(|| AlephError::ArithmeticOverflow("Bareiss right mul overflow".to_string()))?;
                let num = left
                    .checked_sub(right)
                    .ok_or_else(|| AlephError::ArithmeticOverflow("Bareiss sub overflow".to_string()))?;
                m[i][j] = num
                    .checked_div(prev_pivot)
                    .ok_or_else(|| AlephError::DivisionByZero("Bareiss pivot division by zero".to_string()))?;
            }
        }
        prev_pivot = pivot;
    }

    let det = sign
        .checked_mul(m[n - 1][n - 1])
        .ok_or_else(|| AlephError::ArithmeticOverflow("Bareiss determinant sign overflow".to_string()))?;
    i64::try_from(det)
        .map_err(|_| AlephError::ArithmeticOverflow("Bareiss determinant overflowed i64".to_string()))
}

/// Configuration carrying exact rational action and a fermion sign.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SignedPathConfiguration {
    pub config_id: usize,
    pub action: ExactRational,
    pub fermion_sign: i8,
    pub mode_postings: Vec<String>,
}

/// Receipt confirming exact sign cancellation via involution pairing.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct InvolutionPairingReceipt {
    pub total_configurations: usize,
    pub paired_count: usize,
    pub net_fermion_sign: i64,
    pub cancellation_certified: bool,
    pub average_sign: ExactRational,
}

/// Verifies that an involution witness `Xi(C)` pairs opposite-sign configurations in exact bijection.
pub fn verify_bqnf_involution_pairing(
    configs: &[SignedPathConfiguration],
    involution: &BTreeMap<usize, usize>,
) -> Result<InvolutionPairingReceipt, AlephError> {
    if configs.is_empty() {
        return Err(AlephError::InvalidInvolution(
            "empty ensemble has no average sign".to_string(),
        ));
    }
    if involution.len() != configs.len() {
        return Err(AlephError::InvalidInvolution(
            "involution support differs from ensemble".to_string(),
        ));
    }
    let mut config_map: BTreeMap<usize, &SignedPathConfiguration> = BTreeMap::new();
    for c in configs {
        if c.fermion_sign != 1 && c.fermion_sign != -1 {
            return Err(AlephError::MalformedInput(
                "fermion sign must be +1 or -1".to_string(),
            ));
        }
        if config_map.insert(c.config_id, c).is_some() {
            return Err(AlephError::MalformedInput(
                "duplicate configuration ID".to_string(),
            ));
        }
    }

    let mut paired_count = 0usize;
    let mut net_sign: i64 = 0;

    for c in configs {
        net_sign = net_sign
            .checked_add(c.fermion_sign as i64)
            .ok_or_else(|| AlephError::ArithmeticOverflow("net fermion sign overflow".to_string()))?;

        let partner_id = *involution.get(&c.config_id).ok_or_else(|| {
            AlephError::InvalidInvolution(format!(
                "configuration {} missing involution partner in Xi",
                c.config_id
            ))
        })?;

        if partner_id == c.config_id {
            return Err(AlephError::InvalidInvolution(format!(
                "involution has fixed point at configuration {}",
                c.config_id
            )));
        }

        let partner = *config_map.get(&partner_id).ok_or_else(|| {
            AlephError::InvalidInvolution(format!(
                "partner ID {partner_id} does not exist in configuration ensemble"
            ))
        })?;

        let back_id = *involution.get(&partner_id).ok_or_else(|| {
            AlephError::InvalidInvolution(format!(
                "partner {partner_id} missing reciprocal involution edge"
            ))
        })?;
        if back_id != c.config_id {
            return Err(AlephError::InvalidInvolution(format!(
                "involution fails reflexivity: Xi(Xi({})) = {back_id} != {}",
                c.config_id, c.config_id
            )));
        }

        if partner.action != c.action {
            return Err(AlephError::InvalidInvolution(format!(
                "involution alters action: S({}) = {} != S({partner_id}) = {}",
                c.config_id, c.action, partner.action
            )));
        }

        if partner.fermion_sign != -c.fermion_sign {
            return Err(AlephError::InvalidInvolution(format!(
                "involution does not reverse sign: sgn({}) = {}, sgn({partner_id}) = {}",
                c.config_id, c.fermion_sign, partner.fermion_sign
            )));
        }

        paired_count += 1;
    }

    let cancellation_certified = net_sign == 0 && paired_count == configs.len();
    let average_sign = if cancellation_certified {
        ExactRational::ZERO
    } else {
        let len_i64 = i64::try_from(configs.len())
            .map_err(|_| AlephError::ArithmeticOverflow("ensemble size overflow".to_string()))?;
        let abs_net = net_sign
            .checked_abs()
            .ok_or_else(|| AlephError::ArithmeticOverflow("net sign abs overflow".to_string()))?;
        ExactRational::try_new(abs_net, len_i64)?
    };

    Ok(InvolutionPairingReceipt {
        total_configurations: configs.len(),
        paired_count,
        net_fermion_sign: net_sign,
        cancellation_certified,
        average_sign,
    })
}

/// Exact `N x N` matrix over Gaussian rationals `Q(i)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GaussianMatrix {
    pub n: usize,
    pub data: Vec<Vec<GaussianRational>>,
}

impl GaussianMatrix {
    pub fn new(n: usize, data: Vec<Vec<GaussianRational>>) -> Result<Self, AlephError> {
        if data.len() != n {
            return Err(AlephError::DimensionMismatch {
                expected: n,
                actual: data.len(),
                context: "GaussianMatrix row count".to_string(),
            });
        }
        for row in &data {
            if row.len() != n {
                return Err(AlephError::DimensionMismatch {
                    expected: n,
                    actual: row.len(),
                    context: "GaussianMatrix column count".to_string(),
                });
            }
        }
        Ok(Self { n, data })
    }

    pub fn zero(n: usize) -> Self {
        let data = vec![vec![GaussianRational::zero(); n]; n];
        Self { n, data }
    }

    pub fn identity(n: usize) -> Self {
        let mut mat = Self::zero(n);
        for idx in 0..n {
            mat.data[idx][idx] = GaussianRational::one();
        }
        mat
    }

    pub fn add(&self, other: &Self) -> Result<Self, AlephError> {
        if self.n != other.n {
            return Err(AlephError::DimensionMismatch {
                expected: self.n,
                actual: other.n,
                context: "GaussianMatrix::add".to_string(),
            });
        }
        let mut out = Self::zero(self.n);
        for r in 0..self.n {
            for c in 0..self.n {
                out.data[r][c] = self.data[r][c].add(&other.data[r][c])?;
            }
        }
        Ok(out)
    }

    pub fn sub(&self, other: &Self) -> Result<Self, AlephError> {
        if self.n != other.n {
            return Err(AlephError::DimensionMismatch {
                expected: self.n,
                actual: other.n,
                context: "GaussianMatrix::sub".to_string(),
            });
        }
        let mut out = Self::zero(self.n);
        for r in 0..self.n {
            for c in 0..self.n {
                out.data[r][c] = self.data[r][c].sub(&other.data[r][c])?;
            }
        }
        Ok(out)
    }

    pub fn mul(&self, other: &Self) -> Result<Self, AlephError> {
        if self.n != other.n {
            return Err(AlephError::DimensionMismatch {
                expected: self.n,
                actual: other.n,
                context: "GaussianMatrix::mul".to_string(),
            });
        }
        let mut out = Self::zero(self.n);
        for r in 0..self.n {
            for c in 0..self.n {
                let mut sum = GaussianRational::zero();
                for k in 0..self.n {
                    let term = self.data[r][k].mul(&other.data[k][c])?;
                    sum = sum.add(&term)?;
                }
                out.data[r][c] = sum;
            }
        }
        Ok(out)
    }

    /// Matrix commutator: `[A, B] = A * B - B * A`.
    pub fn commutator(&self, other: &Self) -> Result<Self, AlephError> {
        let ab = self.mul(other)?;
        let ba = other.mul(self)?;
        ab.sub(&ba)
    }

    /// Evaluates the Jacobi identity: `[A, [B, C]] + [B, [C, A]] + [C, [A, B]]`.
    pub fn jacobi_sum(&self, b: &Self, c: &Self) -> Result<Self, AlephError> {
        let bc = b.commutator(c)?;
        let a_bc = self.commutator(&bc)?;

        let ca = c.commutator(self)?;
        let b_ca = b.commutator(&ca)?;

        let ab = self.commutator(b)?;
        let c_ab = c.commutator(&ab)?;

        a_bc.add(&b_ca)?.add(&c_ab)
    }

    pub fn is_zero(&self) -> bool {
        self.data
            .iter()
            .all(|row| row.iter().all(GaussianRational::is_zero))
    }

    pub fn trace(&self) -> Result<GaussianRational, AlephError> {
        let mut sum = GaussianRational::zero();
        for idx in 0..self.n {
            sum = sum.add(&self.data[idx][idx])?;
        }
        Ok(sum)
    }

    pub fn frobenius_norm_sq(&self) -> Result<ExactRational, AlephError> {
        let mut sum = ExactRational::ZERO;
        for row in &self.data {
            for cell in row {
                sum = sum.checked_add(cell.norm_sq()?)?;
            }
        }
        Ok(sum)
    }

    /// Computes `(1/4) sum_{i<j} ||[X_i, X_j]||_F^2` for supplied equal-size matrices.
    pub fn quarter_commutator_norm_sum(matrices: &[Self]) -> Result<ExactRational, AlephError> {
        let mut total_trace_sq = ExactRational::ZERO;
        let m = matrices.len();
        for i in 0..m {
            for j in (i + 1)..m {
                let comm = matrices[i].commutator(&matrices[j])?;
                let norm_sq = comm.frobenius_norm_sq()?;
                total_trace_sq = total_trace_sq.checked_add(norm_sq)?;
            }
        }
        total_trace_sq.checked_mul(ExactRational::try_new(1, 4)?)
    }
}
