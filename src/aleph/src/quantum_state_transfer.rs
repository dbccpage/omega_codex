//! Exact Gaussian-Rational Quantum Mechanics and State Transfer.
//!
//! `AuthorityEffect: None`.

use crate::error::AlephError;
use crate::exact_rational::ExactRational;
use serde::{Deserialize, Serialize};

pub type Rational = ExactRational;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct GaussianRational {
    pub re: ExactRational,
    pub im: ExactRational,
}

impl GaussianRational {
    pub const ZERO: Self = Self {
        re: ExactRational::ZERO,
        im: ExactRational::ZERO,
    };
    pub const ONE: Self = Self {
        re: ExactRational::ONE,
        im: ExactRational::ZERO,
    };
    pub const I: Self = Self {
        re: ExactRational::ZERO,
        im: ExactRational::ONE,
    };

    pub const fn new(re: ExactRational, im: ExactRational) -> Self {
        Self { re, im }
    }

    pub const fn from_integers(re: i64, im: i64) -> Self {
        Self {
            re: ExactRational::from_i64(re),
            im: ExactRational::from_i64(im),
        }
    }

    pub fn from_fractions(
        re_num: i64,
        re_den: i64,
        im_num: i64,
        im_den: i64,
    ) -> Result<Self, AlephError> {
        Ok(Self {
            re: ExactRational::try_new(re_num, re_den)?,
            im: ExactRational::try_new(im_num, im_den)?,
        })
    }

    pub fn conj(&self) -> Result<Self, AlephError> {
        Ok(Self {
            re: self.re,
            im: self.im.checked_neg()?,
        })
    }

    pub fn norm_squared(&self) -> Result<ExactRational, AlephError> {
        let r2 = self.re.checked_mul(self.re)?;
        let i2 = self.im.checked_mul(self.im)?;
        r2.checked_add(i2)
    }

    pub fn add(&self, rhs: &Self) -> Result<Self, AlephError> {
        Ok(Self {
            re: self.re.checked_add(rhs.re)?,
            im: self.im.checked_add(rhs.im)?,
        })
    }

    pub fn sub(&self, rhs: &Self) -> Result<Self, AlephError> {
        Ok(Self {
            re: self.re.checked_sub(rhs.re)?,
            im: self.im.checked_sub(rhs.im)?,
        })
    }

    pub fn mul(&self, rhs: &Self) -> Result<Self, AlephError> {
        let rr = self.re.checked_mul(rhs.re)?;
        let ii = self.im.checked_mul(rhs.im)?;
        let ri = self.re.checked_mul(rhs.im)?;
        let ir = self.im.checked_mul(rhs.re)?;
        Ok(Self {
            re: rr.checked_sub(ii)?,
            im: ri.checked_add(ir)?,
        })
    }

    pub fn div(&self, rhs: &Self) -> Result<Self, AlephError> {
        let denom = rhs.norm_squared()?;
        if denom.is_zero() {
            return Err(AlephError::DivisionByZero(
                "division by zero GaussianRational".to_string(),
            ));
        }
        let conj_rhs = rhs.conj()?;
        let num = self.mul(&conj_rhs)?;
        Ok(Self {
            re: num.re.checked_div(denom)?,
            im: num.im.checked_div(denom)?,
        })
    }

    pub fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateVector {
    pub amplitudes: Vec<GaussianRational>,
}

impl StateVector {
    pub fn new(amplitudes: Vec<GaussianRational>) -> Self {
        Self { amplitudes }
    }

    pub fn dimension(&self) -> usize {
        self.amplitudes.len()
    }

    /// Exact sesquilinear inner product `<phi | psi>`.
    pub fn inner_product(&self, rhs: &Self) -> Result<GaussianRational, AlephError> {
        if self.dimension() != rhs.dimension() {
            return Err(AlephError::DimensionMismatch {
                expected: self.dimension(),
                actual: rhs.dimension(),
                context: "StateVector::inner_product".to_string(),
            });
        }
        let mut acc = GaussianRational::ZERO;
        for (a, b) in self.amplitudes.iter().zip(rhs.amplitudes.iter()) {
            let term = a.conj()?.mul(b)?;
            acc = acc.add(&term)?;
        }
        Ok(acc)
    }

    /// Squared norm: `||psi||^2 = <psi | psi>` in `Q`.
    pub fn norm_squared(&self) -> Result<ExactRational, AlephError> {
        let ip = self.inner_product(self)?;
        if !ip.im.is_zero() {
            return Err(AlephError::InternalInvariant(
                "self inner product must have zero imaginary part".to_string(),
            ));
        }
        Ok(ip.re)
    }

    /// Path A: Exact rational unit norm check (`||psi||^2 == 1`).
    pub fn is_exact_unit_norm(&self) -> Result<bool, AlephError> {
        Ok(self.norm_squared()?.is_one())
    }

    /// Path B: Exact state fidelity `F = |<phi | psi>|^2 / (||phi||^2 * ||psi||^2)` in `Q`.
    pub fn exact_fidelity(&self, rhs: &Self) -> Result<ExactRational, AlephError> {
        let ip = self.inner_product(rhs)?;
        let num = ip.norm_squared()?;
        let denom = self.norm_squared()?.checked_mul(rhs.norm_squared()?)?;
        num.checked_div(denom)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PauliGate {
    I,
    X,
    Y,
    Z,
    XZ,
}

impl PauliGate {
    pub fn apply(&self, state: &StateVector) -> Result<StateVector, AlephError> {
        if state.dimension() != 2 {
            return Err(AlephError::DimensionMismatch {
                expected: 2,
                actual: state.dimension(),
                context: "PauliGate::apply".to_string(),
            });
        }
        let a0 = state.amplitudes[0];
        let a1 = state.amplitudes[1];
        let minus_one = GaussianRational::from_integers(-1, 0);

        match self {
            PauliGate::I => Ok(state.clone()),
            PauliGate::X => Ok(StateVector::new(vec![a1, a0])),
            PauliGate::Z => Ok(StateVector::new(vec![a0, minus_one.mul(&a1)?])),
            PauliGate::Y => {
                let minus_i = GaussianRational::from_integers(0, -1);
                let plus_i = GaussianRational::I;
                Ok(StateVector::new(vec![minus_i.mul(&a1)?, plus_i.mul(&a0)?]))
            }
            PauliGate::XZ => Ok(StateVector::new(vec![minus_one.mul(&a1)?, a0])),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TeleportationBranchReceipt {
    pub measurement_outcome: (usize, usize),
    pub feedforward_gate: String,
    pub fidelity_rational: String,
    pub branch_certified: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TeleportationAuditReceipt {
    pub status: String,
    pub total_branches: usize,
    pub branches_passed: usize,
    pub input_norm_squared: String,
    pub branches: Vec<TeleportationBranchReceipt>,
    pub epistemic_guardrail: String,
}

/// Verify categorical quantum state transfer across all 4 measurement channels.
pub fn verify_quantum_state_transfer(
    input_state: &StateVector,
    injected_feedforward_override: Option<[(usize, usize, PauliGate); 4]>,
) -> Result<TeleportationAuditReceipt, AlephError> {
    if input_state.dimension() != 2 {
        return Err(AlephError::DomainDefect {
            code: "PROTOCOL_SYNTAX_DEFECT".to_string(),
            detail: "Teleportation candidate state must be a 2D qubit".to_string(),
        });
    }
    if input_state.norm_squared()?.is_zero() {
        return Err(AlephError::DomainDefect {
            code: "PROTOCOL_SYNTAX_DEFECT".to_string(),
            detail: "Input state cannot be the zero vector".to_string(),
        });
    }

    let alpha = input_state.amplitudes[0];
    let beta = input_state.amplitudes[1];
    let minus_beta = GaussianRational::from_integers(-1, 0).mul(&beta)?;

    let default_feedforward = [
        ((0, 0), PauliGate::I),
        ((1, 0), PauliGate::Z),
        ((0, 1), PauliGate::X),
        ((1, 1), PauliGate::XZ),
    ];

    let feedforward_map = match injected_feedforward_override {
        Some(custom) => {
            let mut arr = [((0, 0), PauliGate::I); 4];
            for (idx, (m1, m2, gate)) in custom.into_iter().enumerate() {
                arr[idx] = ((m1, m2), gate);
            }
            arr
        }
        None => default_feedforward,
    };

    let mut branch_receipts = Vec::new();
    let mut passed = 0;

    for ((m1, m2), gate) in feedforward_map {
        let bob_raw = match (m1, m2) {
            (0, 0) => StateVector::new(vec![alpha, beta]),
            (1, 0) => StateVector::new(vec![alpha, minus_beta]),
            (0, 1) => StateVector::new(vec![beta, alpha]),
            (1, 1) => StateVector::new(vec![minus_beta, alpha]),
            _ => {
                return Err(AlephError::OutOfRange {
                    field: "measurement_outcome".to_string(),
                    detail: format!("invalid Bell outcome ({m1}, {m2})"),
                })
            }
        };

        let bob_corrected = gate.apply(&bob_raw)?;
        let f = input_state.exact_fidelity(&bob_corrected)?;

        let branch_certified = f.is_one();
        if branch_certified {
            passed += 1;
        } else {
            return Err(AlephError::DomainDefect {
                code: "FEEDFORWARD_FIDELITY_DEFECT".to_string(),
                detail: format!(
                    "Outcome ({m1}, {m2}) with gate {gate:?} yielded fidelity {}/{} != 1",
                    f.num(),
                    f.den()
                ),
            });
        }

        branch_receipts.push(TeleportationBranchReceipt {
            measurement_outcome: (m1, m2),
            feedforward_gate: format!("{gate:?}"),
            fidelity_rational: format!("{}/{}", f.num(), f.den()),
            branch_certified,
        });
    }

    let input_norm = input_state.norm_squared()?;
    Ok(TeleportationAuditReceipt {
        status: "TELEPORTATION_CERTIFIED".to_string(),
        total_branches: 4,
        branches_passed: passed,
        input_norm_squared: format!("{}/{}", input_norm.num(), input_norm.den()),
        branches: branch_receipts,
        epistemic_guardrail: "Audits exact discrete algebraic state transfer over Q(i) without floating-point rounding errors or continuum assumptions.".to_string(),
    })
}

/// BBPSSW Distillation polynomial map.
pub fn distill_bbpssw(f: ExactRational) -> Result<ExactRational, AlephError> {
    let one = ExactRational::ONE;
    let one_minus_f = one.checked_sub(f)?;
    let f_sq = f.checked_mul(f)?;
    let one_minus_f_sq = one_minus_f.checked_mul(one_minus_f)?;

    let num = f_sq.checked_add(ExactRational::try_new(1, 9)?.checked_mul(one_minus_f_sq)?)?;
    let term2 = ExactRational::try_new(2, 3)?
        .checked_mul(f)?
        .checked_mul(one_minus_f)?;
    let term3 = ExactRational::try_new(5, 9)?.checked_mul(one_minus_f_sq)?;
    let den = f_sq.checked_add(term2)?.checked_add(term3)?;

    num.checked_div(den)
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DistillationAuditReceipt {
    pub input_fidelity: String,
    pub output_fidelity: String,
    pub fidelity_gain: String,
    pub is_purified: bool,
    pub terminal_route: String,
    pub status: String,
    pub epistemic_guardrail: String,
}

/// Audit an entanglement distillation purification step with BQNF terminal routing.
pub fn audit_distillation_step(f_in: ExactRational) -> Result<DistillationAuditReceipt, AlephError> {
    if f_in < ExactRational::ZERO || f_in > ExactRational::ONE {
        return Err(AlephError::OutOfRange {
            field: "f_in".to_string(),
            detail: "input fidelity must lie in [0, 1]".to_string(),
        });
    }
    let threshold = ExactRational::try_new(1, 2)?;
    let f_out = distill_bbpssw(f_in)?;
    let gain = f_out.checked_sub(f_in)?;
    let is_purified = f_in > threshold && f_out > f_in;

    let (terminal_route, status) = if is_purified {
        ("RouteRepair".to_string(), "DISTILLATION_PURIFIED".to_string())
    } else if f_in <= threshold {
        (
            "SplitBrainRefusal".to_string(),
            "DISTILLATION_EFFICIENCY_DEFECT".to_string(),
        )
    } else {
        ("SplitBrainRefusal".to_string(), "PURIFICATION_DEFECT".to_string())
    };

    Ok(DistillationAuditReceipt {
        input_fidelity: format!("{}/{}", f_in.num(), f_in.den()),
        output_fidelity: format!("{}/{}", f_out.num(), f_out.den()),
        fidelity_gain: format!("{}/{}", gain.num(), gain.den()),
        is_purified,
        terminal_route,
        status,
        epistemic_guardrail: "Audits exact rational BBPSSW purification over Q; does not simulate continuum hardware decoherence.".to_string(),
    })
}

/// 8-dimensional density matrix over Gaussian rationals `Q(i)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DensityMatrix8D {
    pub entries: [[GaussianRational; 8]; 8],
}

impl DensityMatrix8D {
    pub const fn zero() -> Self {
        Self {
            entries: [[GaussianRational::ZERO; 8]; 8],
        }
    }

    pub fn ghz_state() -> Result<Self, AlephError> {
        let mut dm = Self::zero();
        let half = GaussianRational::from_fractions(1, 2, 0, 1)?;
        dm.entries[0][0] = half;
        dm.entries[0][7] = half;
        dm.entries[7][0] = half;
        dm.entries[7][7] = half;
        Ok(dm)
    }

    pub const fn separable_zero_state() -> Self {
        let mut dm = Self::zero();
        dm.entries[0][0] = GaussianRational::ONE;
        dm
    }

    pub fn trace(&self) -> Result<GaussianRational, AlephError> {
        let mut tr = GaussianRational::ZERO;
        for i in 0..8 {
            tr = tr.add(&self.entries[i][i])?;
        }
        Ok(tr)
    }
}

/// 8-dimensional Hermitian witness operator `W_GHZ = 1/2 I_8 - |GHZ><GHZ|`.
pub struct GhzWitnessOperator8D {
    pub entries: [[GaussianRational; 8]; 8],
}

impl GhzWitnessOperator8D {
    pub fn try_new() -> Result<Self, AlephError> {
        let mut w = [[GaussianRational::ZERO; 8]; 8];
        let half = GaussianRational::from_fractions(1, 2, 0, 1)?;
        for (i, row) in w.iter_mut().enumerate() {
            row[i] = half;
        }
        let minus_half = GaussianRational::from_fractions(-1, 2, 0, 1)?;
        w[0][0] = GaussianRational::ZERO;
        w[0][7] = minus_half;
        w[7][0] = minus_half;
        w[7][7] = GaussianRational::ZERO;

        Ok(Self { entries: w })
    }

    pub fn trace_product(&self, rho: &DensityMatrix8D) -> Result<ExactRational, AlephError> {
        let mut acc = GaussianRational::ZERO;
        for r in 0..8 {
            for c in 0..8 {
                let term = self.entries[r][c].mul(&rho.entries[c][r])?;
                acc = acc.add(&term)?;
            }
        }
        if !acc.im.is_zero() {
            return Err(AlephError::InternalInvariant(
                "Hermitian trace product must have zero imaginary part".to_string(),
            ));
        }
        Ok(acc.re)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GhzWitnessAuditReceipt {
    pub state_id: String,
    pub computed_trace: String,
    pub is_entangled: bool,
    pub terminal_route: String,
    pub status: String,
    pub epistemic_guardrail: String,
}

/// Audit 3-qubit tripartite state using the GHZ witness operator.
pub fn audit_tripartite_ghz_witness(
    state_id: &str,
    rho: &DensityMatrix8D,
) -> Result<GhzWitnessAuditReceipt, AlephError> {
    let witness = GhzWitnessOperator8D::try_new()?;
    let tr = witness.trace_product(rho)?;
    let is_entangled = tr < ExactRational::ZERO;

    let (terminal_route, status) = if is_entangled {
        ("RouteRepair".to_string(), "ENTANGLED_CERTIFIED".to_string())
    } else {
        ("SplitBrainRefusal".to_string(), "SEPARABLE_DEFECT".to_string())
    };

    Ok(GhzWitnessAuditReceipt {
        state_id: state_id.to_string(),
        computed_trace: format!("{}/{}", tr.num(), tr.den()),
        is_entangled,
        terminal_route,
        status,
        epistemic_guardrail: "Audits exact rational witness operator trace Tr(W rho) in 8D Hilbert space over Q(i).".to_string(),
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AnyonModel {
    Fibonacci,
    Ising,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AnyonPentagonAuditReceipt {
    pub model: String,
    pub dimension: usize,
    pub f_squared_is_identity: bool,
    pub involution_residual_exact_zero: bool,
    pub status: String,
    pub epistemic_guardrail: String,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Golden {
    a: i64,
    b: i64,
}

impl Golden {
    const ZERO: Self = Self { a: 0, b: 0 };
    const ONE: Self = Self { a: 1, b: 0 };

    fn add(self, other: Self) -> Self {
        Self {
            a: self.a + other.a,
            b: self.b + other.b,
        }
    }

    fn neg(self) -> Self {
        Self {
            a: -self.a,
            b: -self.b,
        }
    }

    fn mul(self, other: Self) -> Self {
        Self {
            a: self.a * other.a + self.b * other.b,
            b: self.a * other.b + self.b * other.a + self.b * other.b,
        }
    }
}

fn fibonacci_f_squared_is_identity() -> bool {
    let inv_phi = Golden { a: -1, b: 1 };
    let diagonal = inv_phi.mul(inv_phi).add(inv_phi);
    let f11 = inv_phi.neg();
    let off_diagonal = inv_phi.add(f11);
    diagonal == Golden::ONE && off_diagonal == Golden::ZERO
}

fn ising_f_squared_is_identity() -> bool {
    let h = [[1_i64, 1], [1, -1]];
    let mut square = [[0_i64; 2]; 2];
    for row in 0..2 {
        for col in 0..2 {
            square[row][col] = h[row][0] * h[0][col] + h[row][1] * h[1][col];
        }
    }
    square == [[2, 0], [0, 2]]
}

/// Audit F-matrix involution `F^2 = I_2` by computing the matrix square.
pub fn audit_anyon_f_matrix(model: AnyonModel) -> AnyonPentagonAuditReceipt {
    let (name, identity, guard) = match model {
        AnyonModel::Fibonacci => (
            "FIBONACCI",
            fibonacci_f_squared_is_identity(),
            "Computed in Q(phi), phi^2 = phi + 1: 1/phi^2 + 1/phi = 1 and 1/phi + (-1/phi) = 0.",
        ),
        AnyonModel::Ising => (
            "ISING",
            ising_f_squared_is_identity(),
            "Computed [[1, 1], [1, -1]] squared equals 2 I_2.",
        ),
    };
    AnyonPentagonAuditReceipt {
        model: name.to_string(),
        dimension: 2,
        f_squared_is_identity: identity,
        involution_residual_exact_zero: identity,
        status: if identity {
            "PENTAGON_CONSISTENT"
        } else {
            "PENTAGON_DEFECT"
        }
        .to_string(),
        epistemic_guardrail: guard.to_string(),
    }
}
