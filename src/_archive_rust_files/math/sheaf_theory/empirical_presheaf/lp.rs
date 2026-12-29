//! Exact L1 distance from a point to the convex hull of rational generators.

use num_traits::{One, Signed, Zero};
use engine_solvers::solver_lp_standard_form::{StandardLp, StandardLpError, StandardLpSolution};

use super::{EmpiricalError, MAX_LP_ENTRIES, Q};

/// Receipt of `min ||G p - t||_1` over the probability simplex: the L1
/// distance of `t` from the convex hull of the columns of `G`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct L1DefectReceipt {
    pub defect: Q,
    pub coefficients: Vec<Q>,
    pub residual: Vec<Q>,
    /// `phi*` with `G^T phi* + y0 <= 0` coordinatewise, sup-norm at most one,
    /// and `t . phi* + y0` equal to the defect: zero duality gap.
    pub dual_witness: Vec<Q>,
    pub dual_offset: Q,
    /// The standard-form solution over `(p, u, v)`. Replay rebuilds the LP,
    /// verifies `primal`, `dual` and `value` and binds `p` to `coefficients`
    /// and the dual to `(dual_witness, dual_offset)`. `lp.pivots` is a trace
    /// and is not bound by replay.
    pub lp: StandardLpSolution,
}

pub(super) fn dot(a: &[Q], b: &[Q]) -> Q {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

pub(super) fn too_large() -> EmpiricalError {
    EmpiricalError::LpSizeLimit {
        limit: MAX_LP_ENTRIES,
    }
}

/// Refuse a dense rational matrix of more than [`MAX_LP_ENTRIES`] entries
/// before it is allocated; the product itself is checked, never wrapped.
pub(super) fn bound_dense(rows: usize, columns: usize) -> Result<(), EmpiricalError> {
    match rows.checked_mul(columns) {
        Some(entries) if entries <= MAX_LP_ENTRIES => Ok(()),
        _ => Err(too_large()),
    }
}

/// Variables `(p, u, v)`, rows `G p - u + v = t` and `sum p = 1`, cost `sum u + sum v`.
fn standard_form_l1(generators: &[Vec<Q>], target: &[Q]) -> Result<StandardLp, EmpiricalError> {
    let (k, m) = (generators.len(), target.len());
    let width = m
        .checked_mul(2)
        .and_then(|twice| twice.checked_add(k))
        .ok_or_else(too_large)?;
    bound_dense(m.checked_add(1).ok_or_else(too_large)?, width)?;
    let mut rows = Vec::with_capacity(m + 1);
    for i in 0..m {
        let mut row = vec![Q::zero(); width];
        for (j, column) in generators.iter().enumerate() {
            row[j] = column[i].clone();
        }
        row[k + i] = -Q::one();
        row[k + m + i] = Q::one();
        rows.push(row);
    }
    let mut rhs = target.to_vec();
    let mut row = vec![Q::zero(); width];
    for slot in row.iter_mut().take(k) {
        *slot = Q::one();
    }
    rows.push(row);
    rhs.push(Q::one());
    let costs = (0..width)
        .map(|j| if j >= k { Q::one() } else { Q::zero() })
        .collect();
    Ok(StandardLp::new(costs, rows, rhs)?)
}

/// Exact `min_p ||G p - t||_1` over the probability simplex, returning the
/// primal minimiser and the dual witness with zero duality gap. This is the
/// L1 distance from a convex hull, not the cochain quotient `Phi_1`, which
/// [`EmpiricalModel::cech_quotient_defect`] delegates to its owner.
pub fn l1_distance_to_convex_hull(
    generators: &[Vec<Q>],
    target: &[Q],
    pivots: usize,
) -> Result<L1DefectReceipt, EmpiricalError> {
    let (k, m) = (generators.len(), target.len());
    if k == 0 || generators.iter().any(|g| g.len() != m) {
        return Err(EmpiricalError::Shape);
    }
    let lp = standard_form_l1(generators, target)?;
    let solution = lp.solve(pivots)?;
    if !lp.verify(&solution) {
        return Err(EmpiricalError::Lp(StandardLpError::CertificateMismatch));
    }
    let coefficients: Vec<Q> = solution.primal[..k].to_vec();
    let residual: Vec<Q> = (0..m)
        .map(|i| {
            generators
                .iter()
                .zip(&coefficients)
                .map(|(g, c)| &g[i] * c)
                .sum::<Q>()
                - &target[i]
        })
        .collect();
    let receipt = L1DefectReceipt {
        defect: solution.value.clone(),
        coefficients,
        residual,
        dual_witness: solution.dual[..m].to_vec(),
        dual_offset: solution.dual[m].clone(),
        lp: solution,
    };
    if verify_l1_defect_receipt(generators, target, &receipt) {
        Ok(receipt)
    } else {
        Err(EmpiricalError::Lp(StandardLpError::CertificateMismatch))
    }
}

/// Independent replay: the LP certificate, the residual, the sup-norm bound,
/// the kernel (or offset) condition and the zero duality gap are all re-checked.
fn verify_l1_shapes_and_subrecords(
    generators: &[Vec<Q>],
    k: usize,
    m: usize,
    receipt: &L1DefectReceipt,
) -> bool {
    if receipt.coefficients.len() != k
        || receipt.residual.len() != m
        || receipt.dual_witness.len() != m
        || generators.iter().any(|g| g.len() != m)
    {
        return false;
    }
    receipt.lp.primal.len() == k + 2 * m
        && receipt.lp.dual.len() == m + 1
        && receipt.lp.primal[..k] == receipt.coefficients[..]
        && receipt.lp.dual[..m] == receipt.dual_witness[..]
        && receipt.lp.dual[m] == receipt.dual_offset
}

fn verify_l1_residuals_and_duality(
    generators: &[Vec<Q>],
    target: &[Q],
    receipt: &L1DefectReceipt,
) -> bool {
    let m = target.len();
    let residual_ok = (0..m).all(|i| {
        let combination: Q = generators
            .iter()
            .zip(&receipt.coefficients)
            .map(|(g, c)| &g[i] * c)
            .sum();
        combination - &target[i] == receipt.residual[i]
    });
    let coefficients_ok = receipt.coefficients.iter().all(|c| !c.is_negative())
        && receipt.coefficients.iter().sum::<Q>() == Q::one();
    let sup_norm_ok = receipt.dual_witness.iter().all(|y| y.abs() <= Q::one());
    let adjoint_ok = generators
        .iter()
        .all(|g| dot(g, &receipt.dual_witness) + &receipt.dual_offset <= Q::zero());
    let gap_zero = dot(target, &receipt.dual_witness) + &receipt.dual_offset == receipt.defect
        && engine_functional::Phi1Functional::unweighted_l1_rational(&receipt.residual).as_ref()
            == Some(&receipt.defect);
    residual_ok && coefficients_ok && sup_norm_ok && adjoint_ok && gap_zero
}

pub fn verify_l1_defect_receipt(
    generators: &[Vec<Q>],
    target: &[Q],
    receipt: &L1DefectReceipt,
) -> bool {
    let (k, m) = (generators.len(), target.len());
    if !verify_l1_shapes_and_subrecords(generators, k, m, receipt) {
        return false;
    }
    let Ok(lp) = standard_form_l1(generators, target) else {
        return false;
    };
    if !lp.verify(&receipt.lp) || receipt.lp.value != receipt.defect {
        return false;
    }
    verify_l1_residuals_and_duality(generators, target, receipt)
}

// Origin: code/rust/src/engine/engine_sheaf_theory/src/empirical_presheaf/lp.rs
// Claim: urn:omega:crates_rs:omega-sheaf-theory:lp:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord6589a18b {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord6589a18b` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError6589a18b {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError6589a18b {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError6589a18b {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError6589a18b {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord6589a18b {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError6589a18b> {
        if capacity_bound == 0 {
            return Err(BoundaryError6589a18b::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError6589a18b::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError6589a18b::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i64, d: i64) -> Q {
        Q::new(n.into(), d.into())
    }

    #[test]
    fn l1_distance_certifies_zero_and_positive_defects_and_refuses_bad_shapes() {
        let gens = vec![vec![q(1, 1), q(0, 1)], vec![vec![q(0, 1), q(1, 1)]].pop().unwrap()];
        let inside = vec![q(1, 2), q(1, 2)];
        let r0 = l1_distance_to_convex_hull(&gens, &inside, 64).unwrap();
        assert_eq!(r0.defect, q(0, 1));
        assert!(verify_l1_defect_receipt(&gens, &inside, &r0));

        let outside = vec![q(1, 1), q(1, 1)];
        let r1 = l1_distance_to_convex_hull(&gens, &outside, 64).unwrap();
        assert_eq!(r1.defect, q(1, 1));
        assert!(verify_l1_defect_receipt(&gens, &outside, &r1));

        let mut tampered = r1.clone();
        tampered.defect = q(0, 1);
        assert!(!verify_l1_defect_receipt(&gens, &outside, &tampered));
        assert_eq!(
            l1_distance_to_convex_hull(&[], &inside, 64),
            Err(EmpiricalError::Shape)
        );
    }
}

#[cfg(test)]
mod l4_boundary_tests_6589a18b {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord6589a18b::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord6589a18b::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord6589a18b::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord6589a18b::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord6589a18b::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError6589a18b::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError6589a18b::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
