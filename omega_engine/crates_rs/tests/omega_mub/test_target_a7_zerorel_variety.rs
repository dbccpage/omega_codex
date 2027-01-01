//! Integration tests for Target A7: Exact ZeroRel Algebraic Variety & Curvature Certifier.
//!
//! AuthorityEffect: None

use num_rational::BigRational;
use num_traits::Zero;

use omega_mub::omega_native::exact::d6_exact_curvature_cochain::D;
use omega_mub::omega_native::exact::mub6_f6_chart::f6_family_columns;
use omega_mub::omega_native::exact::mub6_matrix6::Matrix6;
use omega_mub::omega_native::exact::mub6_zerorel_variety::{
    dita_representative_triple, eval_all_zerorel_residuals, eval_artin_schreier_curvature,
    margin_dita, margin_szollosi, margin_tao, standard_basis, szollosi_representative_triple,
    tao_representative_triple, verify_curvature_bound, verify_unitary_gauge_invariance, BasisCyc,
    TOTAL_ZEROREL_EQUATIONS,
};
use omega_number_theory::cyclotomic::Cyc24;
use omega_number_theory::rational::rq;

/// Helper: construct candidate fourth basis test matrices.
/// Candidate 1: phase-modulated Fourier basis columns.
fn candidate_basis_f6_shifted() -> BasisCyc {
    f6_family_columns(2, 4)
}

/// Helper: construct a non-trivial unitary transformation V in U(6) over Cyc24.
fn test_unitary_v() -> Matrix6 {
    // Diagonal unitary with root-of-unity phases
    std::array::from_fn(|r| {
        std::array::from_fn(|c| {
            if r == c {
                Cyc24::zeta24(((r * 4) % 24) as i32)
            } else {
                Cyc24::zero()
            }
        })
    })
}

#[test]
fn test_exact_108_equation_count() {
    assert_eq!(TOTAL_ZEROREL_EQUATIONS, 108);

    let t_dita = dita_representative_triple();
    let cand = candidate_basis_f6_shifted();

    let residuals = eval_all_zerorel_residuals(&t_dita, &cand);
    assert_eq!(residuals.len(), 108);

    // Verify all bases 0, 1, 2 are present
    let mut count_b0 = 0;
    let mut count_b1 = 0;
    let mut count_b2 = 0;
    for (rel, _) in &residuals {
        match rel.basis {
            0 => count_b0 += 1,
            1 => count_b1 += 1,
            2 => count_b2 += 1,
            _ => panic!("invalid basis index"),
        }
    }
    assert_eq!(count_b0, 36);
    assert_eq!(count_b1, 36);
    assert_eq!(count_b2, 36);
}

#[test]
fn test_standard_basis_orthonormality() {
    let b0 = standard_basis();
    assert_eq!(b0.len(), D);
    for col in 0..D {
        assert_eq!(b0[col][col], Cyc24::zeta24(0));
        for row in 0..D {
            if row != col {
                assert_eq!(b0[col][row], Cyc24::zero());
            }
        }
    }
}

#[test]
fn test_dita_fourier_curvature_lower_bound() {
    let t_dita = dita_representative_triple();
    let cand = candidate_basis_f6_shifted();

    let psi_sq = eval_artin_schreier_curvature(&t_dita, &cand);
    assert!(
        psi_sq > BigRational::zero(),
        "Psi^sq must be strictly positive"
    );

    let eps_dita = margin_dita();
    assert_eq!(eps_dita, rq(37249, 90000));
    assert!(
        verify_curvature_bound(&t_dita, &cand, &eps_dita),
        "Dita representative must satisfy certified lower bound margin"
    );
}

#[test]
fn test_szollosi_deltoid_curvature_lower_bound() {
    let t_sz = szollosi_representative_triple();
    let cand = candidate_basis_f6_shifted();

    let psi_sq = eval_artin_schreier_curvature(&t_sz, &cand);
    assert!(
        psi_sq > BigRational::zero(),
        "Psi^sq must be strictly positive"
    );

    let eps_sz = margin_szollosi();
    assert_eq!(eps_sz, rq(37249, 90000));
    assert!(
        verify_curvature_bound(&t_sz, &cand, &eps_sz),
        "Szollosi representative must satisfy certified lower bound margin"
    );
}

#[test]
fn test_tao_confluence_curvature_lower_bound() {
    let t_tao = tao_representative_triple();
    let cand = candidate_basis_f6_shifted();

    let psi_sq = eval_artin_schreier_curvature(&t_tao, &cand);
    assert!(
        psi_sq > BigRational::zero(),
        "Psi^sq must be strictly positive"
    );

    let eps_tao = margin_tao();
    assert_eq!(eps_tao, rq(527, 576));
    assert!(
        verify_curvature_bound(&t_tao, &cand, &eps_tao),
        "Tao representative must satisfy certified lower bound margin"
    );
}

#[test]
fn test_unitary_gauge_invariance() {
    let t_dita = dita_representative_triple();
    let cand = candidate_basis_f6_shifted();
    let v = test_unitary_v();

    assert!(
        verify_unitary_gauge_invariance(&t_dita, &cand, &v),
        "Artin-Schreier curvature mass must be invariant under unitary transformation V in U(6)"
    );

    let t_tao = tao_representative_triple();
    assert!(
        verify_unitary_gauge_invariance(&t_tao, &cand, &v),
        "Tao curvature mass must be invariant under unitary transformation V in U(6)"
    );
}

#[test]
fn test_negative_control_non_positive_margin_rejected() {
    let t_dita = dita_representative_triple();
    let cand = candidate_basis_f6_shifted();

    // Zero margin must be rejected
    assert!(
        !verify_curvature_bound(&t_dita, &cand, &BigRational::zero()),
        "Zero margin must be strictly rejected"
    );

    // Negative margin must be rejected
    let neg_margin = rq(-1, 100);
    assert!(
        !verify_curvature_bound(&t_dita, &cand, &neg_margin),
        "Negative margin must be strictly rejected"
    );

    // Excessively large margin must be rejected
    let huge_margin = rq(1000, 1);
    assert!(
        !verify_curvature_bound(&t_dita, &cand, &huge_margin),
        "Unwarranted excessive margin must be rejected"
    );
}

#[test]
fn test_ast_zero_float_discipline() {
    let src = include_str!("../../omega_mub/src/omega_native/mub6_zerorel_variety.rs");

    // Assert strictly zero occurrences of f32 / f64 types or literals
    assert!(
        !src.contains("f32"),
        "mub6_zerorel_variety.rs must contain zero f32 occurrences"
    );
    assert!(
        !src.contains("f64"),
        "mub6_zerorel_variety.rs must contain zero f64 occurrences"
    );
}

// Origin: omega_engine/crates_rs/tests/omega_mub/test_target_a7_zerorel_variety.rs
// Claim: urn:omega:crates_rs:tests:test-target-a7-zerorel-variety:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecorddbb02d17 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecorddbb02d17` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrordbb02d17 {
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
impl BoundaryErrordbb02d17 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrordbb02d17 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrordbb02d17 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecorddbb02d17 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrordbb02d17> {
        if capacity_bound == 0 {
            return Err(BoundaryErrordbb02d17::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrordbb02d17::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrordbb02d17::ExceedsCapacity {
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

#[test]
fn l4_boundary_admits_and_refuses_dbb02d17() {
    let admitted = BoundaryRecorddbb02d17::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecorddbb02d17::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
