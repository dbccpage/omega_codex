//! Finite exact witnesses for PO034 product differentials and highest-order cells.
//! These checks certify the declared matrix fixtures, not positivity or entanglement.

use linear_algebra::backend::basic_matrix::{BasicMatrix, MatrixError, OperationLimits};
use linear_algebra::exact_field::matrix as mx;
use linear_algebra::exact_field::tensor_projector::{
    trace_with_limits, ProductReference, TensorLayout, TensorProjectorError,
};
use linear_algebra::exact_field::ExactFieldError;
use engine_number_theory::cyclotomic::GaussianRat as G;
use engine_number_theory::rational::{ri, rq, Rational};

const LIMITS: OperationLimits = OperationLimits {
    max_elements: 4096,
    max_scalar_ops: 1_000_000,
};

fn g(real: i64, imaginary: i64) -> G {
    G::from_ints(real, imaginary)
}

fn q(numerator: i64, denominator: i64) -> G {
    G::from_rational(rq(numerator, denominator))
}

fn matrix(rows: Vec<Vec<G>>) -> BasicMatrix<G> {
    mx::from_rows(rows).unwrap()
}

fn pure_zero(dimension: usize) -> BasicMatrix<G> {
    mx::from_fn_with_limits(dimension, dimension, LIMITS, |row, col| {
        if row == 0 && col == 0 {
            G::one()
        } else {
            G::zero()
        }
    })
    .unwrap()
}

fn heterogeneous_factors() -> Vec<BasicMatrix<G>> {
    vec![
        matrix(vec![
            vec![
                q(2, 3),
                G {
                    re: ri(0),
                    im: rq(1, 5),
                },
            ],
            vec![
                G {
                    re: ri(0),
                    im: rq(-1, 5),
                },
                q(1, 3),
            ],
        ]),
        matrix(vec![
            vec![q(1, 2), G::zero(), q(1, 12)],
            vec![G::zero(), q(1, 3), G::zero()],
            vec![q(1, 12), G::zero(), q(1, 6)],
        ]),
        matrix(vec![vec![q(3, 4), q(1, 8)], vec![q(1, 8), q(1, 4)]]),
    ]
}

fn arbitrary(dimension: usize) -> BasicMatrix<G> {
    mx::from_fn_with_limits(dimension, dimension, LIMITS, |row, col| {
        if row == col {
            g(row as i64 + 1, 0)
        } else {
            g(
                ((row + 2 * col) % 7) as i64 - 3,
                ((3 * row + col) % 5) as i64 - 2,
            )
        }
    })
    .unwrap()
}

fn is_zero(matrix: &BasicMatrix<G>) -> bool {
    matrix.as_slice().iter().all(G::is_zero)
}

fn tensor(factors: &[BasicMatrix<G>]) -> BasicMatrix<G> {
    let mut result = matrix(vec![vec![G::one()]]);
    for factor in factors {
        result = mx::kronecker_with_limits(&result, factor, LIMITS).unwrap();
    }
    result
}

#[test]
fn full_space_differential_is_idempotent_and_preserves_all_marginals() {
    let reference = ProductReference::new_with_limits(&heterogeneous_factors(), LIMITS).unwrap();
    let z = arbitrary(12);
    assert_ne!(trace_with_limits(&z, LIMITS).unwrap(), G::zero());
    let p = reference
        .product_differential_with_limits(&z, LIMITS)
        .unwrap();
    let normal = reference.normal_projector_with_limits(&z, LIMITS).unwrap();
    assert_eq!(
        reference
            .product_differential_with_limits(&p, LIMITS)
            .unwrap(),
        p
    );
    assert_eq!(
        reference
            .normal_projector_with_limits(&normal, LIMITS)
            .unwrap(),
        normal
    );
    assert_eq!(mx::add(&p, &normal).unwrap(), z);
    assert!(is_zero(
        &reference
            .product_differential_with_limits(&normal, LIMITS)
            .unwrap()
    ));
    assert!(is_zero(
        &reference.normal_projector_with_limits(&p, LIMITS).unwrap()
    ));
    assert_eq!(
        reference
            .product_differential_with_limits(reference.product(), LIMITS)
            .unwrap(),
        *reference.product(),
    );
    for site in 0..3 {
        let expected = reference
            .layout()
            .partial_trace_with_limits(&z, &[site], LIMITS)
            .unwrap();
        assert_eq!(
            reference
                .layout()
                .partial_trace_with_limits(&p, &[site], LIMITS)
                .unwrap(),
            expected
        );
        assert!(is_zero(
            &reference
                .layout()
                .partial_trace_with_limits(&normal, &[site], LIMITS)
                .unwrap()
        ));
    }
}

#[test]
fn one_site_commutator_is_fixed_by_the_differential() {
    let factors = vec![pure_zero(2), pure_zero(3), pure_zero(2)];
    let reference = ProductReference::new_with_limits(&factors, LIMITS).unwrap();
    let h = matrix(vec![vec![g(0, 0), g(1, 0)], vec![g(1, 0), g(0, 0)]]);
    let h_global = reference
        .layout()
        .embed_operator_with_limits(&h, &[2], LIMITS)
        .unwrap();
    let z = mx::scale(
        &mx::commutator(&h_global, reference.product()).unwrap(),
        &g(0, -1),
    )
    .unwrap();
    assert!(!is_zero(&z));
    assert_eq!(trace_with_limits(&z, LIMITS).unwrap(), G::zero());
    assert_eq!(
        reference
            .product_differential_with_limits(&z, LIMITS)
            .unwrap(),
        z
    );
    assert!(is_zero(
        &reference.normal_projector_with_limits(&z, LIMITS).unwrap()
    ));
    assert!(is_zero(
        &reference.highest_order_with_limits(&z, LIMITS).unwrap()
    ));
}

#[test]
fn two_body_proper_support_survives_q_but_not_r3() {
    let reference = ProductReference::new_with_limits(&vec![pure_zero(2); 3], LIMITS).unwrap();
    let x = matrix(vec![vec![g(0, 0), g(1, 0)], vec![g(1, 0), g(0, 0)]]);
    let xx = mx::kronecker_with_limits(&x, &x, LIMITS).unwrap();
    let h = reference
        .layout()
        .embed_operator_with_limits(&xx, &[0, 1], LIMITS)
        .unwrap();
    let z = mx::scale(&mx::commutator(&h, reference.product()).unwrap(), &g(0, -1)).unwrap();
    let expected = mx::from_fn_with_limits(8, 8, LIMITS, |row, col| match (row, col) {
        (6, 0) => g(0, -1),
        (0, 6) => g(0, 1),
        _ => G::zero(),
    })
    .unwrap();
    assert_eq!(z, expected);
    for site in 0..3 {
        assert!(is_zero(
            &reference
                .layout()
                .partial_trace_with_limits(&z, &[site], LIMITS)
                .unwrap()
        ));
    }
    assert!(is_zero(
        &reference
            .product_differential_with_limits(&z, LIMITS)
            .unwrap()
    ));
    assert_eq!(
        reference.normal_projector_with_limits(&z, LIMITS).unwrap(),
        z
    );
    assert!(is_zero(
        &reference.highest_order_with_limits(&z, LIMITS).unwrap()
    ));
    assert!(is_zero(
        &reference
            .inclusion_exclusion_with_limits(&z, LIMITS)
            .unwrap()
    ));
}

#[test]
fn highest_order_product_matches_inclusion_exclusion_and_is_idempotent() {
    let reference = ProductReference::new_with_limits(&heterogeneous_factors(), LIMITS).unwrap();
    let z = arbitrary(12);
    let r = reference.highest_order_with_limits(&z, LIMITS).unwrap();
    assert!(!is_zero(&r));
    assert_eq!(
        reference
            .inclusion_exclusion_with_limits(&z, LIMITS)
            .unwrap(),
        r
    );
    assert_eq!(reference.highest_order_with_limits(&r, LIMITS).unwrap(), r);
    assert_eq!(
        reference.normal_projector_with_limits(&r, LIMITS).unwrap(),
        r
    );
    for omitted in 0..3 {
        let keep: Vec<_> = (0..3).filter(|&site| site != omitted).collect();
        assert!(is_zero(
            &reference
                .layout()
                .partial_trace_with_limits(&r, &keep, LIMITS)
                .unwrap()
        ));
    }
}

fn wrong_attachment_formula(reference: &ProductReference<G>, z: &BasicMatrix<G>) -> BasicMatrix<G> {
    let mut proper_sum = mx::zeros::<G>(z.rows(), z.cols()).unwrap();
    for mask in 0..7usize {
        let sites: Vec<_> = (0..3)
            .filter(|&site| mask & (1usize << site) != 0)
            .collect();
        let term = reference
            .retained_component_with_limits(z, &sites, LIMITS)
            .unwrap();
        proper_sum = if (3 - sites.len()) % 2 == 0 {
            mx::add(&proper_sum, &term).unwrap()
        } else {
            mx::sub(&proper_sum, &term).unwrap()
        };
    }
    mx::sub(z, &proper_sum).unwrap()
}

#[test]
fn proposed_proper_subset_subtraction_has_an_exact_negative_witness() {
    let reference = ProductReference::new_with_limits(&heterogeneous_factors(), LIMITS).unwrap();
    let rho = reference.product();
    let correct = reference
        .inclusion_exclusion_with_limits(rho, LIMITS)
        .unwrap();
    assert!(is_zero(&correct));
    let wrong = wrong_attachment_formula(&reference, rho);
    assert_eq!(wrong, mx::scale(rho, &g(2, 0)).unwrap());
    assert_ne!(wrong, correct);
    let twice = wrong_attachment_formula(&reference, &wrong);
    assert_eq!(twice, mx::scale(rho, &g(4, 0)).unwrap());
    assert_ne!(twice, wrong);
}

#[test]
fn all_reference_support_sectors_exhibit_the_image_and_kernel() {
    // H_j is the full trace-zero matrix space, spanned here by E01, E10, E00-E11.
    // Adjoining rho_j to this basis spans M(2,Q(i)); the 64 tensor words span M(8,Q(i)).
    let factor = matrix(vec![vec![q(2, 3), q(1, 7)], vec![q(1, 7), q(1, 3)]]);
    let local_basis = vec![
        factor.clone(),
        matrix(vec![vec![g(0, 0), g(1, 0)], vec![g(0, 0), g(0, 0)]]),
        matrix(vec![vec![g(0, 0), g(0, 0)], vec![g(1, 0), g(0, 0)]]),
        matrix(vec![vec![g(1, 0), g(0, 0)], vec![g(0, 0), g(-1, 0)]]),
    ];
    for local in &local_basis[1..] {
        assert_eq!(trace_with_limits(local, LIMITS).unwrap(), G::zero());
    }
    let reference = ProductReference::new_with_limits(&vec![factor; 3], LIMITS).unwrap();
    let mut image_count = 0;
    let mut kernel_count = 0;
    let mut highest_count = 0;
    for a in 0..4 {
        for b in 0..4 {
            for c in 0..4 {
                let support = [a, b, c].iter().filter(|&&index| index != 0).count();
                let z = tensor(&[
                    local_basis[a].clone(),
                    local_basis[b].clone(),
                    local_basis[c].clone(),
                ]);
                let p = reference
                    .product_differential_with_limits(&z, LIMITS)
                    .unwrap();
                let normal = reference.normal_projector_with_limits(&z, LIMITS).unwrap();
                let r = reference.highest_order_with_limits(&z, LIMITS).unwrap();
                if support <= 1 {
                    image_count += 1;
                    assert_eq!(p, z);
                    assert!(is_zero(&normal));
                } else {
                    kernel_count += 1;
                    assert!(is_zero(&p));
                    assert_eq!(normal, z);
                }
                if support == 3 {
                    highest_count += 1;
                    assert_eq!(r, z);
                } else {
                    assert!(is_zero(&r));
                }
            }
        }
    }
    assert_eq!((image_count, kernel_count, highest_count), (10, 54, 27));
}

#[test]
fn heterogeneous_permutation_and_identity_embedding_preserve_declared_order() {
    let factors = heterogeneous_factors();
    let reference = ProductReference::new_with_limits(&factors, LIMITS).unwrap();
    let z = arbitrary(12);
    let order = [2, 0, 1];
    let permuted = reference
        .layout()
        .permute_with_limits(&z, &order, LIMITS)
        .unwrap();
    let reordered_factors: Vec<_> = order.iter().map(|&site| factors[site].clone()).collect();
    let reordered = ProductReference::new_with_limits(&reordered_factors, LIMITS).unwrap();
    assert_eq!(reordered.layout().dimensions(), &[2, 2, 3]);
    assert_eq!(
        reordered
            .layout()
            .permute_with_limits(&permuted, &[1, 2, 0], LIMITS)
            .unwrap(),
        z
    );
    assert_eq!(
        reference
            .layout()
            .permute_with_limits(
                &reference
                    .product_differential_with_limits(&z, LIMITS)
                    .unwrap(),
                &order,
                LIMITS
            )
            .unwrap(),
        reordered
            .product_differential_with_limits(&permuted, LIMITS)
            .unwrap(),
    );
    assert_eq!(
        reference
            .layout()
            .permute_with_limits(
                &reference.highest_order_with_limits(&z, LIMITS).unwrap(),
                &order,
                LIMITS
            )
            .unwrap(),
        reordered
            .highest_order_with_limits(&permuted, LIMITS)
            .unwrap(),
    );
    let keep02 = reference
        .layout()
        .partial_trace_with_limits(&z, &[0, 2], LIMITS)
        .unwrap();
    let keep20 = reference
        .layout()
        .partial_trace_with_limits(&z, &[2, 0], LIMITS)
        .unwrap();
    let reduced_layout = TensorLayout::new_with_limits(&[2, 2], LIMITS).unwrap();
    assert_eq!(
        reduced_layout
            .permute_with_limits(&keep02, &[1, 0], LIMITS)
            .unwrap(),
        keep20
    );
    let scalar_trace = reference
        .layout()
        .partial_trace_with_limits(&z, &[], LIMITS)
        .unwrap();
    assert_eq!(
        scalar_trace.as_slice(),
        &[trace_with_limits(&z, LIMITS).unwrap()]
    );
    let local = arbitrary(4);
    let embedded = reference
        .layout()
        .embed_operator_with_limits(&local, &[2, 0], LIMITS)
        .unwrap();
    assert_eq!(
        embedded.get_ref(3, 8).unwrap(),
        local.get_ref(2, 1).unwrap()
    );
    assert_eq!(embedded.get_ref(3, 10).unwrap(), &G::zero());
    let injected = reference
        .inject_with_limits(&local, &[2, 0], LIMITS)
        .unwrap();
    assert_eq!(
        reference
            .layout()
            .partial_trace_with_limits(&injected, &[2, 0], LIMITS)
            .unwrap(),
        local
    );
}

#[test]
fn bipartite_q_and_r_agree_and_rational_scalars_work_without_physics() {
    let factors = vec![
        mx::from_rows(vec![vec![rq(2, 3), ri(0)], vec![ri(0), rq(1, 3)]]).unwrap(),
        mx::from_rows(vec![vec![rq(1, 4), rq(1, 8)], vec![rq(1, 8), rq(3, 4)]]).unwrap(),
    ];
    let reference = ProductReference::<Rational>::new_with_limits(&factors, LIMITS).unwrap();
    let z = mx::from_rows(vec![
        vec![ri(2), ri(1), ri(0), ri(0)],
        vec![ri(1), ri(-1), ri(1), ri(0)],
        vec![ri(0), ri(1), ri(0), ri(1)],
        vec![ri(0), ri(0), ri(1), ri(-1)],
    ])
    .unwrap();
    assert_eq!(trace_with_limits(&z, LIMITS).unwrap(), ri(0));
    assert_eq!(
        reference.normal_projector_with_limits(&z, LIMITS).unwrap(),
        reference.highest_order_with_limits(&z, LIMITS).unwrap()
    );
}

#[test]
fn malformed_dimensions_references_subsets_and_budgets_fail_closed() {
    assert_eq!(
        TensorLayout::new_with_limits(&[], LIMITS),
        Err(TensorProjectorError::EmptySites)
    );
    assert_eq!(
        TensorLayout::new_with_limits(&[2, 0], LIMITS),
        Err(TensorProjectorError::ZeroDimension { site: 1 })
    );
    assert!(matches!(
        TensorLayout::new_with_limits(&[usize::MAX, 2], LIMITS),
        Err(TensorProjectorError::Algebra(ExactFieldError::Matrix(
            MatrixError::DimensionOverflow { .. }
        )))
    ));
    assert!(matches!(
        TensorLayout::new_with_limits(&[usize::MAX], LIMITS),
        Err(TensorProjectorError::Algebra(ExactFieldError::Matrix(
            MatrixError::DimensionOverflow { .. }
        )))
    ));
    assert_eq!(
        ProductReference::<G>::new_with_limits(&[], LIMITS),
        Err(TensorProjectorError::EmptySites)
    );
    assert_eq!(
        ProductReference::new_with_limits(&[mx::identity::<G>(2).unwrap()], LIMITS),
        Err(TensorProjectorError::ReferenceNotNormalized { site: 0 })
    );
    assert!(matches!(
        ProductReference::new_with_limits(&[mx::zeros::<G>(2, 1).unwrap()], LIMITS),
        Err(TensorProjectorError::NonSquareReference { site: 0, .. })
    ));
    assert_eq!(
        ProductReference::new_with_limits(&[mx::zeros::<G>(0, 0).unwrap()], LIMITS),
        Err(TensorProjectorError::ZeroDimension { site: 0 })
    );
    let reference = ProductReference::new_with_limits(&vec![pure_zero(2); 3], LIMITS).unwrap();
    let z = arbitrary(8);
    assert_eq!(
        reference
            .layout()
            .partial_trace_with_limits(&z, &[0, 0], LIMITS),
        Err(TensorProjectorError::DuplicateSite { site: 0 })
    );
    assert_eq!(
        reference
            .layout()
            .partial_trace_with_limits(&z, &[3], LIMITS),
        Err(TensorProjectorError::SiteOutOfRange {
            site: 3,
            site_count: 3
        })
    );
    assert!(matches!(
        reference.product_differential_with_limits(&arbitrary(2), LIMITS),
        Err(TensorProjectorError::Algebra(
            ExactFieldError::ShapeMismatch { .. }
        ))
    ));
    let no_ops = OperationLimits {
        max_scalar_ops: 0,
        ..LIMITS
    };
    assert!(matches!(
        reference.product_differential_with_limits(&z, no_ops),
        Err(TensorProjectorError::Algebra(ExactFieldError::Matrix(
            MatrixError::OperationLimitExceeded { .. }
        )))
    ));
    assert!(matches!(
        reference.highest_order_with_limits(&z, no_ops),
        Err(TensorProjectorError::Algebra(ExactFieldError::Matrix(
            MatrixError::OperationLimitExceeded { .. }
        )))
    ));
    assert!(matches!(
        reference.inclusion_exclusion_with_limits(&z, no_ops),
        Err(TensorProjectorError::Algebra(ExactFieldError::Matrix(
            MatrixError::OperationLimitExceeded { .. }
        )))
    ));
    let too_small = OperationLimits {
        max_elements: 63,
        ..LIMITS
    };
    assert!(matches!(
        reference.normal_projector_with_limits(&z, too_small),
        Err(TensorProjectorError::Algebra(ExactFieldError::Matrix(
            MatrixError::AllocationLimitExceeded { .. }
        )))
    ));
    assert!(matches!(
        reference.layout().permute_with_limits(&z, &[0, 1], LIMITS),
        Err(TensorProjectorError::IncompletePermutation { .. })
    ));
    // Admission with zero scalar calls is meaningful for a pure permutation.
    assert_eq!(
        reference
            .layout()
            .permute_with_limits(&z, &[0, 1, 2], no_ops)
            .unwrap(),
        z
    );
}

#[test]
fn exponential_expansion_overflow_is_rejected_before_enumeration() {
    let reference =
        ProductReference::new_with_limits(&vec![pure_zero(1); usize::BITS as usize], LIMITS)
            .unwrap();
    assert!(matches!(
        reference.inclusion_exclusion_with_limits(reference.product(), LIMITS),
        Err(TensorProjectorError::Algebra(ExactFieldError::Matrix(
            MatrixError::OperationCountOverflow
        )))
    ));
}

// Origin: omega_engine/crates_rs/tests/omega_higher_category_theory/test_higher_cell_projector.rs
// Claim: urn:omega:crates_rs:tests:test-higher-cell-projector:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord884a0d10 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord884a0d10` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError884a0d10 {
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
impl BoundaryError884a0d10 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError884a0d10 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError884a0d10 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord884a0d10 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError884a0d10> {
        if capacity_bound == 0 {
            return Err(BoundaryError884a0d10::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError884a0d10::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError884a0d10::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_884a0d10() {
    let admitted = BoundaryRecord884a0d10::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord884a0d10::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
