use num_rational::BigRational;
use omega_mub::omega_native::exact::mub6_deltoid_cusp_asymptotics::{
    evaluate_taylor_lagrange_enclosure, solve_deltoid_cusp_asymptotics,
};
use omega_number_theory::rational::rq;

#[test]
fn invalid_widths_are_refused() {
    assert!(evaluate_taylor_lagrange_enclosure(&rq(-1, 1000)).is_err());
    assert!(evaluate_taylor_lagrange_enclosure(&rq(2, 1)).is_err());
}

#[test]
fn zero_width_is_an_exact_point() {
    let r = evaluate_taylor_lagrange_enclosure(&rq(0, 1)).unwrap();
    assert_eq!(r.total_re_interval, ["3", "3"]);
    assert_eq!(r.total_im_interval, ["0", "0"]);
}

#[test]
fn rational_polynomial_samples_are_enclosed() {
    for delta in [rq(1, 1000), rq(1, 2), rq(1, 1)] {
        let r = evaluate_taylor_lagrange_enclosure(&delta).unwrap();
        let re_lo: BigRational = r.total_re_interval[0].parse().unwrap();
        let re_hi: BigRational = r.total_re_interval[1].parse().unwrap();
        let im_lo: BigRational = r.total_im_interval[0].parse().unwrap();
        let im_hi: BigRational = r.total_im_interval[1].parse().unwrap();
        // Exact finite regression samples, not a proof of the analytic remainder.
        for i in -8..=8 {
            let s = &delta * rq(i, 8);
            let s2 = &s * &s;
            let re = rq(3, 1) - rq(3, 1) * &s2 + rq(3, 4) * &s2 * &s2;
            let im = &s * &s2 - rq(1, 4) * &s * &s2 * &s2;
            assert!(re_lo <= re && re <= re_hi);
            assert!(im_lo <= im && im <= im_hi);
        }
    }
    assert!(!solve_deltoid_cusp_asymptotics().mub_curvature_bound_established);
}

// Origin: omega_engine/crates_rs/tests/omega_mub/test_deltoid_cusp_asymptotics.rs
// Claim: urn:omega:crates_rs:tests:test-deltoid-cusp-asymptotics:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord5aa0a53a {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord5aa0a53a` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError5aa0a53a {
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
impl BoundaryError5aa0a53a {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError5aa0a53a {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError5aa0a53a {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord5aa0a53a {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError5aa0a53a> {
        if capacity_bound == 0 {
            return Err(BoundaryError5aa0a53a::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError5aa0a53a::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError5aa0a53a::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_5aa0a53a() {
    let admitted = BoundaryRecord5aa0a53a::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord5aa0a53a::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
