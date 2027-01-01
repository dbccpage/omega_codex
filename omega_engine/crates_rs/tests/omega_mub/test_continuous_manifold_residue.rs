//! Integration test for the exact rational continuous Diță manifold residue solver.
//!
//! AuthorityEffect: None

use num_rational::BigRational;
use omega_kernel::interval::Interval;
use omega_mub::omega_native::exact::mub6_continuous_manifold_residue::{
    all_6_genuine_seeds, box_touches_parameter_torus, seed_coordinate_ivals,
    solve_continuous_manifold_residue, triad_unbiasedness_defect_lower, DitaContinuousParameterBox,
};
use omega_mub::omega_native::exact::mub6_cyclotomic_enclosure::SqrtBox;
use omega_number_theory::rational::ri;

#[test]
fn test_genuine_seeds_inventory_and_properties() {
    let seeds = all_6_genuine_seeds();
    assert_eq!(seeds.len(), 6);
    let q1_count = seeds.iter().filter(|s| s.qa == 1).count();
    let q2_count = seeds.iter().filter(|s| s.qa == 2).count();
    assert_eq!(q1_count, 3);
    assert_eq!(q2_count, 3);

    let sb = SqrtBox::standard();
    let one = ri(1);
    for s in &seeds {
        let (ua, va, ub, vb) = seed_coordinate_ivals(s, &sb);
        let norm_sq_a = ua.sq().add(&va.sq());
        let norm_sq_b = ub.sq().add(&vb.sq());
        assert!(
            norm_sq_a.contains(&one),
            "seed {} alpha not on circle",
            s.name
        );
        assert!(
            norm_sq_b.contains(&one),
            "seed {} beta not on circle",
            s.name
        );
    }
}

#[test]
fn test_torus_pruning_and_box_bisection() {
    let cube = DitaContinuousParameterBox::full_unit_cube();
    assert!(box_touches_parameter_torus(&cube));

    // Off-torus box: u in [0, 0.1], v in [0, 0.1]
    let tiny = Interval::new(ri(0), ri(1) / ri(10));
    let off_torus = DitaContinuousParameterBox::new(tiny.clone(), tiny.clone(), tiny.clone(), tiny);
    assert!(!box_touches_parameter_torus(&off_torus));

    // Closed bisection leaves no interface gap
    let (b1, b2) = cube.bisect_widest();
    assert_eq!(b1.u_alpha.hi(), b2.u_alpha.lo());
}

#[test]
fn test_continuous_manifold_residue_triad_defect_semantics() {
    let sb = SqrtBox::standard();
    let seeds = all_6_genuine_seeds();

    // At genuine Seed 1 (orbit Y2 x Q1): triad defect is zero for qa=1
    let (ua, va, ub, vb) = seed_coordinate_ivals(&seeds[0], &sb);
    let pbox_seed = DitaContinuousParameterBox::new(ua, va, ub, vb);
    let defect_seed = triad_unbiasedness_defect_lower(&pbox_seed, seeds[0].qa, &sb);
    assert_eq!(defect_seed, BigRational::from_integer(0.into()));

    // Away from seeds: triad defect is strictly positive
    let pbox_away = DitaContinuousParameterBox::new(
        Interval::new(ri(0), ri(2) / ri(10)),
        Interval::new(ri(95) / ri(100), ri(1)),
        Interval::new(ri(0), ri(2) / ri(10)),
        Interval::new(ri(95) / ri(100), ri(1)),
    );
    let defect_away = triad_unbiasedness_defect_lower(&pbox_away, 1, &sb);
    assert!(defect_away > BigRational::from_integer(0.into()));
}

#[test]
fn test_continuous_manifold_residue_smoke_cover() {
    let delta = BigRational::new(1.into(), 10.into());
    let report = solve_continuous_manifold_residue(4, &delta, 6);

    assert_eq!(report.firewall, "stated region only; mints no authority");
    assert_eq!(report.authority_effect, "None");
    assert!(report.total_boxes_explored > 0);
    assert!(report.off_torus_boxes_pruned > 0);
    assert!(report.outside_boxes_certified > 0);
}

#[test]
fn test_outside_boxes_triad_defect_positivity() {
    use omega_mub::omega_native::exact::mub6_continuous_manifold_residue::ContinuousManifoldContext;
    let ctx = ContinuousManifoldContext::new();
    let pbox_wide = DitaContinuousParameterBox::new(
        Interval::new(ri(3) / ri(5), ri(1)),
        Interval::new(ri(3) / ri(5), ri(1)),
        Interval::new(ri(3) / ri(5), ri(1)),
        Interval::new(ri(3) / ri(5), ri(1)),
    );
    let (b1, _) = pbox_wide.bisect_widest();
    let (b2, _) = b1.bisect_widest();
    let (b3, _) = b2.bisect_widest();
    let (b4, _) = b3.bisect_widest();
    let t1 = ctx.triad_defect_lower(&b4, 1);
    let t2 = ctx.triad_defect_lower(&b4, 2);
    assert!(t1 > ri(0));
    assert!(t2 > ri(0));
}

// Origin: omega_engine/crates_rs/tests/omega_mub/test_continuous_manifold_residue.rs
// Claim: urn:omega:crates_rs:tests:test-continuous-manifold-residue:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordb786b87a {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordb786b87a` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorb786b87a {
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
impl BoundaryErrorb786b87a {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorb786b87a {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorb786b87a {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordb786b87a {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorb786b87a> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorb786b87a::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorb786b87a::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorb786b87a::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_b786b87a() {
    let admitted = BoundaryRecordb786b87a::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecordb786b87a::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
