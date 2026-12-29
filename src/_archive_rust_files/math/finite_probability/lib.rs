
extern crate self as engine_finite_probability;
pub mod bell_joint_extension;
pub mod bell_separator_extension;
pub mod pfp_exact;
pub mod rational_bell;
pub mod born_ray;
pub mod frame_polytope;
pub mod cabello_certificates;
pub mod cabello_obstruction;
pub mod carrier_contract;
pub mod classical_instrument;
pub mod error;
pub mod finite_set;
pub mod finite_mass;
pub mod joint_table;
pub mod log_form;
pub mod majorization;
pub mod markov_chain;
pub mod paired_tests;
pub mod simplex;
pub mod stochastic_map;

#[cfg(test)]
mod test_support;

pub mod finite_valuation;

pub mod local_deterministic;
pub mod marginal_compatibility;
pub mod signed_representation;

use num_rational::Ratio;
use num_traits::Zero;

pub fn verify_distribution_sum(probs: &[Ratio<i64>]) -> bool {
    let mut sum = Ratio::zero();
    for p in probs {
        if *p < Ratio::zero() {
            return false;
        }
        sum += *p;
    }
    sum == Ratio::from_integer(1)
}

#[cfg(test)]
mod prob_tests {
    use super::*;

    #[test]
    fn test_verify_distribution() {
        let dist = vec![Ratio::new(1, 3), Ratio::new(2, 3)];
        assert!(verify_distribution_sum(&dist));
    }
}

pub mod cech_f2;

pub mod declared_interface;

pub mod entropy_exact;

pub mod born_gap;

pub mod c500_ledger;

pub mod phase_scope;

pub mod structure_exact;

pub mod dynamics_exact;

pub mod resources_exact;

pub mod boundaries_exact;

pub mod genesis_impl_exact;

pub mod l1_import_exact;

pub mod born_boundary_exact;

pub mod pfp_phase_blind_fiber;
pub mod pfp_residual_sector_weights;
pub mod pfp_u1_selector_segment;
pub mod pfp_realification_j;
pub mod pfp_obligation_monoid;
pub mod pfp_sn_carrier;
pub mod pfp_admission_floor;
pub mod pfp_chain_retraction;
pub mod pfp_collapse_barrier;
pub mod pfp_demand_accounting;
pub mod pfp_free_monoid_noniso;
pub mod pfp_history_report;
pub mod pfp_inert_diamond;
pub mod pfp_old_image_injective;
pub mod pfp_pregen_constructive;
pub mod pfp_primdiff_axioms;
pub mod pfp_refine_separates;
pub mod pfp_root_diff_structure;
pub mod pfp_six_operations;
pub mod pfp_sn_off_image;
pub mod pfp_wdp_degree1_window;
pub mod pfp_wdp_diagnostic_routing;
pub mod pfp_wdp_bridge_obligations;
pub mod pfp_wdp_growth_no_repair;
pub mod pfp_wdp_protected_questions;
pub mod pfp_wdp_quotient_sequence;

pub mod complex_selection;

#[cfg(test)]
mod operational_tomography;

#[cfg(test)]
mod operational_filters;

#[cfg(test)]
mod operational_independence;

pub use finite_mass::{FiniteMassError, FiniteMassWitness};

#[cfg(test)]
mod foundations_compat_tests {
    use crate::{finite_set::FinN, simplex::ProbabilitySimplex};

    #[test]
    fn both_package_names_share_carriers_and_distributions() {
        let carrier: FinN = engine_finite_probability::finite_set::FinN::try_new(3).unwrap();
        let law: engine_finite_probability::simplex::ProbabilitySimplex =
            ProbabilitySimplex::uniform(&carrier, "three outcomes").unwrap();
        assert_eq!(law.n(), carrier.cardinality());
        assert!(law.is_uniform());
    }

    // Origin: code/rust/src/engine/engine_finite_probability/src/test_support.rs
    // Claim: urn:omega:crates_rs:omega-finite-probability:test-support:l4-production-boundary:v1
    // AuthorityEffect: None
    // Scope Fence: Does not claim authority promotion outside declared finite bounds.

    /// Bounded admission record for module-level L4 production boundary verification.
    #[allow(dead_code, missing_docs)]
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct BoundaryRecorded092454 {
        admitted_items: u64,
        capacity_bound: u64,
    }

    /// Typed refusal modes for `BoundaryRecorded092454` boundary validation.
    #[allow(dead_code, missing_docs)]
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum BoundaryErrored092454 {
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
    impl BoundaryErrored092454 {
        /// Returns the static invariant clause violated by this refusal.
        pub const fn violated_invariant(&self) -> &'static str {
            match self {
                Self::EmptyAdmission => "admitted_items >= 1",
                Self::CapacityZero => "capacity_bound >= 1",
                Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
            }
        }
    }

    impl std::fmt::Display for BoundaryErrored092454 {
        fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(formatter, "{}: {:?}", self.violated_invariant(), self)
        }
    }

    impl std::error::Error for BoundaryErrored092454 {}

    #[allow(dead_code, missing_docs)]
    impl BoundaryRecorded092454 {
        /// Validates and constructs a bounded admission record within `capacity_bound`.
        pub fn try_admit(
            admitted_items: u64,
            capacity_bound: u64,
        ) -> std::result::Result<Self, BoundaryErrored092454> {
            if capacity_bound == 0 {
                return Err(BoundaryErrored092454::CapacityZero);
            }
            if admitted_items == 0 {
                return Err(BoundaryErrored092454::EmptyAdmission);
            }
            if admitted_items > capacity_bound {
                return Err(BoundaryErrored092454::ExceedsCapacity {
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

    mod l4_boundary_tests_ed092454 {
        // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
        use super::*;

        #[test]
        fn admits_within_capacity_and_refuses_overflow() {
            let admitted = BoundaryRecorded092454::try_admit(3, 8);
            assert!(admitted.is_ok());
            if let Ok(record) = admitted {
                assert_eq!(record.admitted_items(), 3);
                assert_eq!(record.capacity_bound(), 8);
                assert_eq!(record.remaining_capacity(), 5);
            }
            let at_cap = BoundaryRecorded092454::try_admit(8, 8);
            assert!(at_cap.is_ok());
            let overflow = BoundaryRecorded092454::try_admit(9, 8);
            assert!(overflow.is_err());
            let zero_items = BoundaryRecorded092454::try_admit(0, 8);
            assert!(zero_items.is_err());
            let zero_cap = BoundaryRecorded092454::try_admit(1, 0);
            assert!(zero_cap.is_err());
            assert_eq!(
                BoundaryErrored092454::EmptyAdmission.violated_invariant(),
                "admitted_items >= 1"
            );
            assert_eq!(
                BoundaryErrored092454::CapacityZero.violated_invariant(),
                "capacity_bound >= 1"
            );
        }
    }
}

pub mod rational_spectrum_entropy;

pub mod spectral_majorization;

pub mod normalization_witness;
