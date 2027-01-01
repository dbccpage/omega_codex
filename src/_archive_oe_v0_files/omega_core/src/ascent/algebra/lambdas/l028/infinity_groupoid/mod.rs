//! --- yaml
//! title: infinity_groupoid
//! file_name: infinity_groupoid.rs
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Homotopy Type Theory
//! substrate: Rust
//! version: 3
//! ---
//!
//! # Infinity-Groupoid Infrastructure
//!
//! This module provides the homotopy-theoretic infrastructure for
//! the sign obstruction theory, including:
//!
//! - Fundamental infinity-groupoids from posets
//! - Twisted groupoids with sign sheaf coefficients
//! - Infinity-topos and sheafification
//! - Homotopy hypothesis verification
//!
//! ## Module Structure
//!
//! - `fundamental`: FundamentalInfinityGroupoid, TruncatedGroupoid, homotopy groups
//! - `sheaves`: InfinityTopos, InfinitySheaf, TwistedInfinityGroupoid
//! - `obstruction`: SignProblemObstruction, HomotopyHypothesisVerifier

// Sub-modules
pub mod fundamental;
pub mod obstruction;
pub mod sheaves;

// Re-exports for backward compatibility
pub use fundamental::{
    CohomologyClass, FundamentalInfinityGroupoid, GradedModule, HomotopyGroup, KInvariant,
    LazyCache, Nerve, Ordinal, Poset, Simplex, TruncatedGroupoid, Vertex, Witness,
};
pub use obstruction::{
    CechCohomology, CompleteInvariant, CompleteObstruction, FullVerificationReport,
    HomotopyHypothesisVerifier, SignProblemObstruction, VerificationResult,
};
pub use sheaves::{
    GlobalSectionSpace, InfinityPresheaf, InfinitySheaf, InfinitySheafCategory, InfinityTopos,
    ObstructionData, Sheaf, SheafClone, SignSheaf, Site, Space, TwistedInfinityGroupoid,
};

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fundamental_groupoid_from_poset() {
        let poset = Poset;
        let groupoid = FundamentalInfinityGroupoid::from_poset(&poset);
        // pi_0 should be trivial (connected)
        let pi_0 = groupoid.homotopy_group(0);
        assert!(pi_0.is_trivial());
        assert_eq!(pi_0.level, 0);
    }

    #[test]
    fn test_fundamental_group() {
        let poset = Poset;
        let groupoid = FundamentalInfinityGroupoid::from_poset(&poset);
        let pi_1 = groupoid.homotopy_group(1);
        assert_eq!(pi_1.level, 1);
        assert!(!pi_1.is_trivial(), "pi_1 should be non-trivial");
    }

    #[test]
    fn test_higher_homotopy_groups() {
        let poset = Poset;
        let groupoid = FundamentalInfinityGroupoid::from_poset(&poset);
        let pi_2 = groupoid.homotopy_group(2);
        assert_eq!(pi_2.level, 2);
        // pi_2 is the only non-trivial higher group in the mock
        assert!(!pi_2.is_trivial());
        assert!((pi_2.norm() - 0.5).abs() < 1e-6);

        let pi_3 = groupoid.homotopy_group(3);
        assert!(pi_3.is_trivial());
    }

    #[test]
    fn test_homotopy_group_caching() {
        let poset = Poset;
        let groupoid = FundamentalInfinityGroupoid::from_poset(&poset);
        let first = groupoid.homotopy_group(1);
        let second = groupoid.homotopy_group(1);
        assert_eq!(first, second, "Cached homotopy groups should be equal");
    }

    #[test]
    fn test_postnikov_truncation() {
        let poset = Poset;
        let groupoid = FundamentalInfinityGroupoid::from_poset(&poset);
        let truncated = groupoid.truncate(3);
        assert_eq!(truncated.level, 3);
        assert_eq!(truncated.k_invariants.len(), 3);
    }

    #[test]
    fn test_twisted_groupoid_sign_problem() {
        let poset = Poset;
        let twist = SignSheaf;
        let twisted = TwistedInfinityGroupoid::new(&poset, &twist);
        let obstruction = twisted.sign_problem_obstruction();
        assert!(
            !obstruction.is_trivial,
            "Sign problem should have non-trivial obstruction"
        );
        assert_eq!(obstruction.homotopy_class.level, 1);
    }

    #[test]
    fn test_cohomology_class_isomorphism() {
        let a = CohomologyClass {
            trivial: false,
            norm: 1.0,
        };
        let b = CohomologyClass {
            trivial: false,
            norm: 1.0,
        };
        let c = CohomologyClass {
            trivial: true,
            norm: 0.0,
        };
        assert!(a.is_isomorphic_to(&b));
        assert!(!a.is_isomorphic_to(&c));
    }

    #[test]
    fn test_global_section_space_contractible() {
        let space = GlobalSectionSpace::mock_constructor_task(true, false);
        assert!(space.is_contractible);
        assert!(!space.is_empty);
        match space.obstruction_data() {
            ObstructionData::None => {} // correct
            other => panic!(
                "Expected None obstruction for contractible space, got: {:?}",
                other
            ),
        }
    }

    #[test]
    fn test_global_section_space_empty() {
        let space = GlobalSectionSpace::mock_constructor_task(false, true);
        match space.obstruction_data() {
            ObstructionData::Empty => {} // correct
            other => panic!("Expected Empty obstruction, got: {:?}", other),
        }
    }

    #[test]
    fn test_global_section_space_degenerate() {
        let space = GlobalSectionSpace::mock_constructor_task(false, false);
        match space.obstruction_data() {
            ObstructionData::Degenerate { complexity, .. } => {
                assert!(
                    complexity >= 1.0,
                    "Degenerate should have baseline complexity"
                );
            }
            other => panic!("Expected Degenerate obstruction, got: {:?}", other),
        }
    }

    #[test]
    fn test_homotopy_hypothesis_verifier() {
        let verifier = HomotopyHypothesisVerifier {
            poset: Poset,
            sign_sheaf: SignSheaf,
        };
        let report = verifier.full_verification(3);
        assert_eq!(report.results.len(), 3);
        // All levels should verify (mock implementation ensures H^n = pi_n)
        assert!(report.hypothesis_verified);
        assert!(report.complete_invariant.is_some());
    }

    #[test]
    fn test_single_level_verification() {
        let verifier = HomotopyHypothesisVerifier {
            poset: Poset,
            sign_sheaf: SignSheaf,
        };
        let result = verifier.verify_cohomology_homotopy_equivalence(1);
        assert_eq!(result.level, 1);
        assert!(result.isomorphism_holds);
        assert!(result.witness.is_some());
    }

    #[test]
    fn test_infinity_topos_sheafification() {
        let site = Site;
        let topos = InfinityTopos::sheaves(&site);
        assert!(topos.is_hypercomplete);

        let presheaf = InfinitySheaf;
        let sheafified = topos.hypersheafify(&presheaf);
        // Mock: sheafification of a sheaf returns equivalent
        let _ = sheafified;
    }

    #[test]
    fn test_lazy_cache() {
        let cache = LazyCache::<String, i32>::new();
        let v1 = cache.get_or_compute("key".to_string(), || 42);
        assert_eq!(v1, 42);
        // Second call should return cached value, not recompute
        let v2 = cache.get_or_compute("key".to_string(), || 99);
        assert_eq!(v2, 42, "LazyCache should return cached value");
    }
}
