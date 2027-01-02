//! --- yaml
//! title: topos
//! file_name: obstruction.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l079/obstruction.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 8ffd513bf6cd2a9854c3069ff24aad7d3f00f6512d73ba119551a8e8eb5166f9
//! version: 1
//! ---

//! # Topos Constraints — Topological Obstructions for the Sieve
//!
//! This module replaces boolean constraints ("True/False") with
//! homological and cohomological obstructions ("Is the bundle trivial?").
//! It enforces Rule 2 of the FSP Protocol: "Enforce Topos over Boolean".
//!
//! To solve the Fermion Sign Problem, `AntiMorphism` cannot just forbid "words".
//! It must forbid "topological shapes" of reasoning that are known dead ends.

use serde::{Deserialize, Serialize};

use super::topos_quantum::Context;
use crate::ascent::lambdas::l096::heyting::HeytingValue;

/// Topological obstructions that prevent standard perturbative expansions or Monte Carlo sampling.
///
/// These are typed obstructions, not heuristics.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum CohomologicalObstruction {
    /// Forbid assuming a trivial phase (Berry Phase != 0).
    /// Prevents the system from "smoothing out" a geometric phase that is physically real.
    NonTrivialHolonomy,

    /// Forbid assuming the manifold is simply connected.
    /// Used when the sign problem arises from winding numbers or topological defects.
    FundamentalGroupNontrivial,

    /// Forbid vanishing Chern classes (force topological protection).
    /// If Chern number != 0, the system cannot have a localized Wannier basis.
    NonZeroChernClass(u8),

    /// Explicitly forbid standard "sign smoothing" (reclaiming the sign problem).
    /// Forces the system to confront the complex action directly.
    SignSmoothingForbidden,

    /// Forbid the assumption of a perturbative vacuum.
    /// (Adversarial against "start with free theory and perturb" when the vacuum is degenerate).
    NonPerturbativeVacuum,

    /// Require a Z2 anomaly check.
    /// (e.g. topological insulators)
    Z2AnomalyPresent,

    /// Custom obstruction (for domain-specific forbidden topologies).
    Custom(String),

    /// Floer homology wall-crossing violation.
    /// Prevents assumptions about smooth continuation across walls of marginal stability.
    FloerWallCrossingViolation,

    /// Non-trivial Stiefel-Whitney class w_n.
    /// Obstructs orientability (w_1), spin structure (w_2), string structure (w_3), etc.
    NonTrivialStiefelWhitney(u8),

    /// Higher gerbe obstruction at cohomological degree n.
    /// H^2 for gerbes, H^3 for 2-gerbes, etc.
    HigherGerbeObstruction(u8),

    /// Fragile topology — topological invariant that can be removed by adding trivial bands.
    /// Prevents treating fragile topology as stable/robust.
    FragileTopology,
}

/// Affine Logic Resource Cost.
///
/// Implementation of Rule 4: "Burn your resources (Affine Logic)".
/// Standard derivations are cheap. Novel morphisms are expensive.
/// The system has a finite "Epistemic Fuel" budget per round.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AffineResourceCost {
    /// Base computation cycles (abstract unit).
    pub computation_cycles: u32,

    /// Cohomological complexity penalty.
    /// Higher complexity = more expensive to verify = less likely to be attempted lightly.
    pub cohomological_complexity: u32,

    /// "Don't just repeat the textbook".
    /// Each standard derivation step burns this fuel.
    pub standard_derivations_burned: u32,
}

impl Default for AffineResourceCost {
    fn default() -> Self {
        Self {
            computation_cycles: 10,
            cohomological_complexity: 1,
            standard_derivations_burned: 0,
        }
    }
}

/// Helper to calculate cost of an obstruction.
impl CohomologicalObstruction {
    /// Scalar complexity (context-free). Retained for backward compatibility.
    /// Prefer `complexity_in_context` for topos-valued (Heyting) evaluation.
    pub fn complexity_score(&self) -> u32 {
        match self {
            Self::NonTrivialHolonomy => 5,
            Self::FundamentalGroupNontrivial => 8,
            Self::NonZeroChernClass(n) => 10 + (*n as u32),
            Self::SignSmoothingForbidden => 3,
            Self::NonPerturbativeVacuum => 7,
            Self::Z2AnomalyPresent => 6,
            Self::Custom(_) => 5, // Default complexity for custom obstructions
            Self::FloerWallCrossingViolation => 9,
            Self::NonTrivialStiefelWhitney(n) => 4 + (*n as u32),
            Self::HigherGerbeObstruction(n) => 8 + (*n as u32),
            Self::FragileTopology => 4,
        }
    }

    /// Heyting-valued complexity in a given context (Topos over Boolean).
    ///
    /// Evaluates whether this obstruction applies in the given context based on
    /// the observable set. Returns:
    /// - `Top`: Obstruction fully applies (all relevant observables present)
    /// - `Bot`: Obstruction does not apply (no relevant observables)
    /// - `Many`: Partial application (some relevant observables present)
    ///
    /// Context-dependent rules:
    /// - `NonTrivialHolonomy`: Requires observables >= 2 (needs loop structure)
    /// - `FundamentalGroupNontrivial`: Requires observables >= 3 (needs non-trivial topology)
    /// - `NonZeroChernClass(n)`: Requires observables >= n+2 (Chern class complexity)
    /// - `Z2AnomalyPresent`: Requires observables >= 2 (needs Z2 symmetry check)
    /// - Others: Always `Top` (conservative default)
    pub fn complexity_in_context(&self, ctx: &Context) -> HeytingValue {
        let n_obs = ctx.observables.len();

        match self {
            Self::NonTrivialHolonomy => {
                // Holonomy requires at least 2 observables to form a loop
                if n_obs >= 2 {
                    HeytingValue::Top
                } else {
                    HeytingValue::Bot
                }
            }
            Self::FundamentalGroupNontrivial => {
                // Non-trivial fundamental group requires richer structure
                if n_obs >= 3 {
                    HeytingValue::Top
                } else if n_obs >= 1 {
                    HeytingValue::Many // Partial: might have winding but can't verify
                } else {
                    HeytingValue::Bot
                }
            }
            Self::NonZeroChernClass(n) => {
                // Chern class n requires at least n+2 observables
                let required = (*n as usize) + 2;
                if n_obs >= required {
                    HeytingValue::Top
                } else if n_obs >= 2 {
                    HeytingValue::Many // Partial: some topological structure
                } else {
                    HeytingValue::Bot
                }
            }
            Self::Z2AnomalyPresent => {
                // Z2 anomaly requires at least 2 observables for symmetry check
                if n_obs >= 2 {
                    HeytingValue::Top
                } else {
                    HeytingValue::Bot
                }
            }
            // Conservative default: always apply
            Self::SignSmoothingForbidden | Self::NonPerturbativeVacuum | Self::Custom(_) => {
                HeytingValue::Top
            }
            Self::FloerWallCrossingViolation => {
                // Wall-crossing requires at least 3 observables to identify chambers
                if n_obs >= 3 {
                    HeytingValue::Top
                } else if n_obs >= 1 {
                    HeytingValue::Many
                } else {
                    HeytingValue::Bot
                }
            }
            Self::NonTrivialStiefelWhitney(n) => {
                // Stiefel-Whitney w_n requires n+1 observables
                let required = (*n as usize) + 1;
                if n_obs >= required {
                    HeytingValue::Top
                } else if n_obs >= 1 {
                    HeytingValue::Many
                } else {
                    HeytingValue::Bot
                }
            }
            Self::HigherGerbeObstruction(n) => {
                // Higher gerbe H^(n+1) requires n+2 observables
                let required = (*n as usize) + 2;
                if n_obs >= required {
                    HeytingValue::Top
                } else if n_obs >= 2 {
                    HeytingValue::Many
                } else {
                    HeytingValue::Bot
                }
            }
            Self::FragileTopology => {
                // Fragile topology can be detected with 2+ observables
                if n_obs >= 2 {
                    HeytingValue::Top
                } else {
                    HeytingValue::Bot
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l079::topos_quantum::Context;

    // ---- CohomologicalObstruction ----

    #[test]
    fn test_obstruction_variants_are_distinct() {
        let obstructions = vec![
            CohomologicalObstruction::NonTrivialHolonomy,
            CohomologicalObstruction::FundamentalGroupNontrivial,
            CohomologicalObstruction::NonZeroChernClass(1),
            CohomologicalObstruction::NonZeroChernClass(2),
            CohomologicalObstruction::SignSmoothingForbidden,
            CohomologicalObstruction::NonPerturbativeVacuum,
            CohomologicalObstruction::Z2AnomalyPresent,
        ];
        // All pairwise distinct
        {
            let mut __iter = (0..obstructions.len()).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = ((i + 1)..obstructions.len()).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    assert_ne!(obstructions[i], obstructions[j]);
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_complexity_scores_are_positive() {
        let obstructions = vec![
            CohomologicalObstruction::NonTrivialHolonomy,
            CohomologicalObstruction::FundamentalGroupNontrivial,
            CohomologicalObstruction::NonZeroChernClass(0),
            CohomologicalObstruction::NonZeroChernClass(3),
            CohomologicalObstruction::SignSmoothingForbidden,
            CohomologicalObstruction::NonPerturbativeVacuum,
            CohomologicalObstruction::Z2AnomalyPresent,
        ];
        {
            let mut __iter = (&obstructions).into_iter();
            loop {
                match __iter.next() {
                    Some(obs) => {
                        assert!(obs.complexity_score() > 0, "{:?} has zero complexity", obs);
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_chern_class_complexity_monotonic() {
        // Higher Chern number → higher complexity
        let c1 = CohomologicalObstruction::NonZeroChernClass(1);
        let c5 = CohomologicalObstruction::NonZeroChernClass(5);
        assert!(c5.complexity_score() > c1.complexity_score());
    }

    #[test]
    fn test_complexity_score_exact_values() {
        assert_eq!(
            CohomologicalObstruction::NonTrivialHolonomy.complexity_score(),
            5
        );
        assert_eq!(
            CohomologicalObstruction::FundamentalGroupNontrivial.complexity_score(),
            8
        );
        assert_eq!(
            CohomologicalObstruction::NonZeroChernClass(0).complexity_score(),
            10
        );
        assert_eq!(
            CohomologicalObstruction::NonZeroChernClass(2).complexity_score(),
            12
        );
        assert_eq!(
            CohomologicalObstruction::SignSmoothingForbidden.complexity_score(),
            3
        );
        assert_eq!(
            CohomologicalObstruction::NonPerturbativeVacuum.complexity_score(),
            7
        );
        assert_eq!(
            CohomologicalObstruction::Z2AnomalyPresent.complexity_score(),
            6
        );
    }

    #[test]
    fn test_fundamental_group_dominates_holonomy() {
        // π₁ nontrivial is a stronger obstruction than mere holonomy
        let fg = CohomologicalObstruction::FundamentalGroupNontrivial;
        let hol = CohomologicalObstruction::NonTrivialHolonomy;
        assert!(fg.complexity_score() > hol.complexity_score());
    }

    #[test]
    fn test_complexity_in_context_returns_heyting() {
        let ctx = Context {
            id: 0,
            label: "V0".into(),
            observables: vec![0, 1],
        };
        let obs = CohomologicalObstruction::SignSmoothingForbidden;
        assert_eq!(obs.complexity_in_context(&ctx), HeytingValue::Top);
    }

    #[test]
    fn test_complexity_in_context_holonomy_requires_two_observables() {
        // With 2 observables: Top (holonomy applies)
        let ctx_2 = Context {
            id: 0,
            label: "V0".into(),
            observables: vec![0, 1],
        };
        let obs = CohomologicalObstruction::NonTrivialHolonomy;
        assert_eq!(obs.complexity_in_context(&ctx_2), HeytingValue::Top);

        // With 1 observable: Bot (no loop possible)
        let ctx_1 = Context {
            id: 1,
            label: "V1".into(),
            observables: vec![0],
        };
        assert_eq!(obs.complexity_in_context(&ctx_1), HeytingValue::Bot);
    }

    #[test]
    fn test_complexity_in_context_fundamental_group() {
        let obs = CohomologicalObstruction::FundamentalGroupNontrivial;

        // With 3+ observables: Top
        let ctx_3 = Context {
            id: 0,
            label: "V0".into(),
            observables: vec![0, 1, 2],
        };
        assert_eq!(obs.complexity_in_context(&ctx_3), HeytingValue::Top);

        // With 1-2 observables: Many (partial)
        let ctx_2 = Context {
            id: 1,
            label: "V1".into(),
            observables: vec![0, 1],
        };
        assert_eq!(obs.complexity_in_context(&ctx_2), HeytingValue::Many);

        // With 0 observables: Bot
        let ctx_0 = Context {
            id: 2,
            label: "V2".into(),
            observables: vec![],
        };
        assert_eq!(obs.complexity_in_context(&ctx_0), HeytingValue::Bot);
    }

    #[test]
    fn test_complexity_in_context_chern_class() {
        // Chern class n requires n+2 observables
        let obs_c2 = CohomologicalObstruction::NonZeroChernClass(2);

        // 4 observables for Chern 2: Top
        let ctx_4 = Context {
            id: 0,
            label: "V0".into(),
            observables: vec![0, 1, 2, 3],
        };
        assert_eq!(obs_c2.complexity_in_context(&ctx_4), HeytingValue::Top);

        // 3 observables for Chern 2: Many (partial)
        let ctx_3 = Context {
            id: 1,
            label: "V1".into(),
            observables: vec![0, 1, 2],
        };
        assert_eq!(obs_c2.complexity_in_context(&ctx_3), HeytingValue::Many);

        // 1 observable for Chern 2: Bot
        let ctx_1 = Context {
            id: 2,
            label: "V2".into(),
            observables: vec![0],
        };
        assert_eq!(obs_c2.complexity_in_context(&ctx_1), HeytingValue::Bot);
    }

    #[test]
    fn test_obstruction_serialization_roundtrip() {
        let obs = CohomologicalObstruction::NonZeroChernClass(3);
        let json = serde_json::to_string(&obs).unwrap();
        let deserialized: CohomologicalObstruction = serde_json::from_str(&json).unwrap();
        assert_eq!(obs, deserialized);
    }

    #[test]
    fn test_obstruction_hashable() {
        use std::collections::HashSet;
        let mut set = HashSet::new();
        set.insert(CohomologicalObstruction::NonTrivialHolonomy);
        set.insert(CohomologicalObstruction::NonTrivialHolonomy); // duplicate
        set.insert(CohomologicalObstruction::Z2AnomalyPresent);
        assert_eq!(set.len(), 2);
    }

    // ---- AffineResourceCost ----

    #[test]
    fn test_affine_resource_default() {
        let cost = AffineResourceCost::default();
        assert_eq!(cost.computation_cycles, 10);
        assert_eq!(cost.cohomological_complexity, 1);
        assert_eq!(cost.standard_derivations_burned, 0);
    }

    #[test]
    fn test_affine_resource_serialization_roundtrip() {
        let cost = AffineResourceCost {
            computation_cycles: 42,
            cohomological_complexity: 7,
            standard_derivations_burned: 3,
        };
        let json = serde_json::to_string(&cost).unwrap();
        let deserialized: AffineResourceCost = serde_json::from_str(&json).unwrap();
        assert_eq!(deserialized.computation_cycles, 42);
        assert_eq!(deserialized.cohomological_complexity, 7);
        assert_eq!(deserialized.standard_derivations_burned, 3);
    }

    // ---------------------------------------------------------------
    // AffineResourceCost Accumulation Tests
    // ---------------------------------------------------------------

    #[test]
    fn test_affine_resource_accumulation_manual() {
        // Manual accumulation by adding fields (no Add impl yet)
        let cost1 = AffineResourceCost {
            computation_cycles: 10,
            cohomological_complexity: 2,
            standard_derivations_burned: 1,
        };
        let cost2 = AffineResourceCost {
            computation_cycles: 5,
            cohomological_complexity: 3,
            standard_derivations_burned: 2,
        };

        // Simulate accumulation
        let accumulated = AffineResourceCost {
            computation_cycles: cost1.computation_cycles + cost2.computation_cycles,
            cohomological_complexity: cost1.cohomological_complexity
                + cost2.cohomological_complexity,
            standard_derivations_burned: cost1.standard_derivations_burned
                + cost2.standard_derivations_burned,
        };

        assert_eq!(accumulated.computation_cycles, 15);
        assert_eq!(accumulated.cohomological_complexity, 5);
        assert_eq!(accumulated.standard_derivations_burned, 3);
    }

    #[test]
    fn test_affine_resource_accumulation_from_default() {
        let base = AffineResourceCost::default();
        let additional = AffineResourceCost {
            computation_cycles: 20,
            cohomological_complexity: 5,
            standard_derivations_burned: 2,
        };

        // Default + additional
        let total_cycles = base.computation_cycles + additional.computation_cycles;
        assert_eq!(total_cycles, 30); // 10 (default) + 20
    }

    #[test]
    fn test_affine_resource_zero_accumulation() {
        let zero = AffineResourceCost {
            computation_cycles: 0,
            cohomological_complexity: 0,
            standard_derivations_burned: 0,
        };
        let cost = AffineResourceCost::default();

        // Zero is identity element
        let acc_cycles = zero.computation_cycles + cost.computation_cycles;
        let acc_complexity = zero.cohomological_complexity + cost.cohomological_complexity;
        let acc_burned = zero.standard_derivations_burned + cost.standard_derivations_burned;

        assert_eq!(acc_cycles, 10);
        assert_eq!(acc_complexity, 1);
        assert_eq!(acc_burned, 0);
    }

    // ---------------------------------------------------------------
    // Context-Dependent Complexity Scoring
    // ---------------------------------------------------------------

    #[test]
    fn test_complexity_context_chern_class_parameter() {
        // Chern class complexity scales with the Chern number
        {
            let mut __iter = (0..=10).into_iter();
            loop {
                match __iter.next() {
                    Some(n) => {
                        let obs = CohomologicalObstruction::NonZeroChernClass(n);
                        assert_eq!(obs.complexity_score(), 10 + (n as u32));
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_complexity_ordering_reflects_physical_severity() {
        // Ordering: SignSmoothing < Holonomy < Z2Anomaly < NonPerturbativeVacuum < FundamentalGroup
        let smoothing = CohomologicalObstruction::SignSmoothingForbidden;
        let holonomy = CohomologicalObstruction::NonTrivialHolonomy;
        let z2 = CohomologicalObstruction::Z2AnomalyPresent;
        let vacuum = CohomologicalObstruction::NonPerturbativeVacuum;
        let fg = CohomologicalObstruction::FundamentalGroupNontrivial;

        assert!(smoothing.complexity_score() < holonomy.complexity_score());
        assert!(holonomy.complexity_score() < z2.complexity_score());
        assert!(z2.complexity_score() < vacuum.complexity_score());
        assert!(vacuum.complexity_score() < fg.complexity_score());
    }

    #[test]
    fn test_obstruction_clone_and_debug() {
        let obs = CohomologicalObstruction::NonZeroChernClass(3);
        let cloned = obs.clone();
        assert_eq!(obs, cloned);

        // Debug format should not panic
        let debug_str = format!("{:?}", obs);
        assert!(debug_str.contains("NonZeroChernClass"));
        assert!(debug_str.contains("3"));
    }

    // ---------------------------------------------------------------
    // Topos Builder Pattern Tests (structural verification)
    // ---------------------------------------------------------------

    #[test]
    fn test_obstruction_set_pullback_verification() {
        // A pullback in topos terms: if two obstructions share a common refinement,
        // the intersection should be well-defined.
        use std::collections::HashSet;

        let mut set1: HashSet<CohomologicalObstruction> = HashSet::new();
        set1.insert(CohomologicalObstruction::NonTrivialHolonomy);
        set1.insert(CohomologicalObstruction::SignSmoothingForbidden);

        let mut set2: HashSet<CohomologicalObstruction> = HashSet::new();
        set2.insert(CohomologicalObstruction::SignSmoothingForbidden);
        set2.insert(CohomologicalObstruction::Z2AnomalyPresent);

        // Pullback = intersection
        let pullback: HashSet<_> = set1.intersection(&set2).cloned().collect();
        assert_eq!(pullback.len(), 1);
        assert!(pullback.contains(&CohomologicalObstruction::SignSmoothingForbidden));
    }

    #[test]
    fn test_obstruction_pushout_verification() {
        // Pushout in topos terms: union of obstructions
        use std::collections::HashSet;

        let mut set1: HashSet<CohomologicalObstruction> = HashSet::new();
        set1.insert(CohomologicalObstruction::NonTrivialHolonomy);

        let mut set2: HashSet<CohomologicalObstruction> = HashSet::new();
        set2.insert(CohomologicalObstruction::FundamentalGroupNontrivial);

        // Pushout = union
        let pushout: HashSet<_> = set1.union(&set2).cloned().collect();
        assert_eq!(pushout.len(), 2);
        assert!(pushout.contains(&CohomologicalObstruction::NonTrivialHolonomy));
        assert!(pushout.contains(&CohomologicalObstruction::FundamentalGroupNontrivial));
    }

    #[test]
    fn test_total_complexity_from_obstruction_set() {
        // Total complexity of a constraint set is sum of individual complexities
        let obstructions = vec![
            CohomologicalObstruction::NonTrivialHolonomy,     // 5
            CohomologicalObstruction::SignSmoothingForbidden, // 3
            CohomologicalObstruction::NonZeroChernClass(2),   // 12
        ];

        let total_complexity: u32 = obstructions.iter().map(|o| o.complexity_score()).sum();

        assert_eq!(total_complexity, 5 + 3 + 12);
    }

    // ---------------------------------------------------------------
    // S3: New Topological Obstruction Variant Tests
    // ---------------------------------------------------------------

    #[test]
    fn test_new_obstruction_variants_serialization() {
        let variants = vec![
            CohomologicalObstruction::FloerWallCrossingViolation,
            CohomologicalObstruction::NonTrivialStiefelWhitney(2),
            CohomologicalObstruction::HigherGerbeObstruction(3),
            CohomologicalObstruction::FragileTopology,
        ];
        {
            let mut __iter = (&variants).into_iter();
            loop {
                match __iter.next() {
                    Some(obs) => {
                        let json = serde_json::to_string(obs).unwrap();
                        let restored: CohomologicalObstruction =
                            serde_json::from_str(&json).unwrap();
                        assert_eq!(
                            *obs, restored,
                            "Serialization roundtrip failed for {:?}",
                            obs
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_new_obstruction_complexity_scores() {
        assert_eq!(
            CohomologicalObstruction::FloerWallCrossingViolation.complexity_score(),
            9
        );
        assert_eq!(
            CohomologicalObstruction::NonTrivialStiefelWhitney(1).complexity_score(),
            5 // 4 + 1
        );
        assert_eq!(
            CohomologicalObstruction::NonTrivialStiefelWhitney(2).complexity_score(),
            6 // 4 + 2
        );
        assert_eq!(
            CohomologicalObstruction::HigherGerbeObstruction(0).complexity_score(),
            8 // 8 + 0
        );
        assert_eq!(
            CohomologicalObstruction::HigherGerbeObstruction(2).complexity_score(),
            10 // 8 + 2
        );
        assert_eq!(
            CohomologicalObstruction::FragileTopology.complexity_score(),
            4
        );
    }

    #[test]
    fn test_new_obstruction_context_dependent() {
        let ctx_3 = Context {
            id: 0,
            label: "V0".into(),
            observables: vec![0, 1, 2],
        };
        let ctx_1 = Context {
            id: 1,
            label: "V1".into(),
            observables: vec![0],
        };
        let ctx_0 = Context {
            id: 2,
            label: "V2".into(),
            observables: vec![],
        };

        // FloerWallCrossingViolation: needs 3+ observables
        let floer = CohomologicalObstruction::FloerWallCrossingViolation;
        assert_eq!(floer.complexity_in_context(&ctx_3), HeytingValue::Top);
        assert_eq!(floer.complexity_in_context(&ctx_1), HeytingValue::Many);
        assert_eq!(floer.complexity_in_context(&ctx_0), HeytingValue::Bot);

        // FragileTopology: needs 2+ observables
        let fragile = CohomologicalObstruction::FragileTopology;
        assert_eq!(fragile.complexity_in_context(&ctx_3), HeytingValue::Top);
        assert_eq!(fragile.complexity_in_context(&ctx_1), HeytingValue::Bot);
    }

    #[test]
    fn test_new_obstructions_are_distinct() {
        use std::collections::HashSet;
        let mut set = HashSet::new();
        set.insert(CohomologicalObstruction::FloerWallCrossingViolation);
        set.insert(CohomologicalObstruction::NonTrivialStiefelWhitney(1));
        set.insert(CohomologicalObstruction::NonTrivialStiefelWhitney(2));
        set.insert(CohomologicalObstruction::HigherGerbeObstruction(1));
        set.insert(CohomologicalObstruction::FragileTopology);
        assert_eq!(
            set.len(),
            5,
            "All new obstruction variants should be distinct"
        );
    }
}

pub trait TopologicalObstruction {
    type DomainState;
    fn evaluate_obstruction(&self, state: &Self::DomainState) -> f64;
}
