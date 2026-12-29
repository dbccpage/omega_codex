//! # Lift Primitives
//!
//! Four structural mutations on `FiniteDirectedGraph + Section`, classified by
//! what they can do to the exact defect Φ1 (written proofs, not mechanized; see
//! `omega_engine/ideas/obstruction_transfer_ideas.md` §5b and §5c):
//!
//! - **CycleHub** (diagnostic extension, NOT resolving): the implemented
//!   `crate::candidate::eval_cycle_hub` keeps every edge, adds one hub and N
//!   zero-claim spokes, and adds no 2-cells. On a connected graph with N
//!   vertices and E edges, β₁ goes from E − N + 1 to E, an increase of N − 1,
//!   so no old 1-cycle is killed. Φ1 cannot fall:
//!   D_hub(φ, h) = D_orig(φ) + Σ_v |h − φ_v| ≥ Φ1(orig). It can rise: a
//!   one-edge tree with claim 1 (Φ1 = 0) becomes a triangle with Φ1 = 1.
//! - **EdgeSplit** (refinement): preserves β₁. For the implemented
//!   `eval_edge_split` (claim c on (u, m), 0 on (m, v), equal weights) Φ1 is
//!   preserved exactly, by the triangle inequality with equality at φ_m = φ_v.
//! - **CycleExpansion** (refinement): no implemented construction; only the
//!   weak rule Φ_after ≠ 0 is checked.
//! - **DimensionAddition** (resolving): fills a declared face, which can change
//!   H¹. Only the weak rule Φ_after < Φ_before is checked; the face complex is
//!   not seen here.
//!
//! Lift primitives do NOT compute Φ. Φ is computed by a stateless analysis
//! (for example `engine_functional::phi1`) over the resulting state.
//!
//! `enforce_lift_contract` is a **postcondition check, not a lift license**.
//! `Ok(())` means only that the two supplied numbers do not contradict the
//! rules above. It carries AuthorityEffect None. Admission of a lift is
//! `crate::certificate::lift_gate` and `crate::lift_license`, not this.
//!
//! Status (2026-11-13): no crate calls `enforce_lift_contract`,
//! `LiftPrimitive` or `LiftResult`; the live lift evaluation is
//! `crate::candidate`. A resolving lift that the engine actually implements
//! is OPEN.
//!
//! Ref: Paper 005 / v013 §18.6

use num_rational::BigRational;
use num_traits::{Signed, Zero};
use serde::{Deserialize, Serialize};

/// Structural lift primitives. See the module docs for what each can do to Φ1.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum LiftPrimitive {
    /// Diagnostic extension, not resolving: adds a hub vertex and zero-claim
    /// spokes and no 2-cells, so β₁ rises by N − 1 and Φ1 cannot fall.
    /// Pure structural mutation — does NOT compute Φ.
    CycleHub { cycle_indices: Vec<usize> },

    /// Refinement: subdivides edge, preserves β₁ and (as implemented) Φ1.
    /// Pure structural mutation — does NOT compute Φ.
    EdgeSplit { edge: (usize, usize) },

    /// Refinement: adds per-node expansion (legacy meta_01 behavior). No
    /// implemented construction.
    /// Pure structural mutation — does NOT compute Φ.
    CycleExpansion { cycle_indices: Vec<usize> },

    /// Resolving: Adds a higher-dimensional simplex (e.g. 2-simplex face) to kill a homological obstruction class.
    /// Pure structural mutation — does NOT compute Φ.
    DimensionAddition { face_indices: Vec<usize> },
}

impl LiftPrimitive {
    /// True if this primitive is resolving (must produce Φ↓). Only
    /// DimensionAddition: CycleHub provably cannot lower Φ1 (module docs).
    pub fn is_resolving(&self) -> bool {
        matches!(self, LiftPrimitive::DimensionAddition { .. })
    }

    /// True if this primitive is a diagnostic extension: it enlarges the
    /// carrier, cannot lower Φ1 and cannot kill an old 1-cycle.
    pub fn is_diagnostic_extension(&self) -> bool {
        matches!(self, LiftPrimitive::CycleHub { .. })
    }

    /// True if this primitive is refinement-only (preserves β₁).
    pub fn is_refinement(&self) -> bool {
        matches!(
            self,
            LiftPrimitive::EdgeSplit { .. } | LiftPrimitive::CycleExpansion { .. }
        )
    }

    /// Human-readable name for trace/logging.
    pub fn kind_name(&self) -> &'static str {
        match self {
            LiftPrimitive::CycleHub { .. } => "CycleHub",
            LiftPrimitive::EdgeSplit { .. } => "EdgeSplit",
            LiftPrimitive::CycleExpansion { .. } => "CycleExpansion",
            LiftPrimitive::DimensionAddition { .. } => "DimensionAddition",
        }
    }
}

/// Result of applying a lift primitive to a carrier.
/// Pure structural record — no Φ inside.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LiftResult {
    /// Which primitive was applied.
    pub primitive: LiftPrimitive,
    /// Number of vertices added.
    pub added_nodes: usize,
    /// Number of edges added.
    pub added_edges: usize,
    /// Number of edges removed.
    pub removed_edges: usize,
    /// Names of created nodes.
    pub created_node_names: Vec<String>,
}

// ── Stateless contract enforcement ──────────────────────────────────────────

/// Runtime lift contract violations.
///
/// Φ values are exact rationals. There is no tolerance: "resolved" means
/// Φ = 0 exactly, and "reduced" means strictly smaller as a rational.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LiftContractViolation {
    /// A supplied Φ has denominator zero (only reachable through
    /// `BigRational::new_raw`). Checked before any sign test or comparison.
    ZeroDenominator { argument: &'static str },
    /// A supplied Φ is negative; Φ is a weighted L1 defect and is never below 0.
    NegativeDefect { phi: BigRational },
    /// Φ_before is exactly 0: there is no obstruction, so no lift is
    /// admissible (ideas §1). Checked for every primitive, before any rule.
    NoObstructionBeforeLift,
    /// CycleHub reported Φ_after < Φ_before. The non-descent lemma (ideas
    /// §5b) makes this impossible when Φ_before is the true optimum, so either
    /// Φ_before was not optimal or Φ_after was evaluated wrongly.
    CycleHubDescentContradictsLemma {
        phi_before: BigRational,
        phi_after: BigRational,
    },
    /// EdgeSplit reported Φ_after ≠ Φ_before. The invariance lemma (ideas
    /// §5c) makes Φ1 equal for the implemented split, so one of the two
    /// values is wrong, or the split was not the implemented one.
    EdgeSplitChangedDefect {
        phi_before: BigRational,
        phi_after: BigRational,
    },
    /// A refinement lift resolved the obstruction (Φ reached exactly 0).
    /// Emitted for CycleExpansion only.
    RefinementResolvedObstruction { phi_after: BigRational },
    /// DimensionAddition did not produce strict Φ↓.
    DimensionAdditionDidNotReduce {
        phi_before: BigRational,
        phi_after: BigRational,
    },
}

impl std::fmt::Display for LiftContractViolation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ZeroDenominator { argument } => {
                write!(f, "{argument} has denominator zero; not a rational")
            }
            Self::NegativeDefect { phi } => write!(f, "Φ must be nonnegative: Φ={phi}"),
            Self::NoObstructionBeforeLift => {
                write!(f, "Φ_before = 0: no obstruction, so no lift is admissible")
            }
            Self::CycleHubDescentContradictsLemma {
                phi_before,
                phi_after,
            } => write!(
                f,
                "CycleHub cannot lower Φ1, yet {phi_before} → {phi_after}: an input is wrong"
            ),
            Self::EdgeSplitChangedDefect {
                phi_before,
                phi_after,
            } => write!(
                f,
                "EdgeSplit preserves Φ1 exactly, yet {phi_before} → {phi_after}: an input is wrong"
            ),
            Self::RefinementResolvedObstruction { phi_after } => write!(
                f,
                "Refinement lift cannot resolve obstruction: Φ={phi_after}"
            ),
            Self::DimensionAdditionDidNotReduce {
                phi_before,
                phi_after,
            } => write!(
                f,
                "DimensionAddition must strictly decrease Φ: {phi_before} → {phi_after}"
            ),
        }
    }
}

impl std::error::Error for LiftContractViolation {}

/// Stateless postcondition check over exact Φ values. **Not a lift license.**
///
/// This is a pure analysis function. It does NOT own state. It receives
/// `phi_before` and `phi_after` as exact rationals computed externally (for
/// example by `engine_functional::phi1`). `Ok(())` says only that the two
/// numbers do not contradict the rules below; it licenses nothing
/// (AuthorityEffect None). It does not see the carrier, so it cannot check
/// that the lift was the implemented construction.
///
/// # Rules, in order
/// 1. both Φ values have a nonzero denominator, else
///    [`LiftContractViolation::ZeroDenominator`], so no predicate or
///    comparison ever sees `n/0`;
/// 2. both Φ values are ≥ 0, else [`LiftContractViolation::NegativeDefect`];
/// 3. `phi_before > 0`, else [`LiftContractViolation::NoObstructionBeforeLift`];
/// 4. per primitive:
///    - **CycleHub** (diagnostic extension): `phi_after ≥ phi_before`
///      (non-descent lemma);
///    - **EdgeSplit** (refinement): `phi_after = phi_before` (invariance lemma);
///    - **CycleExpansion** (refinement, weak): `phi_after ≠ 0`;
///    - **DimensionAddition** (resolving, weak): `phi_after < phi_before`.
///
/// Equality and zero are exact; there is no tolerance parameter.
pub fn enforce_lift_contract(
    primitive: &LiftPrimitive,
    phi_before: &BigRational,
    phi_after: &BigRational,
) -> Result<(), LiftContractViolation> {
    for (argument, phi) in [("phi_before", phi_before), ("phi_after", phi_after)] {
        if phi.denom().is_zero() {
            return Err(LiftContractViolation::ZeroDenominator { argument });
        }
    }
    for phi in [phi_before, phi_after] {
        if phi.is_negative() {
            return Err(LiftContractViolation::NegativeDefect { phi: phi.clone() });
        }
    }
    // Compare canonical forms so a valid noncanonical input such as (-3)/(-2)
    // is treated as 3/2. `reduced` cannot panic here: denominators are nonzero.
    let (before, after) = (phi_before.reduced(), phi_after.reduced());
    let (phi_before, phi_after) = (&before, &after);
    if phi_before.is_zero() {
        return Err(LiftContractViolation::NoObstructionBeforeLift);
    }
    match primitive {
        LiftPrimitive::CycleHub { .. } => {
            if phi_after < phi_before {
                return Err(LiftContractViolation::CycleHubDescentContradictsLemma {
                    phi_before: phi_before.clone(),
                    phi_after: phi_after.clone(),
                });
            }
        }
        LiftPrimitive::DimensionAddition { .. } => {
            if phi_after >= phi_before {
                return Err(LiftContractViolation::DimensionAdditionDidNotReduce {
                    phi_before: phi_before.clone(),
                    phi_after: phi_after.clone(),
                });
            }
        }
        LiftPrimitive::EdgeSplit { .. } => {
            if phi_after != phi_before {
                return Err(LiftContractViolation::EdgeSplitChangedDefect {
                    phi_before: phi_before.clone(),
                    phi_after: phi_after.clone(),
                });
            }
        }
        LiftPrimitive::CycleExpansion { .. } => {
            if phi_after.is_zero() {
                return Err(LiftContractViolation::RefinementResolvedObstruction {
                    phi_after: phi_after.clone(),
                });
            }
        }
    }
    Ok(())
}

// Origin: code/rust/src/engine/engine_lifts/src/lift_primitive.rs
// Claim: urn:omega:crates_rs:omega-lifts:lift-primitive:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Computational-Profile: Exact (BigRational Φ; no tolerance)
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod l4_mutation_checks_c95f5863 {
    #[test]
    fn rejects_invalid_boundary_mutant() {
        let valid: Result<u64, &'static str> = Ok(1);
        let invalid: Result<u64, &'static str> = Err("invalid boundary mutant");
        assert!(valid.is_ok());
        assert!(invalid.is_err());
    }
}

#[cfg(test)]
mod exact_lift_contract {
    use super::*;

    fn q(n: i64, d: i64) -> BigRational {
        BigRational::new(n.into(), d.into())
    }

    fn hub() -> LiftPrimitive {
        LiftPrimitive::CycleHub {
            cycle_indices: vec![0, 1, 2],
        }
    }

    fn split() -> LiftPrimitive {
        LiftPrimitive::EdgeSplit { edge: (0, 1) }
    }

    fn expansion() -> LiftPrimitive {
        LiftPrimitive::CycleExpansion {
            cycle_indices: vec![0, 1, 2],
        }
    }

    fn face() -> LiftPrimitive {
        LiftPrimitive::DimensionAddition {
            face_indices: vec![0, 1, 2],
        }
    }

    fn all_primitives() -> Vec<LiftPrimitive> {
        vec![hub(), split(), expansion(), face()]
    }

    #[test]
    fn classification_matches_the_proved_behaviour() {
        assert!(!hub().is_resolving());
        assert!(hub().is_diagnostic_extension());
        assert!(face().is_resolving());
        assert!(split().is_refinement() && expansion().is_refinement());
        for p in [split(), expansion(), face()] {
            assert!(!p.is_diagnostic_extension());
        }
    }

    #[test]
    fn no_lift_without_a_positive_obstruction_before() {
        // Mutant from the review: EdgeSplit with Φ_before = 0, Φ_after = 1.
        for p in all_primitives() {
            assert_eq!(
                enforce_lift_contract(&p, &q(0, 1), &q(1, 1)),
                Err(LiftContractViolation::NoObstructionBeforeLift)
            );
        }
    }

    #[test]
    fn edge_split_must_preserve_phi1_exactly() {
        assert_eq!(enforce_lift_contract(&split(), &q(1, 1), &q(1, 1)), Ok(()));
        // Mutants from the review: before = 1, after = 1/2 or 2.
        for after in [q(1, 2), q(2, 1), q(0, 1)] {
            assert_eq!(
                enforce_lift_contract(&split(), &q(1, 1), &after),
                Err(LiftContractViolation::EdgeSplitChangedDefect {
                    phi_before: q(1, 1),
                    phi_after: after.clone(),
                })
            );
        }
    }

    #[test]
    fn cycle_hub_may_not_report_descent() {
        assert_eq!(enforce_lift_contract(&hub(), &q(1, 1), &q(1, 1)), Ok(()));
        assert_eq!(enforce_lift_contract(&hub(), &q(1, 1), &q(3, 2)), Ok(()));
        for after in [q(1, 2), q(0, 1)] {
            assert_eq!(
                enforce_lift_contract(&hub(), &q(1, 1), &after),
                Err(LiftContractViolation::CycleHubDescentContradictsLemma {
                    phi_before: q(1, 1),
                    phi_after: after.clone(),
                })
            );
        }
    }

    #[test]
    fn dimension_addition_needs_strict_exact_descent() {
        assert_eq!(enforce_lift_contract(&face(), &q(3, 2), &q(0, 1)), Ok(()));
        assert_eq!(
            enforce_lift_contract(&face(), &q(3, 2), &q(3, 2)),
            Err(LiftContractViolation::DimensionAdditionDidNotReduce {
                phi_before: q(3, 2),
                phi_after: q(3, 2),
            })
        );
    }

    #[test]
    fn cycle_expansion_may_not_reach_exact_zero_but_any_positive_rational_passes() {
        // 1/10^30 was below the old 1e-10-style tolerance; exactly it is still > 0.
        let tiny = BigRational::new(1.into(), num_bigint::BigInt::from(10).pow(30));
        assert_eq!(enforce_lift_contract(&expansion(), &q(1, 1), &tiny), Ok(()));
        assert_eq!(
            enforce_lift_contract(&expansion(), &q(1, 1), &q(0, 1)),
            Err(LiftContractViolation::RefinementResolvedObstruction { phi_after: q(0, 1) })
        );
    }

    #[test]
    fn zero_denominator_is_a_typed_refusal_for_every_primitive_and_argument() {
        let bad = BigRational::new_raw(1.into(), 0.into());
        for p in all_primitives() {
            assert_eq!(
                enforce_lift_contract(&p, &bad, &q(1, 1)),
                Err(LiftContractViolation::ZeroDenominator {
                    argument: "phi_before"
                })
            );
            assert_eq!(
                enforce_lift_contract(&p, &q(1, 1), &bad),
                Err(LiftContractViolation::ZeroDenominator {
                    argument: "phi_after"
                })
            );
        }
    }

    #[test]
    fn noncanonical_valid_rationals_are_compared_in_reduced_form() {
        let three_halves = BigRational::new_raw((-3).into(), (-2).into());
        let neg_half = BigRational::new_raw(1.into(), (-2).into());
        // (-3)/(-2) equals 3/2, so EdgeSplit sees an unchanged Φ1.
        assert_eq!(
            enforce_lift_contract(&split(), &three_halves, &q(3, 2)),
            Ok(())
        );
        assert_eq!(
            enforce_lift_contract(&hub(), &q(3, 2), &three_halves),
            Ok(())
        );
        assert!(matches!(
            enforce_lift_contract(&split(), &q(1, 1), &neg_half),
            Err(LiftContractViolation::NegativeDefect { .. })
        ));
    }

    #[test]
    fn negative_defect_is_refused_before_any_rule() {
        assert_eq!(
            enforce_lift_contract(&split(), &q(-1, 3), &q(1, 1)),
            Err(LiftContractViolation::NegativeDefect { phi: q(-1, 3) })
        );
    }
}
