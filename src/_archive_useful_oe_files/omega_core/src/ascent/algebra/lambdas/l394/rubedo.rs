//! L394 — Rubedo (Synthesis) Judge
//!
//! **Operator:** Composes purified lambdas into irreducible wholes.
//!
//! The final alchemical stage: rubedo = reddening. The purified essences
//! are re-combined into a higher unity. This tests whether the
//! composition is genuinely irreducible (not just concatenation).

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct RubedoProfile {
    /// Number of purified components.
    pub component_count: usize,
    /// Is the composite genuinely irreducible? (not decomposable back)
    pub is_irreducible: bool,
    /// Interaction strength between components ∈ [0, 1].
    pub interaction_strength: f64,
    /// Novelty: does the composite have properties not in any component?
    pub novelty: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RubedoVerdict {
    pub synthesis_quality: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_rubedo(profile: &RubedoProfile) -> RubedoVerdict {
    let quality = if profile.is_irreducible {
        profile.interaction_strength * 0.5 + profile.novelty * 0.5
    } else {
        0.0 // Not a true synthesis
    };

    let verdict = if quality >= 0.7 {
        GovernanceVerdict::Pass
    } else if quality >= 0.3 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    RubedoVerdict {
        synthesis_quality: quality,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_true_synthesis() {
        let p = RubedoProfile {
            component_count: 3,
            is_irreducible: true,
            interaction_strength: 0.9,
            novelty: 0.8,
        };
        assert_eq!(judge_rubedo(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_mere_concatenation() {
        let p = RubedoProfile {
            component_count: 3,
            is_irreducible: false,
            interaction_strength: 0.0,
            novelty: 0.0,
        };
        assert_eq!(judge_rubedo(&p).verdict, GovernanceVerdict::Halt);
    }
}
