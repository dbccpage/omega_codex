//! L373 — Uncomputability Detector Judge
//!
//! **Operator:** Tests if a lambda's specification sits above Σ⁰₁ in the
//! arithmetic hierarchy.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ComputabilityProfile {
    /// Position in arithmetic hierarchy: 0 = computable, 1 = Σ⁰₁, 2 = Π⁰₁, etc.
    pub hierarchy_level: usize,
    /// Does the spec involve unbounded quantifiers?
    pub unbounded_quantifiers: usize,
    /// Does it reduce to the halting problem?
    pub halting_reducible: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ComputabilityVerdict {
    pub hierarchy_level: usize,
    pub is_computable: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_computability(profile: &ComputabilityProfile) -> ComputabilityVerdict {
    let is_computable = profile.hierarchy_level == 0 && !profile.halting_reducible;

    let verdict = if is_computable {
        GovernanceVerdict::Pass
    } else if profile.hierarchy_level <= 1 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    ComputabilityVerdict {
        hierarchy_level: profile.hierarchy_level,
        is_computable,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_computable() {
        let p = ComputabilityProfile {
            hierarchy_level: 0,
            unbounded_quantifiers: 0,
            halting_reducible: false,
        };
        assert_eq!(judge_computability(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_uncomputable() {
        let p = ComputabilityProfile {
            hierarchy_level: 2,
            unbounded_quantifiers: 3,
            halting_reducible: true,
        };
        assert_eq!(judge_computability(&p).verdict, GovernanceVerdict::Halt);
    }
}
