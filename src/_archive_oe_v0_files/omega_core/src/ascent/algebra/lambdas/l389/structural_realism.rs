//! L389 — Structural Realism Judge
//!
//! **Operator:** Tests if only structural relations (not intrinsic natures)
//! are preserved across theory change.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct StructuralProfile {
    /// Total assertions.
    pub total_assertions: usize,
    /// Structural (relational) assertions preserved.
    pub structural_preserved: usize,
    /// Intrinsic (non-relational) assertions preserved.
    pub intrinsic_preserved: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StructuralVerdict {
    pub structural_ratio: f64,
    pub intrinsic_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_structural_realism(profile: &StructuralProfile) -> StructuralVerdict {
    let total = profile.total_assertions.max(1);
    let sr = profile.structural_preserved as f64 / total as f64;
    let ir = profile.intrinsic_preserved as f64 / total as f64;

    let verdict = if sr >= 0.9 && ir <= 0.2 {
        GovernanceVerdict::Pass
    } else if sr >= 0.7 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    StructuralVerdict {
        structural_ratio: sr,
        intrinsic_ratio: ir,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_structurally_stable() {
        let p = StructuralProfile {
            total_assertions: 100,
            structural_preserved: 95,
            intrinsic_preserved: 10,
        };
        assert_eq!(
            judge_structural_realism(&p).verdict,
            GovernanceVerdict::Pass
        );
    }
}
