//! L407 — Unity of Science Judge
//!
//! **Operator:** Tests if inter-field reduction preserves explanatory power.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct UnityProfile {
    /// Explanations in the higher-level field.
    pub higher_explanations: usize,
    /// Explanations preserved after reduction.
    pub preserved_after_reduction: usize,
    /// New explanations gained from reduction.
    pub new_explanations: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UnityVerdict {
    pub preservation_ratio: f64,
    pub net_gain: i64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_unity(profile: &UnityProfile) -> UnityVerdict {
    let total = profile.higher_explanations.max(1);
    let preservation = profile.preserved_after_reduction as f64 / total as f64;
    let net_gain = profile.new_explanations as i64
        - (profile.higher_explanations as i64 - profile.preserved_after_reduction as i64);

    let verdict = if preservation >= 0.9 && net_gain >= 0 {
        GovernanceVerdict::Pass
    } else if preservation >= 0.7 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    UnityVerdict {
        preservation_ratio: preservation,
        net_gain,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_successful_reduction() {
        let p = UnityProfile {
            higher_explanations: 20,
            preserved_after_reduction: 19,
            new_explanations: 5,
        };
        assert_eq!(judge_unity(&p).verdict, GovernanceVerdict::Pass);
    }
}
