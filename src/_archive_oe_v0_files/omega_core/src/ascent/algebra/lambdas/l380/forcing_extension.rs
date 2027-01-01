//! L380 — Forcing Extension Judge
//!
//! **Operator:** Tests if a lambda's properties survive generic extensions.
//!
//! Cohen forcing builds new models V[G] ⊇ V. Properties that are "absolute"
//! (Σ₁ formulas) survive. Non-absolute properties may change. This judge
//! tests absoluteness.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ForcingProfile {
    /// Total properties of the lambda.
    pub total_properties: usize,
    /// Number of absolute (Δ₁) properties — immune to forcing.
    pub absolute_properties: usize,
    /// Number of properties that could change in V[G].
    pub forceable_properties: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ForcingVerdict {
    pub absoluteness_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_forcing(profile: &ForcingProfile) -> ForcingVerdict {
    let total = profile.total_properties.max(1);
    let ratio = profile.absolute_properties as f64 / total as f64;

    let verdict = if ratio >= 0.9 {
        GovernanceVerdict::Pass
    } else if ratio >= 0.6 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    ForcingVerdict {
        absoluteness_ratio: ratio,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_all_absolute() {
        let p = ForcingProfile {
            total_properties: 10,
            absolute_properties: 10,
            forceable_properties: 0,
        };
        assert_eq!(judge_forcing(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_mostly_forceable() {
        let p = ForcingProfile {
            total_properties: 10,
            absolute_properties: 2,
            forceable_properties: 8,
        };
        assert_eq!(judge_forcing(&p).verdict, GovernanceVerdict::Halt);
    }
}
