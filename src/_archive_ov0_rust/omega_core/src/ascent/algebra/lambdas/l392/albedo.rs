//! L392 — Albedo (Purification) Judge
//!
//! **Operator:** Removes all non-essential structure from a dissolved lambda.
//!
//! After nigredo dissolves, albedo purifies: it retains only the essential
//! factors and discards the accidental ones. Mathematically: projection
//! onto the essential summand of the primary decomposition.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct AlbedoProfile {
    /// Total factors from nigredo.
    pub total_factors: usize,
    /// Essential factors retained.
    pub essential_retained: usize,
    /// Accidental factors removed.
    pub accidental_removed: usize,
    /// Residual impurity (should be near 0).
    pub residual_impurity: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AlbedoVerdict {
    pub purity: f64,
    pub retention_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_albedo(profile: &AlbedoProfile) -> AlbedoVerdict {
    let purity = 1.0 - profile.residual_impurity.clamp(0.0, 1.0);
    let retention = if profile.total_factors > 0 {
        profile.essential_retained as f64 / profile.total_factors as f64
    } else {
        1.0
    };

    let verdict = if purity >= 0.95 {
        GovernanceVerdict::Pass
    } else if purity >= 0.8 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    AlbedoVerdict {
        purity,
        retention_ratio: retention,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pure_albedo() {
        let p = AlbedoProfile {
            total_factors: 5,
            essential_retained: 3,
            accidental_removed: 2,
            residual_impurity: 0.01,
        };
        assert_eq!(judge_albedo(&p).verdict, GovernanceVerdict::Pass);
    }
}
