//! L404 — Interdisciplinary Bridge Judge
//!
//! **Operator:** Tests if a lambda legitimately connects two mathematical fields.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct BridgeProfile {
    /// Does the bridge preserve structure from field A?
    pub preserves_a: f64,
    /// Does the bridge preserve structure from field B?
    pub preserves_b: f64,
    /// Is the bridge functorial? (commutes with morphisms)
    pub functorial: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BridgeVerdict {
    pub bridge_quality: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_bridge(profile: &BridgeProfile) -> BridgeVerdict {
    let quality = profile.preserves_a.min(profile.preserves_b) * profile.functorial;

    let verdict = if quality >= 0.8 {
        GovernanceVerdict::Pass
    } else if quality >= 0.5 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    BridgeVerdict {
        bridge_quality: quality,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_strong_bridge() {
        let p = BridgeProfile {
            preserves_a: 0.95,
            preserves_b: 0.9,
            functorial: 0.95,
        };
        assert_eq!(judge_bridge(&p).verdict, GovernanceVerdict::Pass);
    }
}
