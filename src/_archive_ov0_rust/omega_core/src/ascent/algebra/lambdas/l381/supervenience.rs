//! L381 — Supervenience Judge
//!
//! **Operator:** Tests if higher-level properties supervene on lower-level state.
//!
//! A set of properties A supervenes on B iff no two situations can differ
//! in A-properties without differing in B-properties. In the tower: higher
//! lambdas must not produce different outputs for identical lower-lambda states.
//!
//! ```text
//! supervenience = 1 - |A-differences without B-differences| / |total A-changes|
//! ```

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct SupervenienceProfile {
    /// Number of A-property changes observed.
    pub total_a_changes: usize,
    /// A-changes WITHOUT corresponding B-changes (violations).
    pub orphan_a_changes: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SupervenienceVerdict {
    pub supervenience_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_supervenience(profile: &SupervenienceProfile) -> SupervenienceVerdict {
    let ratio = if profile.total_a_changes > 0 {
        1.0 - profile.orphan_a_changes as f64 / profile.total_a_changes as f64
    } else {
        1.0
    };

    let verdict = if ratio >= 0.95 {
        GovernanceVerdict::Pass
    } else if ratio >= 0.8 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    SupervenienceVerdict {
        supervenience_ratio: ratio,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_supervenience() {
        let p = SupervenienceProfile {
            total_a_changes: 100,
            orphan_a_changes: 0,
        };
        assert_eq!(judge_supervenience(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_failed_supervenience() {
        let p = SupervenienceProfile {
            total_a_changes: 100,
            orphan_a_changes: 50,
        };
        assert_eq!(judge_supervenience(&p).verdict, GovernanceVerdict::Halt);
    }
}
