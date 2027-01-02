//! L366 — Ind-Completion Judge
//!
//! **Operator:** Tests if ind-objects form a valid filtered colimit completion.
//!
//! Ind(C) is the free completion of C under filtered colimits.
//! Valid if the inclusion C ↪ Ind(C) is fully faithful and every
//! ind-object is a filtered colimit of representables.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct IndProfile {
    pub fully_faithful: f64,
    pub filtered_colimit_valid: f64,
    pub representable_coverage: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IndVerdict {
    pub completion_score: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_ind_completion(profile: &IndProfile) -> IndVerdict {
    let score = profile
        .fully_faithful
        .min(profile.filtered_colimit_valid)
        .min(profile.representable_coverage);

    let verdict = if score >= 0.95 {
        GovernanceVerdict::Pass
    } else if score >= 0.7 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    IndVerdict {
        completion_score: score,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_valid_ind() {
        let p = IndProfile {
            fully_faithful: 1.0,
            filtered_colimit_valid: 0.98,
            representable_coverage: 0.99,
        };
        assert_eq!(judge_ind_completion(&p).verdict, GovernanceVerdict::Pass);
    }
}
