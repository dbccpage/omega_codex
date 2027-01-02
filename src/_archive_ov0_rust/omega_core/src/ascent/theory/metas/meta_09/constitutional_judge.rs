//! --- yaml
//! title: Constitutional Judge
//! file_name: constitutional_judge.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! L414 — Constitutional Judge
//!
//! **Operator:** Tests if a governance rule is self-consistent.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ConstitutionalProfile {
    /// Number of governance rules.
    pub total_rules: usize,
    /// Pairs of rules that contradict each other.
    pub contradictions: usize,
    /// Rules that are redundant (derivable from others).
    pub redundancies: usize,
    /// Rules that are unreachable (dead code).
    pub dead_rules: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ConstitutionalVerdict {
    pub consistency_score: f64,
    pub has_contradictions: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_constitution(profile: &ConstitutionalProfile) -> ConstitutionalVerdict {
    let has_contradictions = profile.contradictions > 0;
    let total = profile.total_rules.max(1);
    let healthy = total - profile.contradictions - profile.dead_rules;
    let score = healthy as f64 / total as f64;

    let verdict = if !has_contradictions && score >= 0.9 {
        GovernanceVerdict::Pass
    } else if !has_contradictions {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    ConstitutionalVerdict {
        consistency_score: score,
        has_contradictions,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_consistent_constitution() {
        let p = ConstitutionalProfile {
            total_rules: 25,
            contradictions: 0,
            redundancies: 2,
            dead_rules: 1,
        };
        assert_eq!(judge_constitution(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_contradictory() {
        let p = ConstitutionalProfile {
            total_rules: 25,
            contradictions: 3,
            redundancies: 0,
            dead_rules: 0,
        };
        assert_eq!(judge_constitution(&p).verdict, GovernanceVerdict::Halt);
    }
}
