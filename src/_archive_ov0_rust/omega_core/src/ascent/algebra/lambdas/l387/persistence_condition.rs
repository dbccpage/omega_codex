//! L387 — Persistence Condition Judge
//!
//! **Operator:** Tests temporal identity — is λ_t the same lambda as λ_{t+1}?

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct PersistenceProfile {
    /// Properties at time t.
    pub properties_t: usize,
    /// Properties preserved at time t+1.
    pub properties_preserved: usize,
    /// Properties gained at t+1.
    pub properties_gained: usize,
    /// Properties lost at t+1.
    pub properties_lost: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PersistenceVerdict {
    pub continuity: f64,
    pub churn_rate: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_persistence(profile: &PersistenceProfile) -> PersistenceVerdict {
    let total_t = profile.properties_t.max(1);
    let continuity = profile.properties_preserved as f64 / total_t as f64;
    let churn = (profile.properties_gained + profile.properties_lost) as f64
        / (total_t + profile.properties_gained).max(1) as f64;

    let verdict = if continuity >= 0.9 {
        GovernanceVerdict::Pass
    } else if continuity >= 0.6 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    PersistenceVerdict {
        continuity,
        churn_rate: churn,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_persistent() {
        let p = PersistenceProfile {
            properties_t: 20,
            properties_preserved: 19,
            properties_gained: 1,
            properties_lost: 1,
        };
        assert_eq!(judge_persistence(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_ship_of_theseus() {
        let p = PersistenceProfile {
            properties_t: 20,
            properties_preserved: 5,
            properties_gained: 15,
            properties_lost: 15,
        };
        assert_eq!(judge_persistence(&p).verdict, GovernanceVerdict::Halt);
    }
}
