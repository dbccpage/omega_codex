//! --- yaml
//! title: Veto Power
//! file_name: veto_power.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! L417 — Veto Power Judge
//!
//! **Operator:** Supreme arbiter — can override any lower-tier verdict.
//!
//! The Veto is the tower's emergency stop. If critical invariants are
//! threatened, any lower verdict can be overridden.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct VetoProfile {
    /// The original verdict from a lower-tier judge.
    pub original_verdict: GovernanceVerdict,
    /// Severity of the threat (0 = none, 1 = existential).
    pub threat_severity: f64,
    /// Has a quorum of meta-judges agreed?
    pub quorum_reached: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VetoVerdict {
    pub veto_exercised: bool,
    pub final_verdict: GovernanceVerdict,
    pub verdict: GovernanceVerdict,
}

pub fn judge_veto(profile: &VetoProfile) -> VetoVerdict {
    let should_veto = profile.threat_severity > 0.8 && profile.quorum_reached;

    let final_verdict = if should_veto {
        GovernanceVerdict::Halt
    } else {
        profile.original_verdict
    };

    let verdict = if !should_veto {
        GovernanceVerdict::Pass // No veto needed
    } else {
        GovernanceVerdict::Halt // Veto exercised
    };

    VetoVerdict {
        veto_exercised: should_veto,
        final_verdict,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_no_veto() {
        let p = VetoProfile {
            original_verdict: GovernanceVerdict::Pass,
            threat_severity: 0.1,
            quorum_reached: false,
        };
        let v = judge_veto(&p);
        assert!(!v.veto_exercised);
        assert_eq!(v.final_verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_emergency_veto() {
        let p = VetoProfile {
            original_verdict: GovernanceVerdict::Pass,
            threat_severity: 0.95,
            quorum_reached: true,
        };
        let v = judge_veto(&p);
        assert!(v.veto_exercised);
        assert_eq!(v.final_verdict, GovernanceVerdict::Halt);
    }
}
