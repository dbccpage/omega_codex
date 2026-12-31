//! --- yaml
//! title: Sovereignty
//! file_name: sovereignty.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! L419 — Sovereignty Judge
//!
//! **Operator:** Final meta-judge — the tower's right to self-governance.
//!
//! Sovereignty is the fixed point of governance: the tower governs itself
//! because it satisfies all the conditions that would justify external
//! governance being unnecessary. This is the penultimate lambda before
//! L420 (OMEGA TERMINAL).
//!
//! ```text
//! sovereign iff:
//!   1. Constitutional consistency (L414) → Pass
//!   2. Separation of powers (L415) → Pass
//!   3. Amendment protocol sound (L416) → Pass
//!   4. Consensus mechanism functional (L418) → Pass
//! ```

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct SovereigntyProfile {
    /// Results from the four governance checks.
    pub constitutional: GovernanceVerdict,
    pub separation: GovernanceVerdict,
    pub amendment: GovernanceVerdict,
    pub consensus: GovernanceVerdict,
    /// Self-assessment: does the tower believe it is sovereign?
    pub self_assessed: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SovereigntyVerdict {
    pub is_sovereign: bool,
    pub pillars_passing: usize,
    pub verdict: GovernanceVerdict,
}

pub fn judge_sovereignty(profile: &SovereigntyProfile) -> SovereigntyVerdict {
    let pillars = [
        profile.constitutional,
        profile.separation,
        profile.amendment,
        profile.consensus,
    ];
    let passing = pillars
        .iter()
        .filter(|&&v| v == GovernanceVerdict::Pass)
        .count();
    let halting = pillars
        .iter()
        .filter(|&&v| v == GovernanceVerdict::Halt)
        .count();

    let is_sovereign = passing == 4;

    let verdict = if is_sovereign {
        GovernanceVerdict::Pass
    } else if halting == 0 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    SovereigntyVerdict {
        is_sovereign,
        pillars_passing: passing,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fully_sovereign() {
        let p = SovereigntyProfile {
            constitutional: GovernanceVerdict::Pass,
            separation: GovernanceVerdict::Pass,
            amendment: GovernanceVerdict::Pass,
            consensus: GovernanceVerdict::Pass,
            self_assessed: true,
        };
        let v = judge_sovereignty(&p);
        assert!(v.is_sovereign);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_broken_pillar() {
        let p = SovereigntyProfile {
            constitutional: GovernanceVerdict::Halt,
            separation: GovernanceVerdict::Pass,
            amendment: GovernanceVerdict::Pass,
            consensus: GovernanceVerdict::Pass,
            self_assessed: false,
        };
        let v = judge_sovereignty(&p);
        assert!(!v.is_sovereign);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
