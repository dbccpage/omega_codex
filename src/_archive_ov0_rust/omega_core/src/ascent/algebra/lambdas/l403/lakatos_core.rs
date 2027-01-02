//! L403 — Lakatos Core Judge
//!
//! **Operator:** Identifies hard core vs. protective belt of a research programme.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct LakatosProfile {
    /// Axioms in the hard core (irrefutable by methodological decision).
    pub hard_core_size: usize,
    /// Auxiliary hypotheses in the protective belt.
    pub belt_size: usize,
    /// Has the belt been modified to accommodate anomalies?
    pub belt_modifications: usize,
    /// Is the programme progressive (predicting novel facts)?
    pub is_progressive: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LakatosVerdict {
    pub core_belt_ratio: f64,
    pub is_progressive: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_lakatos(profile: &LakatosProfile) -> LakatosVerdict {
    let total = (profile.hard_core_size + profile.belt_size).max(1);
    let ratio = profile.hard_core_size as f64 / total as f64;

    let verdict = if profile.is_progressive && ratio >= 0.2 && ratio <= 0.5 {
        GovernanceVerdict::Pass
    } else if profile.is_progressive {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt // Degenerating programme
    };

    LakatosVerdict {
        core_belt_ratio: ratio,
        is_progressive: profile.is_progressive,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_progressive() {
        let p = LakatosProfile {
            hard_core_size: 5,
            belt_size: 15,
            belt_modifications: 2,
            is_progressive: true,
        };
        assert_eq!(judge_lakatos(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_degenerating() {
        let p = LakatosProfile {
            hard_core_size: 5,
            belt_size: 15,
            belt_modifications: 10,
            is_progressive: false,
        };
        assert_eq!(judge_lakatos(&p).verdict, GovernanceVerdict::Halt);
    }
}
