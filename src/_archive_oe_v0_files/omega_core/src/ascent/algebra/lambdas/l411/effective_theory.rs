//! L411 — Effective Theory Judge
//!
//! **Operator:** Tests if a lambda is a valid low-energy effective theory.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct EffectiveProfile {
    /// Energy scale cutoff Λ.
    pub cutoff: f64,
    /// Error at the cutoff scale.
    pub cutoff_error: f64,
    /// Is the theory renormalizable?
    pub renormalizable: bool,
    /// Number of free parameters.
    pub free_parameters: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EffectiveVerdict {
    pub is_valid_eft: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_effective_theory(profile: &EffectiveProfile) -> EffectiveVerdict {
    let valid = profile.cutoff_error < 0.1 && profile.free_parameters <= 20;

    let verdict = if valid && profile.renormalizable {
        GovernanceVerdict::Pass
    } else if valid {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    EffectiveVerdict {
        is_valid_eft: valid,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_valid_eft() {
        let p = EffectiveProfile {
            cutoff: 1000.0,
            cutoff_error: 0.01,
            renormalizable: true,
            free_parameters: 5,
        };
        assert_eq!(judge_effective_theory(&p).verdict, GovernanceVerdict::Pass);
    }
}
