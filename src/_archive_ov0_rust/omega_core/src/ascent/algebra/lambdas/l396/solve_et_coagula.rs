//! L396 — Solve et Coagula Judge
//!
//! **Operator:** Dissolution-recrystallization cycle completeness.
//!
//! Tests: if we dissolve (nigredo) then purify (albedo) then synthesize
//! (rubedo), do we recover the original operator? This is the adjunction
//! unit/counit test for the Alembic.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct CycleProfile {
    /// Distance between original and reconstructed operator.
    pub reconstruction_error: f64,
    /// Number of full cycles completed.
    pub cycles_completed: usize,
    /// Does the cycle converge? (error decreasing with iterations)
    pub converging: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CycleVerdict {
    pub reconstruction_fidelity: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_cycle(profile: &CycleProfile) -> CycleVerdict {
    let fidelity = 1.0 - profile.reconstruction_error.clamp(0.0, 1.0);

    let verdict = if fidelity >= 0.95 && profile.converging {
        GovernanceVerdict::Pass
    } else if fidelity >= 0.8 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    CycleVerdict {
        reconstruction_fidelity: fidelity,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_cycle() {
        let p = CycleProfile {
            reconstruction_error: 0.0,
            cycles_completed: 1,
            converging: true,
        };
        assert_eq!(judge_cycle(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_lossy_cycle() {
        let p = CycleProfile {
            reconstruction_error: 0.5,
            cycles_completed: 3,
            converging: false,
        };
        assert_eq!(judge_cycle(&p).verdict, GovernanceVerdict::Halt);
    }
}
