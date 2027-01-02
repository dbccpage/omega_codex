//! L408 — Phase Transition Judge
//!
//! **Operator:** Detects regime changes in the tower's computational state.
//!
//! Uses susceptibility (second derivative of free energy) to detect
//! divergence at critical points.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct PhaseProfile {
    /// Susceptibility χ (variance of order parameter).
    pub susceptibility: f64,
    /// Correlation length ξ.
    pub correlation_length: f64,
    /// Order parameter value.
    pub order_parameter: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PhaseVerdict {
    pub near_critical: bool,
    pub susceptibility: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_phase(profile: &PhaseProfile) -> PhaseVerdict {
    let near_critical = profile.susceptibility > 10.0 || profile.correlation_length > 100.0;

    let verdict = if !near_critical {
        GovernanceVerdict::Pass
    } else if profile.susceptibility <= 100.0 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt // At critical point — regime change imminent
    };

    PhaseVerdict {
        near_critical,
        susceptibility: profile.susceptibility,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_stable_phase() {
        let p = PhaseProfile {
            susceptibility: 1.0,
            correlation_length: 5.0,
            order_parameter: 0.8,
        };
        assert_eq!(judge_phase(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_critical_point() {
        let p = PhaseProfile {
            susceptibility: 500.0,
            correlation_length: 1000.0,
            order_parameter: 0.01,
        };
        assert_eq!(judge_phase(&p).verdict, GovernanceVerdict::Halt);
    }
}
