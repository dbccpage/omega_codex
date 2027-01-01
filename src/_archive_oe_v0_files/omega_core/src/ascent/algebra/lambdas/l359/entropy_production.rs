//! L359 — Entropy Production Judge
//!
//! **Operator:** Landauer's principle — minimum entropy produced per computation.
//!
//! ```text
//! ΔS_comp ≥ k_B T ln 2  per bit erased
//! efficiency = ΔS_min / ΔS_actual
//!
//! efficiency ≥ 0.8  → Pass  (thermodynamically efficient)
//! efficiency ≥ 0.5  → Warn  (wasteful but tolerable)
//! efficiency <  0.5  → Halt  (catastrophic entropy waste)
//! ```

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct EntropyProductionProfile {
    /// Number of bits erased in the computation.
    pub bits_erased: f64,
    /// Actual entropy produced (in natural units).
    pub actual_entropy: f64,
}

const LN2: f64 = std::f64::consts::LN_2;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EntropyProductionVerdict {
    /// Minimum entropy required by Landauer's principle.
    pub landauer_minimum: f64,
    /// Actual entropy produced.
    pub actual: f64,
    /// Thermodynamic efficiency = min / actual.
    pub efficiency: f64,
    /// Excess entropy (waste).
    pub excess: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_entropy_production(profile: &EntropyProductionProfile) -> EntropyProductionVerdict {
    let minimum = profile.bits_erased * LN2;
    let efficiency = if profile.actual_entropy > 1e-15 {
        (minimum / profile.actual_entropy).clamp(0.0, 1.0)
    } else {
        1.0
    };
    let excess = (profile.actual_entropy - minimum).max(0.0);

    let verdict = if efficiency >= 0.8 {
        GovernanceVerdict::Pass
    } else if efficiency >= 0.5 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    EntropyProductionVerdict {
        landauer_minimum: minimum,
        actual: profile.actual_entropy,
        efficiency,
        excess,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_optimal_computation() {
        let p = EntropyProductionProfile {
            bits_erased: 10.0,
            actual_entropy: 10.0 * LN2,
        };
        let v = judge_entropy_production(&p);
        assert!((v.efficiency - 1.0).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_wasteful_computation() {
        let p = EntropyProductionProfile {
            bits_erased: 10.0,
            actual_entropy: 100.0,
        };
        let v = judge_entropy_production(&p);
        assert!(v.efficiency < 0.5);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
