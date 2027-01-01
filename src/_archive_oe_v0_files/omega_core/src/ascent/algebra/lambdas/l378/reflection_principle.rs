//! L378 — Reflection Principle Judge
//!
//! **Operator:** Tests if a lambda can faithfully model a fragment of itself.
//!
//! The reflection principle states that if T ⊢ φ then T ⊢ φ holds in a
//! submodel. This judge measures how faithfully a lambda's
//! self-model captures its actual behavior.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ReflectionProfile {
    /// Properties of the actual lambda.
    pub actual_properties: usize,
    /// Properties correctly reflected in the self-model.
    pub reflected_properties: usize,
    /// Properties incorrectly reflected (distortions).
    pub distorted_properties: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ReflectionVerdict {
    pub fidelity: f64,
    pub distortion_rate: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_reflection(profile: &ReflectionProfile) -> ReflectionVerdict {
    let total = profile.actual_properties.max(1);
    let fidelity = profile.reflected_properties as f64 / total as f64;
    let distortion = profile.distorted_properties as f64 / total as f64;

    let verdict = if fidelity >= 0.95 && distortion <= 0.05 {
        GovernanceVerdict::Pass
    } else if fidelity >= 0.7 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    ReflectionVerdict {
        fidelity,
        distortion_rate: distortion,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_faithful_reflection() {
        let p = ReflectionProfile {
            actual_properties: 20,
            reflected_properties: 20,
            distorted_properties: 0,
        };
        assert_eq!(judge_reflection(&p).verdict, GovernanceVerdict::Pass);
    }
}
