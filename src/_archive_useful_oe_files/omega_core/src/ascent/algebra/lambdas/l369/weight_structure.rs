//! L369 — Weight Structure Judge
//!
//! **Operator:** Tests Bondarko weight structure on a triangulated category.
//!
//! A weight structure w = (C_{w≤0}, C_{w≥0}) on a triangulated category C
//! satisfies: (1) both classes closed under direct summands, (2) C_{w≤0}[1] ⊂ C_{w≤0},
//! (3) orthogonality, (4) weight decomposition for any X.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct WeightProfile {
    pub summand_closure: bool,
    pub shift_closure: bool,
    pub orthogonality: f64,
    pub decomposition_exists: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WeightVerdict {
    pub score: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_weight_structure(profile: &WeightProfile) -> WeightVerdict {
    let base = if profile.summand_closure && profile.shift_closure {
        1.0
    } else {
        0.0
    };
    let score = base * profile.orthogonality.min(profile.decomposition_exists);

    let verdict = if score >= 0.9 {
        GovernanceVerdict::Pass
    } else if score >= 0.6 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    WeightVerdict { score, verdict }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bondarko() {
        let p = WeightProfile {
            summand_closure: true,
            shift_closure: true,
            orthogonality: 1.0,
            decomposition_exists: 0.95,
        };
        assert_eq!(judge_weight_structure(&p).verdict, GovernanceVerdict::Pass);
    }
}
