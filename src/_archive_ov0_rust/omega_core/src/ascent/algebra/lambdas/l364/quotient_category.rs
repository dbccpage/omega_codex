//! L364 — Quotient Category Judge
//!
//! **Operator:** Tests if A/B is a well-defined Serre quotient category.
//!
//! Serre subcategory conditions: B ⊂ A is closed under subobjects,
//! quotient objects, and extensions.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct QuotientProfile {
    pub closed_subobjects: bool,
    pub closed_quotients: bool,
    pub closed_extensions: bool,
    pub thick: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuotientVerdict {
    pub conditions_met: usize,
    pub is_serre: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_quotient(profile: &QuotientProfile) -> QuotientVerdict {
    let met = [
        profile.closed_subobjects,
        profile.closed_quotients,
        profile.closed_extensions,
        profile.thick,
    ]
    .iter()
    .filter(|&&b| b)
    .count();

    let is_serre =
        profile.closed_subobjects && profile.closed_quotients && profile.closed_extensions;

    let verdict = if is_serre && profile.thick {
        GovernanceVerdict::Pass
    } else if is_serre {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    QuotientVerdict {
        conditions_met: met,
        is_serre,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_serre_subcategory() {
        let p = QuotientProfile {
            closed_subobjects: true,
            closed_quotients: true,
            closed_extensions: true,
            thick: true,
        };
        assert_eq!(judge_quotient(&p).verdict, GovernanceVerdict::Pass);
    }
}
