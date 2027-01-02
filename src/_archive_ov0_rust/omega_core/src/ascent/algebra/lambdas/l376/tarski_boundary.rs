//! L376 — Tarski Boundary Judge
//!
//! **Operator:** Tests if a truth predicate is definable within the lambda's logic.
//!
//! By Tarski's undefinability theorem, no sufficiently strong formal system
//! can define its own truth predicate. This judge detects attempts to
//! define Tr(⌜φ⌝) ↔ φ within the same language level.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct TarskiProfile {
    /// Does the system attempt to define its own truth predicate?
    pub defines_own_truth: bool,
    /// Number of language levels (a proper Tarskian hierarchy has > 1).
    pub language_levels: usize,
    /// Is truth-for-level-n defined at level n+1? (proper stratification)
    pub properly_stratified: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TarskiVerdict {
    pub boundary_crossed: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_tarski(profile: &TarskiProfile) -> TarskiVerdict {
    let boundary_crossed = profile.defines_own_truth && !profile.properly_stratified;

    let verdict = if !profile.defines_own_truth {
        GovernanceVerdict::Pass
    } else if profile.properly_stratified && profile.language_levels > 1 {
        GovernanceVerdict::Warn // Stratified truth is acceptable
    } else {
        GovernanceVerdict::Halt
    };

    TarskiVerdict {
        boundary_crossed,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_no_truth_predicate() {
        let p = TarskiProfile {
            defines_own_truth: false,
            language_levels: 1,
            properly_stratified: false,
        };
        assert_eq!(judge_tarski(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_unstratified_truth() {
        let p = TarskiProfile {
            defines_own_truth: true,
            language_levels: 1,
            properly_stratified: false,
        };
        assert_eq!(judge_tarski(&p).verdict, GovernanceVerdict::Halt);
    }

    #[test]
    fn test_stratified_truth() {
        let p = TarskiProfile {
            defines_own_truth: true,
            language_levels: 3,
            properly_stratified: true,
        };
        assert_eq!(judge_tarski(&p).verdict, GovernanceVerdict::Warn);
    }
}
