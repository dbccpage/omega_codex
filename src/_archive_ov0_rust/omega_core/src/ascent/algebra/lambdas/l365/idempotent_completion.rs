//! L365 — Idempotent Completion Judge
//!
//! **Operator:** Karoubi envelope — tests if all idempotents split.
//!
//! An additive category is idempotent-complete if every idempotent
//! e: X → X (e² = e) has an image: X ≅ im(e) ⊕ ker(e).

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct IdempotentProfile {
    /// Total idempotent morphisms found.
    pub total_idempotents: usize,
    /// Number that split (have image decomposition).
    pub split_count: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IdempotentVerdict {
    pub split_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_idempotent_completion(profile: &IdempotentProfile) -> IdempotentVerdict {
    let ratio = if profile.total_idempotents > 0 {
        profile.split_count as f64 / profile.total_idempotents as f64
    } else {
        1.0
    };

    let verdict = if (ratio - 1.0).abs() < 1e-10 {
        GovernanceVerdict::Pass
    } else if ratio >= 0.8 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    IdempotentVerdict {
        split_ratio: ratio,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_all_split() {
        let p = IdempotentProfile {
            total_idempotents: 10,
            split_count: 10,
        };
        assert_eq!(
            judge_idempotent_completion(&p).verdict,
            GovernanceVerdict::Pass
        );
    }

    #[test]
    fn test_unsplit() {
        let p = IdempotentProfile {
            total_idempotents: 10,
            split_count: 5,
        };
        assert_eq!(
            judge_idempotent_completion(&p).verdict,
            GovernanceVerdict::Halt
        );
    }
}
