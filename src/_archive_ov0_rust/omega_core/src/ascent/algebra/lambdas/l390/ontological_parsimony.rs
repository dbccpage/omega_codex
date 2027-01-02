//! L390 — Ontological Parsimony Judge (Quine's Razor)
//!
//! **Operator:** Counts ontological commitments of a lambda.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ParsimonyProfile {
    /// Number of distinct entity types quantified over.
    pub entity_types: usize,
    /// Number of primitive predicates.
    pub primitive_predicates: usize,
    /// Maximum allowed for this tier.
    pub tier_budget: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParsimonyVerdict {
    pub commitments: usize,
    pub budget_usage: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_parsimony(profile: &ParsimonyProfile) -> ParsimonyVerdict {
    let commitments = profile.entity_types + profile.primitive_predicates;
    let usage = if profile.tier_budget > 0 {
        commitments as f64 / profile.tier_budget as f64
    } else {
        0.0
    };

    let verdict = if usage <= 0.5 {
        GovernanceVerdict::Pass
    } else if usage <= 0.8 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    ParsimonyVerdict {
        commitments,
        budget_usage: usage,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parsimonious() {
        let p = ParsimonyProfile {
            entity_types: 3,
            primitive_predicates: 2,
            tier_budget: 20,
        };
        assert_eq!(judge_parsimony(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_profligate() {
        let p = ParsimonyProfile {
            entity_types: 15,
            primitive_predicates: 10,
            tier_budget: 20,
        };
        assert_eq!(judge_parsimony(&p).verdict, GovernanceVerdict::Halt);
    }
}
