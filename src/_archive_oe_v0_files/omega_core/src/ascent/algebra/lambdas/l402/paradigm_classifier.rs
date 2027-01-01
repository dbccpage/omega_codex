//! L402 — Paradigm Classifier Judge
//!
//! **Operator:** Kuhn's paradigm detection — normal science vs. revolution.
//!
//! Classifies a lambda's theoretical framework: is it operating within
//! an established paradigm (normal science) or proposing a paradigm shift?

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ParadigmState {
    NormalScience,
    AnomalyAccumulation,
    Crisis,
    Revolution,
    NewNormal,
}

#[derive(Debug, Clone)]
pub struct ParadigmProfile {
    /// Number of anomalies the current paradigm cannot explain.
    pub anomaly_count: usize,
    /// Total phenomena examined.
    pub total_phenomena: usize,
    /// Does the lambda propose new foundational axioms?
    pub proposes_new_axioms: bool,
    /// Is it backward-compatible with the existing paradigm?
    pub backward_compatible: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParadigmVerdict {
    pub state: ParadigmState,
    pub anomaly_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_paradigm(profile: &ParadigmProfile) -> ParadigmVerdict {
    let ratio = if profile.total_phenomena > 0 {
        profile.anomaly_count as f64 / profile.total_phenomena as f64
    } else {
        0.0
    };

    let state = if !profile.proposes_new_axioms && ratio < 0.1 {
        ParadigmState::NormalScience
    } else if !profile.proposes_new_axioms && ratio < 0.3 {
        ParadigmState::AnomalyAccumulation
    } else if !profile.proposes_new_axioms {
        ParadigmState::Crisis
    } else if profile.backward_compatible {
        ParadigmState::NewNormal
    } else {
        ParadigmState::Revolution
    };

    let verdict = match state {
        ParadigmState::NormalScience | ParadigmState::NewNormal => GovernanceVerdict::Pass,
        ParadigmState::AnomalyAccumulation => GovernanceVerdict::Warn,
        ParadigmState::Crisis | ParadigmState::Revolution => GovernanceVerdict::Halt,
    };

    ParadigmVerdict {
        state,
        anomaly_ratio: ratio,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_normal_science() {
        let p = ParadigmProfile {
            anomaly_count: 1,
            total_phenomena: 100,
            proposes_new_axioms: false,
            backward_compatible: true,
        };
        assert_eq!(judge_paradigm(&p).state, ParadigmState::NormalScience);
    }

    #[test]
    fn test_revolution() {
        let p = ParadigmProfile {
            anomaly_count: 50,
            total_phenomena: 100,
            proposes_new_axioms: true,
            backward_compatible: false,
        };
        assert_eq!(judge_paradigm(&p).state, ParadigmState::Revolution);
    }
}
