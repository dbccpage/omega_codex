//! L401 — Field Detector Judge
//!
//! **Operator:** Detects which mathematical field a lambda operates in.
//!
//! Uses signature analysis to classify a lambda's domain: algebra,
//! analysis, topology, logic, geometry, combinatorics, etc.
//! The Prism decomposes white light (general math) into spectral
//! components (specific fields).

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

/// Mathematical field classification.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum MathField {
    Algebra,
    Analysis,
    Topology,
    Geometry,
    Logic,
    Combinatorics,
    NumberTheory,
    Probability,
    CategoryTheory,
    Unknown,
}

#[derive(Debug, Clone)]
pub struct FieldProfile {
    /// Confidence scores for each field ∈ [0, 1].
    pub scores: Vec<(MathField, f64)>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FieldVerdict {
    /// Primary detected field.
    pub primary_field: MathField,
    /// Confidence in primary field.
    pub confidence: f64,
    /// Number of fields with significant scores (> 0.3).
    pub active_fields: usize,
    pub verdict: GovernanceVerdict,
}

pub fn judge_field(profile: &FieldProfile) -> FieldVerdict {
    let mut best_field = MathField::Unknown;
    let mut best_score = 0.0f64;
    let mut active = 0usize;

    for &(field, score) in &profile.scores {
        if score > best_score {
            best_score = score;
            best_field = field;
        }
        if score > 0.3 {
            active += 1;
        }
    }

    let verdict = if best_score >= 0.7 && active <= 2 {
        GovernanceVerdict::Pass // Clear field identification
    } else if best_score >= 0.4 {
        GovernanceVerdict::Warn // Ambiguous field
    } else {
        GovernanceVerdict::Halt // Cannot classify
    };

    FieldVerdict {
        primary_field: best_field,
        confidence: best_score,
        active_fields: active,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_clear_field() {
        let p = FieldProfile {
            scores: vec![(MathField::Algebra, 0.9), (MathField::Topology, 0.1)],
        };
        let v = judge_field(&p);
        assert_eq!(v.primary_field, MathField::Algebra);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_ambiguous_field() {
        let p = FieldProfile {
            scores: vec![
                (MathField::Algebra, 0.4),
                (MathField::Topology, 0.35),
                (MathField::Analysis, 0.35),
            ],
        };
        assert_eq!(judge_field(&p).verdict, GovernanceVerdict::Warn);
    }
}
