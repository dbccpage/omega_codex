//! Honest prompt geometry for Stage 2 (Hella / Helel).
//!
//! Wraps `white_barn::perceive` without modifying the legacy file, with
//! explicit `Metric::{Measured, Heuristic, Unmeasured}` provenance and
//! deterministic SHA-256 fingerprints (`crate::sha256_hex`).
//!
//! Diagnostic telemetry only (R14-R16): `Measured` is reserved for an
//! explicitly defined quantity computed exactly as named (byte length);
//! every other computed axis is a `Heuristic` score — entropy of the
//! legacy perceiver's distribution, structural checkability (not formal
//! decidability of a decision problem), word-set novelty against recorded
//! operons/dead ends, classifier hostility — never exact evidence, and
//! must never enter a gate or verification decision. An `Unmeasured` axis
//! carries a placeholder that must not be read as a measurement. Unit
//! axes have domain finite [0, 1]; invalid values (NaN, infinite, out of
//! range) are refused by `unit_distance`, never silently used.

use std::collections::BTreeSet;

use crate::domain::state::RoundState;
use crate::symbol_wire::{Demand, Packet};
use crate::white_barn::{perceive, sbe_process, MorphismType, PromptClass};

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Metric {
    /// Explicitly defined quantity computed exactly as named.
    Measured(f64),
    /// Computed heuristic score; not a measurement of the named property.
    Heuristic(f64),
    /// Placeholder; no computation backs this value.
    Unmeasured(f64),
}

impl Metric {
    pub fn value(self) -> f64 {
        match self {
            Metric::Measured(v) | Metric::Heuristic(v) | Metric::Unmeasured(v) => v,
        }
    }

    pub fn is_measured(self) -> bool {
        matches!(self, Metric::Measured(_))
    }

    pub fn is_heuristic(self) -> bool {
        matches!(self, Metric::Heuristic(_))
    }

    /// Provenance tag preserved by `provenance_vector` (R15).
    pub fn provenance(self) -> &'static str {
        match self {
            Metric::Measured(_) => "measured",
            Metric::Heuristic(_) => "heuristic",
            Metric::Unmeasured(_) => "unmeasured",
        }
    }

    /// Unit-axis domain validity (R16): finite and within [0, 1].
    pub fn is_valid_unit(self) -> bool {
        let v = self.value();
        v.is_finite() && (0.0..=1.0).contains(&v)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct PromptGeometryV2 {
    pub entropy: Metric,
    pub structural_coherence: Metric,
    pub decidability: Metric,
    pub estimated_cost_bytes: Metric,
    pub novelty: Metric,
    pub intent_clarity: Metric,
    pub hostility: Metric,
    pub prompt_class: PromptClass,
    pub morphism_type: MorphismType,
    pub fingerprint_sha256: String,
    pub raw_length: usize,
}

fn word_set(text: &str) -> BTreeSet<String> {
    text.split(|c: char| !c.is_alphanumeric())
        .filter(|w| !w.is_empty())
        .map(|w| w.to_lowercase())
        .collect()
}

fn jaccard(a: &BTreeSet<String>, b: &BTreeSet<String>) -> f64 {
    if a.is_empty() && b.is_empty() {
        return 1.0;
    }
    let inter = a.intersection(b).count() as f64;
    let union = a.union(b).count() as f64;
    if union == 0.0 {
        0.0
    } else {
        inter / union
    }
}

fn is_proof_prompt(lower: &str) -> bool {
    lower.contains(">qed>")
        || lower.contains("proof<")
        || lower.starts_with("prove ")
        || lower.contains("theorem ")
        || lower.contains("lemma ")
}

fn is_transform_prompt(lower: &str) -> bool {
    [
        "refactor",
        "rewrite",
        "convert",
        "transform",
        "translate",
        "migrate",
    ]
    .iter()
    .any(|w| lower.contains(w))
}

fn is_explain_prompt(lower: &str) -> bool {
    ["explain", "describe", "clarify"]
        .iter()
        .any(|w| lower.contains(w))
        || lower.starts_with("why ")
}

impl PromptGeometryV2 {
    /// Score every host-computable axis against `state` and optional
    /// `demand`. Heuristic axes are labelled `Heuristic`; axes that cannot
    /// be computed stay `Metric::Unmeasured(_)`. Only byte length is
    /// `Measured`.
    pub fn perceive_with_state(
        prompt: &str,
        state: Option<&RoundState>,
        demand: Option<&Demand>,
    ) -> Self {
        let base = perceive(prompt);
        let trimmed = prompt.trim();
        let lower = trimmed.to_lowercase();

        // Real structural coherence from SBE bigram l1-coherence (normalized into [0,1]).
        // Explicitly structural — NOT semantic correctness.
        let sbe = sbe_process(trimmed, "entryway", None);
        let structural_coherence =
            Metric::Heuristic((sbe.coherence / (1.0 + sbe.coherence)).clamp(0.0, 1.0));

        // Wire / checkable-target decidability (structural checkability, NOT truth).
        let wire_ok = Packet::parse(trimmed).is_ok();
        let has_demand = demand.is_some_and(|d| !d.is_empty());
        let has_eq_claim = trimmed.contains("==") || trimmed.contains("!=");
        let decidability = Metric::Heuristic(if wire_ok || has_demand || has_eq_claim {
            1.0
        } else {
            0.0
        });

        // Novelty measured against prior operons & dead_ends when state carries history.
        let novelty = match state {
            Some(st) if !st.operons.is_empty() || !st.dead_ends.is_empty() => {
                let p_words = word_set(trimmed);
                let mut max_sim = 0.0f64;
                for op in &st.operons {
                    max_sim = max_sim.max(jaccard(&p_words, &word_set(&op.text)));
                }
                for de in &st.dead_ends {
                    max_sim = max_sim.max(jaccard(&p_words, &word_set(&de.text)));
                }
                Metric::Heuristic((1.0 - max_sim).clamp(0.0, 1.0))
            }
            _ => Metric::Unmeasured(0.5),
        };

        let intent_clarity = if has_demand || wire_ok {
            Metric::Heuristic(1.0)
        } else {
            Metric::Unmeasured(0.5)
        };

        // Wire previously dead enum variants while preserving Hostile precedence.
        let prompt_class = if base.prompt_class == PromptClass::Hostile {
            PromptClass::Hostile
        } else if base.entropy > 0.8 {
            PromptClass::Noise
        } else if is_proof_prompt(&lower) {
            PromptClass::Proof
        } else {
            base.prompt_class
        };

        let morphism_type = match base.morphism_type {
            MorphismType::Judge if is_transform_prompt(&lower) => MorphismType::Transform,
            MorphismType::Judge if is_explain_prompt(&lower) => MorphismType::Explain,
            other => other,
        };

        Self {
            entropy: Metric::Heuristic(base.entropy),
            structural_coherence,
            decidability,
            estimated_cost_bytes: Metric::Measured(trimmed.len() as f64),
            novelty,
            intent_clarity,
            hostility: Metric::Heuristic(base.hostility),
            prompt_class,
            morphism_type,
            fingerprint_sha256: crate::sha256_hex(trimmed.as_bytes()),
            raw_length: base.raw_length,
        }
    }

    pub fn is_noise(&self) -> bool {
        self.entropy.value() > 0.8 || self.prompt_class == PromptClass::Noise
    }

    /// Diagnostic vector with per-axis provenance preserved (R15):
    /// values plus `measured`/`heuristic`/`unmeasured` tags, so a
    /// placeholder can never become indistinguishable from a measurement.
    /// This is not a complete measurement record.
    pub fn provenance_vector(&self) -> ([f64; 7], [&'static str; 7]) {
        let axes = [
            self.entropy,
            self.structural_coherence,
            self.decidability,
            self.estimated_cost_bytes,
            self.novelty,
            self.intent_clarity,
            self.hostility,
        ];
        (axes.map(|m| m.value()), axes.map(|m| m.provenance()))
    }

    /// Euclidean distance over the 6 unit-scaled heuristic axes (excluding
    /// raw byte length). Returns `None` if any axis is `Unmeasured` or
    /// outside the finite [0, 1] domain on either side (R16): a
    /// placeholder or invalid value must never silently act as a score.
    pub fn unit_distance(&self, other: &Self) -> Option<f64> {
        let axes = [
            self.entropy,
            self.structural_coherence,
            self.decidability,
            self.novelty,
            self.intent_clarity,
            self.hostility,
        ];
        let other_axes = [
            other.entropy,
            other.structural_coherence,
            other.decidability,
            other.novelty,
            other.intent_clarity,
            other.hostility,
        ];
        if axes
            .iter()
            .chain(other_axes.iter())
            .any(|m| matches!(m, Metric::Unmeasured(_)) || !m.is_valid_unit())
        {
            return None;
        }
        Some(
            axes.iter()
                .zip(other_axes.iter())
                .map(|(a, b)| (a.value() - b.value()).powi(2))
                .sum::<f64>()
                .sqrt(),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn geometry(novelty: Metric) -> PromptGeometryV2 {
        PromptGeometryV2 {
            entropy: Metric::Measured(0.1),
            structural_coherence: Metric::Measured(0.2),
            decidability: Metric::Measured(0.3),
            estimated_cost_bytes: Metric::Measured(10.0),
            novelty,
            intent_clarity: Metric::Measured(0.4),
            hostility: Metric::Measured(0.0),
            prompt_class: PromptClass::Noise,
            morphism_type: MorphismType::Judge,
            fingerprint_sha256: String::new(),
            raw_length: 0,
        }
    }

    #[test]
    fn unit_distance_refuses_unmeasured_axes() {
        let measured = geometry(Metric::Measured(0.5));
        let unmeasured = geometry(Metric::Unmeasured(0.5));
        // Same placeholder value, but unmeasured must not read as measured.
        assert_eq!(measured.unit_distance(&measured), Some(0.0));
        assert_eq!(measured.unit_distance(&unmeasured), None);
        assert_eq!(unmeasured.unit_distance(&measured), None);
    }

    #[test]
    fn provenance_vector_preserves_measured_heuristic_unmeasured() {
        // T09: identical values, distinct provenance, never collapsed.
        let mut g = geometry(Metric::Unmeasured(0.5));
        g.entropy = Metric::Heuristic(0.5);
        let (values, provenance) = g.provenance_vector();
        assert_eq!(values[0], values[4]);
        assert_eq!(provenance[0], "heuristic");
        assert_eq!(provenance[4], "unmeasured");
        assert_eq!(provenance[3], "measured");
    }

    #[test]
    fn unit_distance_refuses_nan_infinite_and_out_of_range() {
        // T10/R16: a measured/heuristic marker alone is not validity.
        let ok = geometry(Metric::Heuristic(0.5));
        for bad in [
            Metric::Heuristic(f64::NAN),
            Metric::Heuristic(f64::INFINITY),
            Metric::Heuristic(f64::NEG_INFINITY),
            Metric::Heuristic(-0.1),
            Metric::Heuristic(1.1),
            Metric::Measured(f64::NAN),
        ] {
            assert_eq!(ok.unit_distance(&geometry(bad)), None, "{bad:?}");
            assert!(!bad.is_valid_unit());
        }
    }
}
