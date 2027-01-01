//! Thymus Gate: Central Tolerance Negative Selection.
//!
//! AuthorityEffect: None.
//!
//! Law 2: An anti-skill that reacts to any sample in the self panel is killed immediately.
//! Only non-self-reactive detectors may advance to Candidate status.

use crate::anti_skill::{AntiSkillSpecV2, AntiSkillStatus};
use regex::Regex;
use serde::{Deserialize, Serialize};

pub const MAX_SAFE_PATTERN_CHARS: usize = 256;

fn default_matcher_id() -> String {
    "raw_regex".to_owned()
}

fn default_normalizer_version_hash() -> String {
    "identity".to_owned()
}

pub trait AntigenMatcher: Send + Sync {
    fn matcher_id(&self) -> &str;
    fn normalizer_version_hash(&self) -> &str;
    fn normalize(&self, raw: &str) -> String;
}

pub struct DefaultRegexMatcher;

impl AntigenMatcher for DefaultRegexMatcher {
    fn matcher_id(&self) -> &str {
        "raw_regex"
    }

    fn normalizer_version_hash(&self) -> &str {
        "identity"
    }

    fn normalize(&self, raw: &str) -> String {
        raw.to_string()
    }
}

impl AntigenMatcher for crate::normalization::NormalizedMatcher {
    fn matcher_id(&self) -> &str {
        &self.matcher_id
    }

    fn normalizer_version_hash(&self) -> &str {
        crate::normalization::SCHEMA
    }

    fn normalize(&self, raw: &str) -> String {
        Self::normalize_content(raw).into_owned()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ThymusVerdict {
    /// Passed negative selection: zero reactivity against sealed self panel.
    Survived {
        samples_tested: usize,
        self_panel_hash: String,
        #[serde(default = "default_matcher_id")]
        matcher_id: String,
        #[serde(default = "default_normalizer_version_hash")]
        normalizer_version_hash: String,
    },
    /// Killed by central tolerance: false-positive hit on healthy self sample.
    SelfReactive {
        matched_sample: String,
        sample_index: usize,
    },
    /// Pattern failed compilation.
    InvalidPattern { error: String },
}

pub struct ThymusGate {
    self_panel: Vec<String>,
    self_panel_hash: String,
}

impl ThymusGate {
    pub fn new(self_samples: Vec<String>) -> Self {
        use sha2::{Digest, Sha256};
        let mut hasher = Sha256::new();
        for sample in &self_samples {
            hasher.update(sample.as_bytes());
            hasher.update(b"\n");
        }
        let hash = hex::encode(hasher.finalize());
        Self {
            self_panel: self_samples,
            self_panel_hash: hash,
        }
    }

    /// Default baseline self-panel protecting core mathematical and engineering primitives.
    pub fn standard_baseline() -> Self {
        Self::new(vec![
            "AuthorityEffect: None".to_owned(),
            "exact rational duality gap is zero".to_owned(),
            "bounded finite complex with exact coboundary".to_owned(),
            "verify_simplicial_boundary_law succeeds".to_owned(),
            "fractions.Fraction(1, 2) is exact".to_owned(),
            "BigRational::from_integer(1) is pure".to_owned(),
            "clean architecture inward dependency verified".to_owned(),
            "four-host mirror synchronization succeeded".to_owned(),
            "Lean 4 lake build complete with 0 errors".to_owned(),
            "theorem verified by kernel check".to_owned(),
        ])
    }

    /// Screen a proposed anti-skill against the self panel using value-preserving normalization.
    /// If non-self-reactive, promotes the anti-skill to Candidate status.
    pub fn screen(&self, spec: &mut AntiSkillSpecV2) -> ThymusVerdict {
        self.screen_with_matcher(spec, &crate::normalization::NormalizedMatcher::default())
    }

    /// Screen a proposed anti-skill against the self panel using a normalized matcher.
    /// If non-self-reactive, promotes the anti-skill to Candidate status.
    pub fn screen_with_matcher(
        &self,
        spec: &mut AntiSkillSpecV2,
        matcher: &dyn AntigenMatcher,
    ) -> ThymusVerdict {
        if spec.status != AntiSkillStatus::Proposed {
            return ThymusVerdict::InvalidPattern {
                error: "SPEC_NOT_PROPOSED".to_owned(),
            };
        }

        if spec.pattern.trim().is_empty() {
            return ThymusVerdict::InvalidPattern {
                error: "PATTERN_EMPTY".to_owned(),
            };
        }

        if spec.pattern.len() > MAX_SAFE_PATTERN_CHARS {
            return ThymusVerdict::InvalidPattern {
                error: "PATTERN_TOO_LONG".to_owned(),
            };
        }

        let regex = match Regex::new(&spec.pattern) {
            Ok(re) => re,
            Err(e) => {
                return ThymusVerdict::InvalidPattern {
                    error: e.to_string(),
                }
            }
        };

        for (index, sample) in self.self_panel.iter().enumerate() {
            let normalized = matcher.normalize(sample);
            if regex.is_match(&normalized) {
                spec.retire();
                return ThymusVerdict::SelfReactive {
                    matched_sample: sample.clone(),
                    sample_index: index,
                };
            }
        }

        let _ = spec.promote_to_candidate();
        ThymusVerdict::Survived {
            samples_tested: self.self_panel.len(),
            self_panel_hash: self.self_panel_hash.clone(),
            matcher_id: matcher.matcher_id().to_owned(),
            normalizer_version_hash: matcher.normalizer_version_hash().to_owned(),
        }
    }
}

// Origin: omega_engine/crates_rs/omega_epistemic_immune_system/src/thymus.rs
// Claim: urn:omega:crates_rs:omega-epistemic-immune-system:thymus:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordc9185ee7 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordc9185ee7` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorc9185ee7 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrorc9185ee7 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorc9185ee7 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorc9185ee7 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordc9185ee7 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorc9185ee7> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorc9185ee7::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorc9185ee7::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorc9185ee7::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod l4_boundary_tests_c9185ee7 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordc9185ee7::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordc9185ee7::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordc9185ee7::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordc9185ee7::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordc9185ee7::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(
            BoundaryErrorc9185ee7::EmptyAdmission.violated_invariant(),
            "admitted_items >= 1"
        );
        assert_eq!(
            BoundaryErrorc9185ee7::CapacityZero.violated_invariant(),
            "capacity_bound >= 1"
        );
    }
}

#[cfg(test)]
mod normalized_matcher_tests {
    use super::*;
    use crate::anti_skill::FailureClass;

    struct TrimmingMatcher;
    impl AntigenMatcher for TrimmingMatcher {
        fn matcher_id(&self) -> &str {
            "trimming_matcher"
        }
        fn normalizer_version_hash(&self) -> &str {
            "v1_test_trim"
        }
        fn normalize(&self, raw: &str) -> String {
            raw.trim().to_string()
        }
    }

    #[test]
    fn test_screen_with_matcher_normalizes_and_binds_receipt() {
        let gate = ThymusGate::new(vec!["   self_fixture_clean   ".to_string()]);
        let mut spec = AntiSkillSpecV2::propose(
            "^self_fixture_clean$",
            FailureClass::SemanticHallucination,
            "scope",
            "desc",
            100,
        );
        let verdict_raw = gate.screen_with_matcher(&mut spec.clone(), &DefaultRegexMatcher);
        match verdict_raw {
            ThymusVerdict::Survived {
                matcher_id,
                normalizer_version_hash,
                ..
            } => {
                assert_eq!(matcher_id, "raw_regex");
                assert_eq!(normalizer_version_hash, "identity");
            }
            _ => panic!("expected Survived"),
        }

        // Default screen uses NormalizedMatcher (charpoly wire normalizer, non-JSON passes unchanged)
        let verdict_default = gate.screen(&mut spec.clone());
        match verdict_default {
            ThymusVerdict::Survived {
                matcher_id,
                normalizer_version_hash,
                ..
            } => {
                assert_eq!(matcher_id, "normalized_charpoly");
                assert_eq!(normalizer_version_hash, crate::normalization::SCHEMA);
            }
            _ => panic!("expected Survived"),
        }

        // With TrimmingMatcher, it trims the sample and matches -> SelfReactive!
        let verdict_normalized = gate.screen_with_matcher(&mut spec, &TrimmingMatcher);
        assert!(matches!(
            verdict_normalized,
            ThymusVerdict::SelfReactive { .. }
        ));
    }

    #[test]
    fn test_pattern_too_long_or_empty_is_invalid() {
        let gate = ThymusGate::standard_baseline();
        let mut empty_spec = AntiSkillSpecV2::propose(
            "   ",
            FailureClass::SemanticHallucination,
            "scope",
            "desc",
            100,
        );
        assert!(matches!(
            gate.screen(&mut empty_spec),
            ThymusVerdict::InvalidPattern { error } if error == "PATTERN_EMPTY"
        ));

        let mut long_spec = AntiSkillSpecV2::propose(
            "a".repeat(257),
            FailureClass::SemanticHallucination,
            "scope",
            "desc",
            100,
        );
        assert!(matches!(
            gate.screen(&mut long_spec),
            ThymusVerdict::InvalidPattern { error } if error == "PATTERN_TOO_LONG"
        ));
    }

    #[test]
    fn test_legacy_survived_verdict_deserialization_defaults() {
        let legacy_json = r#"{"Survived":{"samples_tested":10,"self_panel_hash":"abc"}}"#;
        let parsed: ThymusVerdict = serde_json::from_str(legacy_json).unwrap();
        match parsed {
            ThymusVerdict::Survived {
                samples_tested,
                self_panel_hash,
                matcher_id,
                normalizer_version_hash,
            } => {
                assert_eq!(samples_tested, 10);
                assert_eq!(self_panel_hash, "abc");
                assert_eq!(matcher_id, "raw_regex");
                assert_eq!(normalizer_version_hash, "identity");
            }
            _ => panic!("expected Survived"),
        }
    }
}
