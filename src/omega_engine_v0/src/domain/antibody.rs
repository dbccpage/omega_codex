//! Deterministic structural antibody lifecycle (no LLM-generated prose).
//!
//! Lifecycle: capture -> canonical signature -> Rule-of-N deterministic
//! synthesis -> hash-chained append-only registry -> capped injection ->
//! measured effectiveness tracking.
//!
//! Taxonomy harvested from legacy textbooks (`001`, `003`) & `prompt/sieve.rs`:
//! `PREFIX:Category:s{1|2|3|5}:<canonical_key>` with `PREFIX` in
//! `{R, T, N, G, SEC}`. All encodings are length-prefixed canonical bytes
//! (no `HashMap`, no `Debug` formatting, `None` vs empty distinct).
//! AuthorityEffect: None.

use std::collections::BTreeMap;
use std::fmt;

use crate::domain::state::AntibodyRule;
use crate::sha256_hex;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum TrapPrefix {
    Rule,
    Topological,
    Naming,
    Geometric,
    Security,
}

impl TrapPrefix {
    pub fn code(&self) -> &'static str {
        match self {
            TrapPrefix::Rule => "R",
            TrapPrefix::Topological => "T",
            TrapPrefix::Naming => "N",
            TrapPrefix::Geometric => "G",
            TrapPrefix::Security => "SEC",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum TrapSeverity {
    Low = 1,
    Medium = 2,
    High = 3,
    Critical = 5,
}

impl TrapSeverity {
    pub fn value(&self) -> u8 {
        *self as u8
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum AntibodyLifecycle {
    FirstSeen,
    Converging,
    Active,
    Hardened,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum StructuralCheck {
    RequireExplicitAssertBinding,
    RequireDefinednessGuard,
    ForbidMalformedWire,
    ForbidSyntheticPromotion,
    RequireWitnessReplay,
    ForbidAntibodyLeak,
    ForbidSubstringPattern,
}

impl StructuralCheck {
    pub fn as_str(&self) -> &'static str {
        match self {
            StructuralCheck::RequireExplicitAssertBinding => "require_explicit_assert_binding",
            StructuralCheck::RequireDefinednessGuard => "require_definedness_guard",
            StructuralCheck::ForbidMalformedWire => "forbid_malformed_wire",
            StructuralCheck::ForbidSyntheticPromotion => "forbid_synthetic_promotion",
            StructuralCheck::RequireWitnessReplay => "require_witness_replay",
            StructuralCheck::ForbidAntibodyLeak => "forbid_antibody_leak",
            StructuralCheck::ForbidSubstringPattern => "forbid_substring_pattern",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FailureObservation {
    pub prefix: TrapPrefix,
    pub category: String,
    pub severity: TrapSeverity,
    pub canonical_key: String,
    pub checker_id: String,
    pub source_trace_hash: String,
}

fn push_str(buf: &mut Vec<u8>, s: &str) {
    buf.extend_from_slice(&(s.len() as u64).to_be_bytes());
    buf.extend_from_slice(s.as_bytes());
}

/// Deterministic SHA-256 signature over the structural failure key.
pub fn compute_signature(obs: &FailureObservation) -> String {
    let mut buf = Vec::new();
    push_str(&mut buf, "antibody-sig-v1");
    push_str(&mut buf, obs.prefix.code());
    push_str(&mut buf, obs.category.trim());
    buf.push(obs.severity.value());
    push_str(&mut buf, obs.canonical_key.trim());
    push_str(&mut buf, obs.checker_id.trim());
    sha256_hex(&buf)
}

/// Code-owned constraint mapping (never freeform LLM text).
pub fn deterministic_constraint(
    prefix: TrapPrefix,
    category: &str,
) -> (StructuralCheck, &'static str) {
    match (prefix, category) {
        (TrapPrefix::Rule, "UnboundClaim") => (
            StructuralCheck::RequireExplicitAssertBinding,
            "Reject candidate promotion unless an explicit ASSERT <claim_id> line binds the verified claim.",
        ),
        (TrapPrefix::Rule, "DomainViolation") | (TrapPrefix::Rule, "Definedness") => (
            StructuralCheck::RequireDefinednessGuard,
            "Check denominator and domain definedness before simplifying any symbolic expression.",
        ),
        (TrapPrefix::Rule, "SyntaxFailure") => (
            StructuralCheck::ForbidMalformedWire,
            "Reject malformed wire packets and missing required format lines before verification.",
        ),
        (TrapPrefix::Security, "AuthoritySpoof") => (
            StructuralCheck::ForbidSyntheticPromotion,
            "Block synthetic checker results and unverified assertions from reaching Verified status.",
        ),
        (TrapPrefix::Security, "LeakAttempt") => (
            StructuralCheck::ForbidAntibodyLeak,
            "Refuse any constructor prompt containing an active antibody definition substring.",
        ),
        (TrapPrefix::Geometric, "CountermodelHit") | (TrapPrefix::Topological, "H1Obstruction") => (
            StructuralCheck::RequireWitnessReplay,
            "Replay every claimed counterexample or obstruction witness on the host checker before rejecting.",
        ),
        _ => (
            StructuralCheck::ForbidSubstringPattern,
            "Check structural premises against the host checker before accepting any candidate claim.",
        ),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AntibodyEntry {
    pub signature_id: String,
    pub label: String,
    pub prefix: TrapPrefix,
    pub category: String,
    pub severity: TrapSeverity,
    pub canonical_key: String,
    pub checker_id: String,
    pub frequency: u64,
    pub lifecycle: AntibodyLifecycle,
    pub check: StructuralCheck,
    pub constraint_text: String,
    pub source_trace_hashes: Vec<String>,
    pub hits_blocked: u64,
    pub false_positives_on_clean_controls: u64,
    pub recurrence_after_activation: u64,
    pub prev_entry_sha256: String,
    pub entry_sha256: String,
}

impl AntibodyEntry {
    pub fn to_antibody_rule(&self) -> AntibodyRule {
        AntibodyRule {
            id: format!("AB-{}", &self.signature_id[..12]),
            definition: format!("[{}] {}", self.label, self.constraint_text),
        }
    }

    fn compute_hash(&self) -> String {
        let mut buf = Vec::new();
        push_str(&mut buf, "antibody-entry-v1");
        push_str(&mut buf, &self.signature_id);
        push_str(&mut buf, &self.label);
        push_str(&mut buf, self.prefix.code());
        push_str(&mut buf, &self.category);
        buf.push(self.severity.value());
        push_str(&mut buf, &self.canonical_key);
        push_str(&mut buf, &self.checker_id);
        buf.extend_from_slice(&self.frequency.to_be_bytes());
        buf.push(self.lifecycle as u8);
        push_str(&mut buf, self.check.as_str());
        push_str(&mut buf, &self.constraint_text);
        buf.extend_from_slice(&(self.source_trace_hashes.len() as u64).to_be_bytes());
        for h in &self.source_trace_hashes {
            push_str(&mut buf, h);
        }
        buf.extend_from_slice(&self.hits_blocked.to_be_bytes());
        buf.extend_from_slice(&self.false_positives_on_clean_controls.to_be_bytes());
        buf.extend_from_slice(&self.recurrence_after_activation.to_be_bytes());
        push_str(&mut buf, &self.prev_entry_sha256);
        sha256_hex(&buf)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RegistryRefusal {
    TailTruncation {
        expected_count: u64,
        observed_count: u64,
    },
    HeadDigestMismatch {
        expected: String,
        observed: String,
    },
    ChainBroken {
        index: usize,
    },
}

impl fmt::Display for RegistryRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ANTIBODY_REGISTRY_REFUSAL: {self:?}")
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegistryHead {
    pub entry_count: u64,
    pub head_sha256: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AntibodyLedger {
    entries: Vec<AntibodyEntry>,
    by_sig: BTreeMap<String, usize>,
}

pub const GENESIS_PREV_HASH: &str = "GENESIS";

impl AntibodyLedger {
    pub fn new() -> Self {
        Self::default()
    }

    /// Observe a host-verified failure and deterministically update/append the
    /// antibody ledger using Rule-of-N (`N=1` for Critical, `N=2` otherwise).
    pub fn record_observation(&mut self, obs: FailureObservation) -> &AntibodyEntry {
        let sig = compute_signature(&obs);
        let threshold: u64 = if obs.severity == TrapSeverity::Critical {
            1
        } else {
            2
        };
        let prev_hash = self
            .entries
            .last()
            .map(|e| e.entry_sha256.clone())
            .unwrap_or_else(|| GENESIS_PREV_HASH.to_string());

        let (frequency, lifecycle, check, constraint_text, mut hashes, hits_blocked, fp, recur) =
            if let Some(&idx) = self.by_sig.get(&sig) {
                let existing = &self.entries[idx];
                let freq = existing.frequency.saturating_add(1);
                let mut h = existing.source_trace_hashes.clone();
                if !h.contains(&obs.source_trace_hash) {
                    h.push(obs.source_trace_hash.clone());
                }
                let was_active = matches!(
                    existing.lifecycle,
                    AntibodyLifecycle::Active | AntibodyLifecycle::Hardened
                );
                let lc = if existing.lifecycle == AntibodyLifecycle::Hardened {
                    AntibodyLifecycle::Hardened
                } else if freq >= threshold {
                    AntibodyLifecycle::Active
                } else {
                    AntibodyLifecycle::Converging
                };
                let r = if was_active {
                    existing.recurrence_after_activation.saturating_add(1)
                } else {
                    existing.recurrence_after_activation
                };
                (
                    freq,
                    lc,
                    existing.check,
                    existing.constraint_text.clone(),
                    h,
                    existing.hits_blocked,
                    existing.false_positives_on_clean_controls,
                    r,
                )
            } else {
                let (chk, txt) = deterministic_constraint(obs.prefix, obs.category.trim());
                let lc = if threshold == 1 {
                    AntibodyLifecycle::Active
                } else {
                    AntibodyLifecycle::FirstSeen
                };
                (
                    1,
                    lc,
                    chk,
                    txt.to_string(),
                    vec![obs.source_trace_hash.clone()],
                    0,
                    0,
                    0,
                )
            };

        hashes.sort();
        let label = format!(
            "{}:{}:s{}",
            obs.prefix.code(),
            obs.category.trim(),
            obs.severity.value()
        );
        let mut entry = AntibodyEntry {
            signature_id: sig.clone(),
            label,
            prefix: obs.prefix,
            category: obs.category.trim().to_string(),
            severity: obs.severity,
            canonical_key: obs.canonical_key.trim().to_string(),
            checker_id: obs.checker_id.trim().to_string(),
            frequency,
            lifecycle,
            check,
            constraint_text,
            source_trace_hashes: hashes,
            hits_blocked,
            false_positives_on_clean_controls: fp,
            recurrence_after_activation: recur,
            prev_entry_sha256: prev_hash,
            entry_sha256: String::new(),
        };
        entry.entry_sha256 = entry.compute_hash();
        let idx = self.entries.len();
        self.entries.push(entry);
        self.by_sig.insert(sig, idx);
        &self.entries[idx]
    }

    pub fn head(&self) -> RegistryHead {
        RegistryHead {
            entry_count: self.entries.len() as u64,
            head_sha256: self
                .entries
                .last()
                .map(|e| e.entry_sha256.clone())
                .unwrap_or_else(|| GENESIS_PREV_HASH.to_string()),
        }
    }

    pub fn verify_chain(&self, expected: &RegistryHead) -> Result<(), RegistryRefusal> {
        let obs_count = self.entries.len() as u64;
        if obs_count < expected.entry_count {
            return Err(RegistryRefusal::TailTruncation {
                expected_count: expected.entry_count,
                observed_count: obs_count,
            });
        }
        let mut prev = GENESIS_PREV_HASH.to_string();
        for (i, e) in self.entries.iter().enumerate() {
            if e.prev_entry_sha256 != prev || e.entry_sha256 != e.compute_hash() {
                return Err(RegistryRefusal::ChainBroken { index: i });
            }
            prev = e.entry_sha256.clone();
        }
        if obs_count == expected.entry_count && prev != expected.head_sha256 {
            return Err(RegistryRefusal::HeadDigestMismatch {
                expected: expected.head_sha256.clone(),
                observed: prev,
            });
        }
        Ok(())
    }

    pub fn entries(&self) -> &[AntibodyEntry] {
        &self.entries
    }

    /// Deterministically select up to `cap` active antibodies, ordered by
    /// `(severity desc, frequency desc, signature_id asc)`.
    pub fn active_capped(&self, cap: usize) -> Vec<AntibodyRule> {
        let mut latest: Vec<&AntibodyEntry> = self
            .by_sig
            .values()
            .map(|&idx| &self.entries[idx])
            .filter(|e| {
                matches!(
                    e.lifecycle,
                    AntibodyLifecycle::Active | AntibodyLifecycle::Hardened
                )
            })
            .collect();
        latest.sort_by(|a, b| {
            b.severity
                .value()
                .cmp(&a.severity.value())
                .then_with(|| b.frequency.cmp(&a.frequency))
                .then_with(|| a.signature_id.cmp(&b.signature_id))
        });
        latest
            .into_iter()
            .take(cap)
            .map(|e| e.to_antibody_rule())
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rule_of_n_and_chain_integrity() {
        let mut reg = AntibodyLedger::new();
        let obs = FailureObservation {
            prefix: TrapPrefix::Rule,
            category: "UnboundClaim".into(),
            severity: TrapSeverity::High,
            canonical_key: "missing_assert".into(),
            checker_id: "rational_identity".into(),
            source_trace_hash: "h1".into(),
        };
        let e1 = reg.record_observation(obs.clone());
        assert_eq!(e1.lifecycle, AntibodyLifecycle::FirstSeen);
        assert!(reg.active_capped(5).is_empty());

        let e2 = reg.record_observation(FailureObservation {
            source_trace_hash: "h2".into(),
            ..obs
        });
        assert_eq!(e2.lifecycle, AntibodyLifecycle::Active);
        assert_eq!(reg.active_capped(5).len(), 1);

        let head = reg.head();
        assert!(reg.verify_chain(&head).is_ok());

        let truncated = RegistryHead {
            entry_count: head.entry_count + 1,
            head_sha256: head.head_sha256.clone(),
        };
        assert!(matches!(
            reg.verify_chain(&truncated),
            Err(RegistryRefusal::TailTruncation { .. })
        ));
    }
}

// ---------------------------------------------------------------------------
// Slice 3 gap completion: 3-source miner candidates + 5-rule host candidate terms.
//
// Landed Stage 6 (`app::immune`) mines host outcomes only. Neon's spec adds
// Prompt / Response / Trace sources and a host candidate-terms gate before a mined
// candidate may enter the ledger as an active rule. Candidates are data, not
// authority: terms checking is deterministic, diagnostic-only candidates never
// activate, and a candidate whose pattern matches a verified operon (negative
// control) is refused — an antibody must not block known-good work.
// AuthorityEffect: None.
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum MiningSource {
    Prompt,
    Response,
    Trace,
}

impl MiningSource {
    pub fn as_str(&self) -> &'static str {
        match self {
            MiningSource::Prompt => "prompt",
            MiningSource::Response => "response",
            MiningSource::Trace => "trace",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AntibodyCandidate {
    pub source: MiningSource,
    pub observation: FailureObservation,
    /// Full definition text (rule 2); bare labels are refused.
    pub definition: String,
    /// Exact structural token the candidate claims to detect.
    pub pattern_token: String,
    /// Sample the pattern must match (rule 3, positive control).
    pub positive_sample: String,
    /// Hash of the source record the candidate was mined from (rules 1, 4).
    pub provenance_sha256: String,
    /// Diagnostic findings are recorded, never activated (rule 5).
    pub diagnostic_only: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CandidateTermsRefusal {
    /// Rule 1: provenance missing or not among known custody hashes.
    ProvenanceUnknown,
    /// Rule 2: definition text absent/trivial.
    DefinitionIncomplete,
    /// Rule 3a: pattern does not match its own positive sample.
    PositiveControlFailed,
    /// Rule 3b: pattern matches a verified operon (would block good work).
    NegativeControlFailed,
    /// Rule 4: source trace hash on the observation disagrees with provenance.
    CustodyMismatch,
    /// Rule 5: diagnostic-only candidate may not activate.
    DiagnosticOnly,
}

impl fmt::Display for CandidateTermsRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ANTIBODY_CANDIDATE_TERMS_REFUSAL: {self:?}")
    }
}

fn token_present(haystack: &str, token: &str) -> bool {
    !token.is_empty()
        && haystack
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '-'))
            .any(|t| t == token)
}

/// 5-rule host candidate-terms gate. `known_custody_hashes` are trace hashes the
/// host actually recorded; `verified_operon_texts` are negative controls.
pub fn check_candidate_terms(
    candidate: &AntibodyCandidate,
    known_custody_hashes: &[String],
    verified_operon_texts: &[String],
) -> Result<(), CandidateTermsRefusal> {
    // Rule 5 first: diagnostic fence is absolute.
    if candidate.diagnostic_only {
        return Err(CandidateTermsRefusal::DiagnosticOnly);
    }
    // Rule 1: provenance must be a custody hash the host knows.
    if candidate.provenance_sha256.trim().is_empty()
        || !known_custody_hashes
            .iter()
            .any(|h| h == &candidate.provenance_sha256)
    {
        return Err(CandidateTermsRefusal::ProvenanceUnknown);
    }
    // Rule 4: immutable custody — observation must name the same source.
    if candidate.observation.source_trace_hash != candidate.provenance_sha256 {
        return Err(CandidateTermsRefusal::CustodyMismatch);
    }
    // Rule 2: full definition text, not a bare label.
    if candidate.definition.trim().len() < 40 {
        return Err(CandidateTermsRefusal::DefinitionIncomplete);
    }
    // Rule 3: positive match, negative control clean.
    if !token_present(&candidate.positive_sample, &candidate.pattern_token) {
        return Err(CandidateTermsRefusal::PositiveControlFailed);
    }
    if verified_operon_texts
        .iter()
        .any(|t| token_present(t, &candidate.pattern_token))
    {
        return Err(CandidateTermsRefusal::NegativeControlFailed);
    }
    Ok(())
}

impl AntibodyLedger {
    /// Check a mined candidate against the 5-rule terms, then record it.
    /// Refused candidates leave the ledger untouched.
    pub fn record_candidate(
        &mut self,
        candidate: &AntibodyCandidate,
        known_custody_hashes: &[String],
        verified_operon_texts: &[String],
    ) -> Result<&AntibodyEntry, CandidateTermsRefusal> {
        check_candidate_terms(candidate, known_custody_hashes, verified_operon_texts)?;
        Ok(self.record_observation(candidate.observation.clone()))
    }
}
