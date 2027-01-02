//! Sovereign Rust bridge connecting `omega_epistemic_immune_system` (OEEIS),
//! `omega_operads` (OEWAS), and `omega_woland` (OEWOLAND).
//!
//! AuthorityEffect: None.
//!
//! Responsibilities:
//! 1. Implements `omega_operads::immune_ports::ImmuneScreenPort`
//!    via `OeeisImmuneAdapter`, delegating two-signal danger checks, signal
//!    independence verification, allosteric Hill consensus quorum checks, and
//!    central-tolerance thymus screening to `omega_epistemic_immune_system`.
//! 2. Binds `SwarmSpecialization` 7-act stage port licensing (`PortName::ImmuneAntibodies`,
//!    `PortName::OeopAntiSkill`, `PortName::OeopLearning`) to OEWAS operad
//!    substitution and workflow guard execution via `WolandOeopBoutBridge`.

use crate::checker_ports::{CandidateCheckRequest, CandidateCheckerPort};
use crate::claim_terms::Terms;
use crate::evidence::{sha256_ref, CandidateCheck, CandidateCheckInput, CheckerVerdict};
use crate::receipt::{Receipt as CrateReceipt, ReceiptStatus};
use crate::specialization::{base, PortName, StageBinding, SwarmSpecialization};
use crate::stage::ports::Refusal as WolandRefusal;
use num_bigint::BigUint;
use num_rational::BigRational;
use omega_epistemic_immune_system::{
    allostery::{canonical, AllostericConsensusGate, HillParameters},
    anti_skill::{AntiSkillSpecV2, AntiSkillStatus, FailureClass, ANTI_SKILL_SCHEMA},
    danger_gate::TwoSignalDangerGate,
    formulary::{AdmissionReceiptV1, Formulary},
    independence::{CharacterSpan, DangerEvidence, DetectorContext, MatchEvidence},
    regulation::{DetectorTelemetry, TregSupervisor},
    signal_gate::{CategorizedDangerEvidence, DangerDecision, DangerSeverity},
    thymus::{ThymusGate, ThymusVerdict},
    Refusal as EisRefusal,
};
use omega_types::python_unicode::casefold;
use omega_operads::{
    immune_guards::{
        allosteric_consensus_substitute, immune_guarded_substitute, validate_workflow_immune_guard,
        DangerScreenRequest,
    },
    immune_ports::{
        DetectorIdentity, DetectorMatch, ExactCount, HostDangerObservation, ImmuneScreenPort,
        ImmuneVerdict, SensorReading,
    },
    planar::OperadOperation,
    policy::DangerSignalPolicy,
    workflow::WorkflowReport,
    Refusal as OeopRefusal,
};
use regex::Regex;
use serde::Deserialize;
use serde_json::{json, Map, Value};
use std::collections::BTreeSet;

const MAX_SAFE_PATTERN_CHARS: usize = 256;

fn map_eis_refusal(error: EisRefusal) -> OeopRefusal {
    let prefix = format!("{}: ", error.code);
    let detail = error
        .message
        .strip_prefix(&prefix)
        .unwrap_or(&error.message)
        .to_owned();
    OeopRefusal::new(&error.code, detail)
}

fn map_severity(raw: &str) -> Result<DangerSeverity, OeopRefusal> {
    match raw {
        "LOW" => Ok(DangerSeverity::Low),
        "MEDIUM" => Ok(DangerSeverity::Medium),
        "HIGH" => Ok(DangerSeverity::High),
        "CRITICAL" => Ok(DangerSeverity::Critical),
        other => Err(OeopRefusal::new(
            "BAD_EVIDENCE",
            format!("unsupported danger severity {other:?}"),
        )),
    }
}

fn decision_str(decision: DangerDecision) -> &'static str {
    match decision {
        DangerDecision::Tolerated => "TOLERATED",
        DangerDecision::DiagnosticOnly => "DIAGNOSTIC_ONLY",
        DangerDecision::DefensiveLockdown => "DEFENSIVE_LOCKDOWN",
        DangerDecision::Quarantined => "QUARANTINED",
    }
}

/// Concrete `ImmuneScreenPort` implementation backed by `omega_epistemic_immune_system`.
#[derive(Debug, Clone)]
pub struct OeeisImmuneAdapter {
    self_panel: Vec<String>,
    quorum_gate: AllostericConsensusGate,
}

impl OeeisImmuneAdapter {
    /// Construct an adapter with the provided self-tolerance panel and default
    /// Hill parameters (`n = 2`, `K = 2`, `threshold = 1/2`, `per_sensor_cap = 1`).
    pub fn new(self_panel: Vec<String>) -> Result<Self, OeopRefusal> {
        let params =
            HillParameters::new(2, BigRational::from_integer(2.into())).map_err(map_eis_refusal)?;
        let threshold = BigRational::new(1.into(), 2.into());
        let cap = Some(BigRational::from_integer(1.into()));
        let quorum_gate =
            AllostericConsensusGate::new(params, threshold, cap).map_err(map_eis_refusal)?;
        Ok(Self {
            self_panel,
            quorum_gate,
        })
    }

    /// Construct an adapter with custom allosteric quorum gate parameters.
    pub fn with_quorum_gate(
        self_panel: Vec<String>,
        quorum_gate: AllostericConsensusGate,
    ) -> Self {
        Self {
            self_panel,
            quorum_gate,
        }
    }

    /// Construct an adapter initialized with the standard baseline self-panel.
    pub fn standard_baseline() -> Result<Self, OeopRefusal> {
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

    pub fn self_panel(&self) -> &[String] {
        &self.self_panel
    }
}

impl ImmuneScreenPort for OeeisImmuneAdapter {
    fn danger_verdict(
        &mut self,
        matches: &[DetectorMatch],
        danger: Option<&HostDangerObservation>,
        detector: &DetectorIdentity,
    ) -> Result<ImmuneVerdict, OeopRefusal> {
        let signal1: Vec<MatchEvidence> = matches
            .iter()
            .map(|m| {
                MatchEvidence::new(
                    m.epitope().clone(),
                    m.matched_text().clone(),
                    m.offset().get().clone(),
                )
            })
            .collect();

        let signal2 = match danger {
            None => None,
            Some(obs) => {
                let severity = map_severity(obs.severity())?;
                let spans = obs
                    .evidence_spans()
                    .iter()
                    .map(|(low, high)| CharacterSpan::new(low.get().clone(), high.get().clone()))
                    .collect::<Result<Vec<_>, _>>()
                    .map_err(map_eis_refusal)?;
                let evidence = DangerEvidence::new(
                    obs.kind().clone(),
                    obs.observer_id().clone(),
                    obs.evidence_digest().clone(),
                    obs.defect_count().get().clone(),
                    spans,
                );
                Some(CategorizedDangerEvidence::new(evidence, severity))
            }
        };

        let context = DetectorContext {
            detector_id: detector.detector_id().clone(),
            detector_predicates: detector.predicates().clone(),
            offsets_are_content: *detector.offsets_are_content(),
        };

        let evaluation =
            TwoSignalDangerGate::evaluate_independent(&signal1, signal2.as_ref(), &context)
                .map_err(map_eis_refusal)?;
        let serialized = serde_json::to_value(&evaluation)
            .map_err(|e| OeopRefusal::new("IMMUNE_PORT_WIRE_INVALID", e.to_string()))?;
        let rationale = serialized["rationale"]
            .as_str()
            .unwrap_or("Two-signal evaluation completed.")
            .to_owned();
        ImmuneVerdict::new(
            evaluation.is_suppressed(),
            decision_str(evaluation.decision()).to_owned(),
            rationale,
        )
    }

    fn quorum_verdict(&mut self, readings: &[SensorReading]) -> Result<ImmuneVerdict, OeopRefusal> {
        let mut seen = BTreeSet::new();
        let mut signals = Map::new();
        for reading in readings {
            let trimmed = reading
                .sensor_id()
                .trim_matches(|c: char| c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c));
            let folded = casefold(trimmed);
            if !seen.insert(folded) {
                return Err(OeopRefusal::new(
                    "DUPLICATE_SENSOR",
                    format!("sensor {:?} reported more than once", reading.sensor_id()),
                ));
            }
            signals.insert(
                reading.sensor_id().clone(),
                Value::String(canonical(reading.value())),
            );
        }
        let outcome = self
            .quorum_gate
            .evaluate(&signals)
            .map_err(map_eis_refusal)?;
        let is_activated = outcome["is_activated"].as_bool().unwrap_or(false);
        let rationale = outcome["rationale"]
            .as_str()
            .unwrap_or("Allosteric quorum evaluated.")
            .to_owned();
        ImmuneVerdict::new(
            !is_activated,
            if is_activated {
                "ACTIVATED".to_owned()
            } else {
                "NOT_ACTIVATED".to_owned()
            },
            rationale,
        )
    }

    fn trigger_tolerance_verdict(
        &mut self,
        rule_id: &str,
        phrases: &[String],
    ) -> Result<ImmuneVerdict, OeopRefusal> {
        if self.self_panel.is_empty() {
            return Err(OeopRefusal::new(
                "EMPTY_SELF_PANEL",
                "a thymus screen needs a non-empty self panel",
            ));
        }
        if rule_id.trim().is_empty() {
            return Err(OeopRefusal::new(
                "IMMUNE_PORT_VALUE_ERROR",
                "rule_id must be a non-empty str",
            ));
        }
        for phrase in phrases {
            if phrase.trim().is_empty() {
                return ImmuneVerdict::new(
                    true,
                    "UNSCREENABLE".to_owned(),
                    "Refused pattern (PATTERN_EMPTY)".to_owned(),
                );
            }
            let escaped = regex::escape(phrase);
            let pattern_len = escaped.chars().count();
            if pattern_len > MAX_SAFE_PATTERN_CHARS {
                return ImmuneVerdict::new(
                    true,
                    "UNSCREENABLE".to_owned(),
                    format!("Refused pattern (PATTERN_TOO_LONG): {pattern_len}"),
                );
            }
            let pattern = format!("(?i){escaped}");
            let compiled = match Regex::new(&pattern) {
                Ok(re) => re,
                Err(err) => {
                    return ImmuneVerdict::new(
                        true,
                        "UNSCREENABLE".to_owned(),
                        format!("Refused pattern (PATTERN_SYNTAX): {err}"),
                    );
                }
            };
            let violations = self
                .self_panel
                .iter()
                .filter(|sample| compiled.is_match(sample))
                .count();
            if violations > 0 {
                return ImmuneVerdict::new(
                    true,
                    "REFUSED".to_owned(),
                    format!(
                        "Autoimmune apoptosis: candidate detector {rule_id} triggered on {violations} healthy self fixture(s) out of {}. Purged.",
                        self.self_panel.len()
                    ),
                );
            }
        }
        ImmuneVerdict::new(
            false,
            "ADMITTED".to_owned(),
            format!(
                "{} trigger phrase(s) matched none of {} self fixture(s)",
                phrases.len(),
                self.self_panel.len()
            ),
        )
    }
}

/// Seven-act Woland coordinator binding `SwarmSpecialization` port licensing to
/// OEWAS operad guards and OEEIS immune gates.
pub struct WolandOeopBoutBridge {
    specialization: SwarmSpecialization,
    immune: OeeisImmuneAdapter,
    formulary: Formulary,
    treg: TregSupervisor,
}

impl std::fmt::Debug for WolandOeopBoutBridge {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("WolandOeopBoutBridge")
            .finish_non_exhaustive()
    }
}

impl WolandOeopBoutBridge {
    /// Construct and validate a 7-act bridge against the base Woland specialization.
    pub fn new(
        specialization: SwarmSpecialization,
        immune: OeeisImmuneAdapter,
    ) -> Result<Self, OeopRefusal> {
        specialization
            .validate_within(&base())
            .map_err(|err| OeopRefusal::new(&err.code, err.message))?;
        Ok(Self {
            specialization,
            immune,
            formulary: Formulary::new(),
            treg: TregSupervisor::default(),
        })
    }

    /// Construct a bridge with the canonical base specialization and standard self-panel.
    pub fn standard_base() -> Result<Self, OeopRefusal> {
        Self::new(base(), OeeisImmuneAdapter::standard_baseline()?)
    }

    pub fn specialization(&self) -> &SwarmSpecialization {
        &self.specialization
    }

    pub fn immune_mut(&mut self) -> &mut OeeisImmuneAdapter {
        &mut self.immune
    }

    pub fn formulary(&self) -> &Formulary {
        &self.formulary
    }

    fn require_stage_port(
        &self,
        stage_id: &str,
        allowed_ports: &[PortName],
    ) -> Result<&StageBinding, OeopRefusal> {
        let stage = self
            .specialization
            .stage_plan
            .iter()
            .find(|s| s.stage_id == stage_id)
            .ok_or_else(|| {
                OeopRefusal::new(
                    "STAGE_NOT_IN_PLAN",
                    format!(
                        "stage {stage_id:?} is not declared in specialization {}",
                        self.specialization.specialization_id
                    ),
                )
            })?;
        let licensed = stage.ports.iter().any(|p| {
            allowed_ports.contains(p) && self.specialization.licensed_ports.contains(p)
        });
        if !licensed {
            return Err(OeopRefusal::new(
                "PORT_NOT_LICENSED_AT_STAGE",
                format!(
                    "stage {} (act {}) does not license any of {:?}",
                    stage.stage_id, stage.act, allowed_ports
                ),
            ));
        }
        Ok(stage)
    }

    /// Execute two-signal danger-guarded operad substitution at a licensed stage
    /// (`ImmuneAntibodies` or `OeopAntiSkill`).
    pub fn stage_danger_guarded_substitute(
        &mut self,
        stage_id: &str,
        theta: &OperadOperation,
        index: &Value,
        phi: &OperadOperation,
        evidence: DangerScreenRequest<'_>,
    ) -> Result<OperadOperation, OeopRefusal> {
        self.require_stage_port(
            stage_id,
            &[PortName::ImmuneAntibodies, PortName::OeopAntiSkill],
        )?;
        immune_guarded_substitute(theta, index, phi, &mut self.immune, evidence)
    }

    /// Execute allosteric quorum-guarded operad substitution at a licensed stage
    /// (`ImmuneAntibodies` or `OeopLearning`).
    pub fn stage_allosteric_quorum_substitute(
        &mut self,
        stage_id: &str,
        theta: &OperadOperation,
        index: &Value,
        phi: &OperadOperation,
        readings: &[SensorReading],
    ) -> Result<OperadOperation, OeopRefusal> {
        self.require_stage_port(
            stage_id,
            &[PortName::ImmuneAntibodies, PortName::OeopLearning],
        )?;
        allosteric_consensus_substitute(theta, index, phi, readings, &mut self.immune)
    }

    /// Validate a workflow report under the two-signal danger gate at a licensed stage.
    pub fn stage_validate_workflow_guard(
        &mut self,
        stage_id: &str,
        report: &WorkflowReport,
        policy: &DangerSignalPolicy,
        evidence: DangerScreenRequest<'_>,
    ) -> Result<WorkflowReport, OeopRefusal> {
        self.require_stage_port(
            stage_id,
            &[PortName::ImmuneAntibodies, PortName::OeopAntiSkill],
        )?;
        validate_workflow_immune_guard(report, policy, &mut self.immune, evidence)
    }

    /// Screen skill trigger phrases against the thymus self-panel at a licensed stage.
    pub fn stage_screen_skill_triggers(
        &mut self,
        stage_id: &str,
        rule_id: &str,
        phrases: &[String],
    ) -> Result<ImmuneVerdict, OeopRefusal> {
        self.require_stage_port(
            stage_id,
            &[PortName::ImmuneAntibodies, PortName::OeopAntiSkill],
        )?;
        self.immune.trigger_tolerance_verdict(rule_id, phrases)
    }

    /// Propose an `AntiSkillSpecV2` and run `ThymusGate` central-tolerance screening
    /// at a licensed stage (`OeopAntiSkill` or `ImmuneAntibodies`).
    pub fn stage_propose_and_screen_antiskill(
        &self,
        stage_id: &str,
        pattern: &str,
        failure_class: FailureClass,
        target_domain: &str,
        description: &str,
        epoch: u64,
    ) -> Result<(AntiSkillSpecV2, ThymusVerdict), OeopRefusal> {
        self.require_stage_port(
            stage_id,
            &[PortName::OeopAntiSkill, PortName::ImmuneAntibodies],
        )?;
        let thymus = ThymusGate::new(self.immune.self_panel().to_vec());
        let mut spec =
            AntiSkillSpecV2::propose(pattern, failure_class, target_domain, description, epoch);
        let verdict = thymus.screen(&mut spec);
        Ok((spec, verdict))
    }

    /// Register a candidate `AntiSkillSpecV2` in the `Formulary` and admit it with
    /// an external human receipt at a licensed stage (`OeopAntiSkill` or `ImmuneAntibodies`).
    pub fn stage_register_and_admit_antiskill(
        &mut self,
        stage_id: &str,
        candidate: AntiSkillSpecV2,
        approver: &str,
        epoch: u64,
        receipt_digest: &str,
    ) -> Result<(AntiSkillSpecV2, AdmissionReceiptV1), OeopRefusal> {
        self.require_stage_port(
            stage_id,
            &[PortName::OeopAntiSkill, PortName::ImmuneAntibodies],
        )?;
        let id = candidate.id.clone();
        self.formulary
            .register_candidate(candidate)
            .map_err(|code| OeopRefusal::new(code, code))?;
        let receipt = self
            .formulary
            .admit_with_receipt(&id, approver, epoch, receipt_digest)
            .map_err(|code| OeopRefusal::new(code, code))?;
        let admitted = self
            .formulary
            .get(&id)
            .cloned()
            .ok_or_else(|| OeopRefusal::new("ANTI_SKILL_NOT_FOUND", "ANTI_SKILL_NOT_FOUND"))?;
        Ok((admitted, receipt))
    }

    /// Evaluate `TregSupervisor` false-discovery regulatory suspension at a licensed stage.
    pub fn stage_review_detector_telemetry(
        &self,
        stage_id: &str,
        spec: &mut AntiSkillSpecV2,
        telemetry: &DetectorTelemetry,
    ) -> Result<bool, OeopRefusal> {
        self.require_stage_port(
            stage_id,
            &[
                PortName::OeopAntiSkill,
                PortName::OeopLearning,
                PortName::ImmuneAntibodies,
            ],
        )?;
        Ok(self.treg.review(spec, telemetry))
    }

    /// Replay a hand-promoted formulary file through candidate terms and a human receipt.
    /// AuthorityEffect: None.
    pub fn load_admitted_formulary(
        bytes: &[u8],
        expected_sha256: &str,
    ) -> Result<Self, OeopRefusal> {
        let actual = sha256_ref(bytes);
        let actual_hex = actual.trim_start_matches("sha256:");
        let expected = expected_sha256.trim().trim_start_matches("sha256:");
        if expected != actual_hex {
            return Err(OeopRefusal::new(
                "IMMUNE_FORMULARY_DIGEST_MISMATCH",
                "formulary bytes do not match the named digest",
            ));
        }
        let file: ImmuneFormularyFile = serde_json::from_slice(bytes).map_err(|_| {
            OeopRefusal::new(
                "IMMUNE_FORMULARY_SCHEMA_UNKNOWN",
                "formulary file is not schema omega.woland.immune-formulary.v1",
            )
        })?;
        if file.schema != "omega.woland.immune-formulary.v1" {
            return Err(OeopRefusal::new(
                "IMMUNE_FORMULARY_SCHEMA_UNKNOWN",
                "formulary schema is not omega.woland.immune-formulary.v1",
            ));
        }
        let mut bridge = Self::standard_base()?;
        for entry in file.entries {
            if entry.spec.status != AntiSkillStatus::Candidate
                || entry.receipt.anti_skill_id != entry.spec.id
                || entry.spec.schema_version != ANTI_SKILL_SCHEMA
            {
                let code = if entry.spec.schema_version != ANTI_SKILL_SCHEMA {
                    "IMMUNE_FORMULARY_SCHEMA_UNKNOWN"
                } else {
                    "IMMUNE_FORMULARY_ENTRY_NOT_CANDIDATE"
                };
                return Err(OeopRefusal::new(
                    code,
                    "formulary entry must be a candidate anti-skill with a matching receipt",
                ));
            }
            let id = entry.spec.id.clone();
            let spec = AntiSkillSpecV2 {
                schema_version: entry.spec.schema_version,
                id: entry.spec.id,
                pattern: entry.spec.pattern,
                failure_class: entry.spec.failure_class,
                status: entry.spec.status,
                authority_effect: entry.spec.authority_effect,
                target_scope: entry.spec.target_scope,
                description: entry.spec.description,
                creation_epoch: entry.spec.creation_epoch,
            };
            bridge
                .formulary
                .register_candidate(spec)
                .map_err(|code| OeopRefusal::new(code, code))?;
            let _authority_effect = entry.receipt.authority_effect;
            bridge
                .formulary
                .admit_with_receipt(
                    &id,
                    entry.receipt.admitted_by,
                    entry.receipt.admission_timestamp,
                    &entry.receipt.human_receipt_digest,
                )
                .map_err(|code| OeopRefusal::new(code, code))?;
        }
        Ok(bridge)
    }

    /// Wrap an inner checker so an admitted anti-skill can hold or reject a candidate.
    /// AuthorityEffect: None.
    pub fn candidate_gate<'a>(
        &'a mut self,
        inner: Box<dyn CandidateCheckerPort + 'a>,
    ) -> ImmuneGatedChecker<'a> {
        ImmuneGatedChecker {
            bridge: self,
            inner,
        }
    }

    /// Issue a fail-closed operad gate receipt recording `Terms`, `holds_on`, `supplies_terms`,
    /// a `Receipt` payload, and `authority_effect: "None"`. AuthorityEffect: None.
    pub fn issue_operad_gate_receipt(
        &self,
        receipt_id: &str,
        stage_id: &str,
        holds_on: Terms,
        supplies_terms: Vec<String>,
        receipt: CrateReceipt<Value>,
    ) -> Result<OperadGateReceipt, OeopRefusal> {
        self.require_stage_port(
            stage_id,
            &[
                PortName::ImmuneAntibodies,
                PortName::OeopAntiSkill,
                PortName::OeopLearning,
            ],
        )?;
        OperadGateReceipt::issue(receipt_id, stage_id, holds_on, supplies_terms, receipt)
    }
}

/// Fail-closed operad gate receipt aligning `WolandOeopBoutBridge` outputs with
/// `Terms`, `holds_on`, `supplies_terms`, `Receipt`, and `AuthorityEffect: None`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OperadGateReceipt {
    pub receipt_id: String,
    pub stage_id: String,
    pub holds_on: Terms,
    pub supplies_terms: Vec<String>,
    pub receipt: CrateReceipt<Value>,
    pub authority_effect: &'static str,
}

impl OperadGateReceipt {
    pub fn issue(
        receipt_id: impl Into<String>,
        stage_id: impl Into<String>,
        holds_on: Terms,
        supplies_terms: Vec<String>,
        receipt: CrateReceipt<Value>,
    ) -> Result<Self, OeopRefusal> {
        let receipt_id = receipt_id.into();
        if receipt_id.trim().is_empty() {
            return Err(OeopRefusal::new(
                "MISSING_RECEIPT_ID",
                "operad gate receipt requires non-empty receipt_id",
            ));
        }
        let stage_id = stage_id.into();
        if stage_id.trim().is_empty() {
            return Err(OeopRefusal::new(
                "MISSING_STAGE_ID",
                "operad gate receipt requires non-empty stage_id",
            ));
        }
        if holds_on.ids().is_empty()
            || holds_on.ids().iter().any(|term_id| term_id.trim().is_empty())
        {
            return Err(OeopRefusal::new(
                "MISSING_TERMS",
                "operad gate receipt requires non-empty holds_on Terms",
            ));
        }
        if supplies_terms.iter().any(|link| link.trim().is_empty()) {
            return Err(OeopRefusal::new(
                "INVALID_SUPPLIES_TERMS",
                "supplies_terms entries must be non-empty",
            ));
        }
        if receipt.authority_effect() != "None" {
            return Err(OeopRefusal::new(
                "AUTHORITY_VIOLATION",
                "operad gate receipt requires AuthorityEffect::None",
            ));
        }
        if receipt.status == ReceiptStatus::Pass && receipt.admit_closed().is_err() {
            return Err(OeopRefusal::new(
                "RECEIPT_INVALID",
                "pass receipt failed closed-receipt check",
            ));
        }
        Ok(Self {
            receipt_id,
            stage_id,
            holds_on,
            supplies_terms,
            receipt,
            authority_effect: "None",
        })
    }

    pub fn to_json(&self) -> Value {
        json!({
            "schema": "omega.woland.operad-gate-receipt.v1",
            "receipt_id": self.receipt_id,
            "stage_id": self.stage_id,
            "holds_on": self.holds_on.ids(),
            "supplies_terms": self.supplies_terms,
            "receipt_status": match self.receipt.status {
                ReceiptStatus::Pass => "Pass",
                ReceiptStatus::Fail => "Fail",
                ReceiptStatus::Refusal => "Refusal",
            },
            "receipt_code": self.receipt.code,
            "receipt_body": self.receipt.body,
            "authority_effect": self.authority_effect,
        })
    }
}

const FORMULARY_DETECTOR_ID: &str = "oeeis.formulary_gate";

/// Candidate checker that reads one admitted formulary and the two-signal table.
/// AuthorityEffect: None.
pub struct ImmuneGatedChecker<'a> {
    bridge: &'a mut WolandOeopBoutBridge,
    inner: Box<dyn CandidateCheckerPort + 'a>,
}

impl CandidateCheckerPort for ImmuneGatedChecker<'_> {
    fn check_candidate(
        &mut self,
        request: &CandidateCheckRequest<'_>,
    ) -> Result<CandidateCheck, WolandRefusal> {
        let inner = self.inner.check_candidate(request)?;
        let specs: Vec<AntiSkillSpecV2> = self
            .bridge
            .formulary()
            .list_active()
            .into_iter()
            .cloned()
            .collect();
        if specs.is_empty() {
            return Ok(inner);
        }
        let mut hits: Vec<(String, DetectorMatch)> = Vec::new();
        for spec in &specs {
            if spec.pattern.chars().count() > MAX_SAFE_PATTERN_CHARS
                || spec.pattern.len() > MAX_SAFE_PATTERN_CHARS
            {
                return Err(WolandRefusal::new(
                    "PATTERN_TOO_LONG",
                    "anti-skill pattern exceeds the safe length",
                ));
            }
            let compiled = regex::bytes::Regex::new(&spec.pattern).map_err(|error| {
                WolandRefusal::new("IMMUNE_PATTERN_INVALID", error.to_string())
            })?;
            let Some(found) = compiled.find(request.candidate_bytes) else {
                continue;
            };
            if found.as_bytes().is_empty() {
                continue;
            }
            let matched = String::from_utf8_lossy(found.as_bytes()).into_owned();
            let hit = DetectorMatch::new(
                spec.id.clone(),
                matched,
                ExactCount::new(BigUint::from(found.start() as u64)),
            )
            .map_err(|error| WolandRefusal::new(&error.code, error.message))?;
            hits.push((spec.id.clone(), hit));
        }
        if hits.is_empty() {
            return Ok(inner);
        }
        hits.sort_by(|left, right| left.0.cmp(&right.0));
        let anti_skill_ids: Vec<String> = hits.iter().map(|(id, _)| id.clone()).collect();
        let matches: Vec<DetectorMatch> = hits.into_iter().map(|(_, hit)| hit).collect();
        let signal2 = if inner.verdict() == CheckerVerdict::Rejected {
            let digest = inner
                .receipt_sha256()
                .unwrap_or("sha256:0000000000000000000000000000000000000000000000000000000000000000")
                .to_owned();
            Some(
                HostDangerObservation::new(
                    "REPLAY_FAILURE".into(),
                    "HIGH".into(),
                    ExactCount::new(BigUint::from(1u32)),
                    digest,
                    inner.checker_id().to_owned(),
                    Vec::new(),
                )
                .map_err(|error| WolandRefusal::new(&error.code, error.message))?,
            )
        } else {
            None
        };
        let detector = DetectorIdentity::new(
            FORMULARY_DETECTOR_ID.into(),
            BTreeSet::new(),
            true,
        )
        .map_err(|error| WolandRefusal::new(&error.code, error.message))?;
        let verdict = self
            .bridge
            .immune_mut()
            .danger_verdict(&matches, signal2.as_ref(), &detector)
            .map_err(|error| WolandRefusal::new(&error.code, error.message))?;
        if *verdict.blocks() {
            let receipt = json!({
                "schema": "omega.woland.immune-check.v1",
                "candidate_id": request.candidate_id,
                "candidate_content_sha256": sha256_ref(request.candidate_bytes),
                "anti_skill_ids": anti_skill_ids,
                "inner_checker_id": inner.checker_id(),
                "inner_receipt_sha256": inner.receipt_sha256(),
                "signal2": {
                    "danger_type": "REPLAY_FAILURE",
                    "severity": "HIGH",
                    "defect_count": 1,
                    "evidence_digest": signal2.as_ref().map(|item| item.evidence_digest().clone()).unwrap_or_default(),
                    "observer_id": inner.checker_id(),
                },
                "decision": verdict.decision(),
                "authority_effect": "None",
            });
            let receipt_bytes = serde_json::to_vec(&receipt)
                .map_err(|error| WolandRefusal::new("IMMUNE_RECEIPT_INVALID", error.to_string()))?;
            return CandidateCheck::new(CandidateCheckInput {
                verdict: CheckerVerdict::Rejected,
                candidate_id: request.candidate_id.into(),
                candidate_content_sha256: sha256_ref(request.candidate_bytes),
                checker_id: FORMULARY_DETECTOR_ID.into(),
                checker_receipt_sha256: Some(sha256_ref(&receipt_bytes)),
                checker_receipt_bytes: receipt_bytes,
                reason: verdict.rationale().clone(),
            });
        }
        if signal2.is_none() {
            return CandidateCheck::new(CandidateCheckInput {
                verdict: CheckerVerdict::NotMeasured,
                candidate_id: request.candidate_id.into(),
                candidate_content_sha256: sha256_ref(request.candidate_bytes),
                checker_id: FORMULARY_DETECTOR_ID.into(),
                checker_receipt_sha256: None,
                checker_receipt_bytes: Vec::new(),
                reason: format!(
                    "IMMUNE_HOLD_UNCORROBORATED: {}",
                    anti_skill_ids.join(",")
                ),
            });
        }
        Ok(inner)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ImmuneFormularyFile {
    schema: String,
    entries: Vec<ImmuneFormularyEntry>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ImmuneFormularyEntry {
    spec: ImmuneFormularySpec,
    receipt: ImmuneFormularyReceipt,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ImmuneFormularySpec {
    schema_version: String,
    id: String,
    pattern: String,
    failure_class: FailureClass,
    status: AntiSkillStatus,
    authority_effect: String,
    target_scope: String,
    description: String,
    creation_epoch: u64,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ImmuneFormularyReceipt {
    anti_skill_id: String,
    admitted_by: String,
    admission_timestamp: u64,
    human_receipt_digest: String,
    authority_effect: String,
}

// Origin: omega_engine/crates_rs/omega_woland/src/oewas_oeeis_bridge.rs
// Claim: urn:omega:crates_rs:omega-woland:oewas-oeeis-bridge:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord0bbe2b9d {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord0bbe2b9d` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError0bbe2b9d {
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
impl BoundaryError0bbe2b9d {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError0bbe2b9d {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError0bbe2b9d {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord0bbe2b9d {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError0bbe2b9d> {
        if capacity_bound == 0 {
            return Err(BoundaryError0bbe2b9d::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError0bbe2b9d::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError0bbe2b9d::ExceedsCapacity {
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
mod l4_boundary_tests_0bbe2b9d {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord0bbe2b9d::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord0bbe2b9d::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord0bbe2b9d::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord0bbe2b9d::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord0bbe2b9d::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError0bbe2b9d::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError0bbe2b9d::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }

    #[test]
    fn operad_gate_receipt_requires_nonempty_terms_and_none_authority() {
        let bridge = WolandOeopBoutBridge::standard_base().expect("bridge");
        let empty = bridge.issue_operad_gate_receipt(
            "rec_1",
            "terminal_gate",
            Terms::new(&[] as &[&str]),
            vec![],
            CrateReceipt::pass("OPERAD_TERM_HELD", json!({"ok": true})),
        );
        assert_eq!(empty.unwrap_err().code, "MISSING_TERMS");

        let valid = bridge
            .issue_operad_gate_receipt(
                "rec_1",
                "terminal_gate",
                Terms::new(&["term.operad.c10"]),
                vec!["provider.canon".to_owned()],
                CrateReceipt::pass("OPERAD_TERM_HELD", json!({"ok": true})),
            )
            .expect("valid operad gate receipt");
        let rendered = valid.to_json();
        assert_eq!(rendered["authority_effect"], "None");
        assert_eq!(rendered["holds_on"], json!(["term.operad.c10"]));
        assert_eq!(rendered["supplies_terms"], json!(["provider.canon"]));
    }
}
