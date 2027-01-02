//! Ported composition — canonical home as of the OE composition-recovery pass
//! (2027-01-02, branch `arlo/oe-woland-composition-recovery`).
//!
//! Source: `atlas/ANA-005-OPERADS/code/src/woland_swarm_operad.rs`
//! (crate `omega_moscow_operads`), classified in `crates-rs-inventory.md`
//! section R03 and `oe-migration-obligations.md` item 3 as the one piece of
//! unique executable functionality in that crate: the integrated
//! `WolandSwarmOperad` validator and `WolandOperadReceipt`. The Atlas tree
//! remains byte-untouched as the historical evidence; this module is the
//! living implementation.
//!
//! The port changes nothing but import bindings: the source's
//! pre-reorganization names are rebound to their verified canonical owners —
//! `engine_types::ddc_op` → `omega_types::ddc_op`,
//! `engine_symbol_host_runtime::{jcs, operand}` →
//! `omega_symbol_game_runtime::{jcs, operand}` — while
//! `omega_operad_canon` and `pfp_operads::families::immune_port` keep the
//! names the source already used. Two Atlas components are ported with the
//! composition because their R03 mappings proved concept-level only (see
//! `oe-operational-map.md`): `SwarmSpecialization`/`SwarmWing` (the Atlas
//! record is a different type from `omega_woland::specialization`'s
//! contract and must not be conflated with it) and `BudgetLedgerState`
//! (a per-reservation state machine; `_v0::domain::budget` is a round-level
//! accountant and is not a legal dependency direction from this crate).
//! Every validation rule, error code, and refusal below is the source's,
//! unchanged. AuthorityEffect: None.
//!
//! Woland Swarm Operad consolidation runtime & validator.
//!
//! Enforces:
//! - 5-seat blind handoff (`Construct`, `Discriminate`, `Check`, `Critique`, `Integrate`),
//!   keeping `Discriminate` isolated from `Construct` until both slots have recorded outcomes.
//! - 7-stage perimeter & 8-letter `DdcOp` trace validation (`E, R, C, I, Λ, D, M, T`; rejects `"CP"`).
//! - `SwarmSpecialization` narrowing check (child wings/ports/colours subset of parent).
//! - `SkillOperandV1` bounded injection (`select_operands_for_injection_checked` + motif validation).
//! - `ImmuneScreenPort` two-signal adapter (`AllowDiagnostic` / `Quarantine` / `TWO_SIGNAL_COLLAPSE`).
//! - 3-state `BudgetLedgerState` (exact integer micro-USD, zero floats).
//! - `WolandOperadReceipt` with `authority_effect: "None"`, `authorized_by: None`,
//!   `holds_on`, `supplies_terms`, and SHA-256 canonical JCS digest.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use omega_operad_canon::OperadColour;
use omega_symbol_game_runtime::jcs;
use omega_symbol_game_runtime::operand::{
    select_operands_for_injection_checked, OperandFilterRefusal, SkillOperandV1,
};
use omega_types::ddc_op::DdcOp;
use pfp_operads::families::immune_port::{
    ImmuneScreenDisposition, ImmuneScreenPort, ImmuneScreenRequestV1,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};

pub const AUTHORITY_EFFECT_NONE: &str = "None";
pub const CANONICAL_DDC_LETTERS: &[&str] = DdcOp::LETTERS;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum SeatId {
    Construct,
    Discriminate,
    Check,
    Critique,
    Integrate,
}

pub const SWARM_SEATS: [SeatId; 5] = [
    SeatId::Construct,
    SeatId::Discriminate,
    SeatId::Check,
    SeatId::Critique,
    SeatId::Integrate,
];

impl SeatId {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Construct => "Construct",
            Self::Discriminate => "Discriminate",
            Self::Check => "Check",
            Self::Critique => "Critique",
            Self::Integrate => "Integrate",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum SwarmStage {
    Intake,
    LocalDeclarations,
    ProposedChange,
    IndependentCheck,
    GuardReview,
    Continuation,
    Close,
}

pub const SWARM_STAGES: [SwarmStage; 7] = [
    SwarmStage::Intake,
    SwarmStage::LocalDeclarations,
    SwarmStage::ProposedChange,
    SwarmStage::IndependentCheck,
    SwarmStage::GuardReview,
    SwarmStage::Continuation,
    SwarmStage::Close,
];

impl SwarmStage {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Intake => "Intake",
            Self::LocalDeclarations => "LocalDeclarations",
            Self::ProposedChange => "ProposedChange",
            Self::IndependentCheck => "IndependentCheck",
            Self::GuardReview => "GuardReview",
            Self::Continuation => "Continuation",
            Self::Close => "Close",
        }
    }

    pub const fn ordinal(self) -> u8 {
        match self {
            Self::Intake => 0,
            Self::LocalDeclarations => 1,
            Self::ProposedChange => 2,
            Self::IndependentCheck => 3,
            Self::GuardReview => 4,
            Self::Continuation => 5,
            Self::Close => 6,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum SwarmWing {
    Techne,
    Panepistimion,
    Ooutwire,
    Thanatos,
}

impl SwarmWing {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Techne => "Techne",
            Self::Panepistimion => "Panepistimion",
            Self::Ooutwire => "Ooutwire",
            Self::Thanatos => "Thanatos",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WolandSwarmError {
    pub code: &'static str,
    pub message: String,
}

impl WolandSwarmError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for WolandSwarmError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for WolandSwarmError {}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SeatOutcome {
    pub seat: SeatId,
    pub outcome_digest: String,
    pub saw_construct_output: bool,
}

impl SeatOutcome {
    pub fn new(
        seat: SeatId,
        outcome_digest: impl Into<String>,
        saw_construct_output: bool,
    ) -> Result<Self, WolandSwarmError> {
        let digest = outcome_digest.into();
        if digest.trim().is_empty() {
            return Err(WolandSwarmError::new(
                "EMPTY_SEAT_OUTCOME",
                format!("seat {} outcome_digest must be non-empty", seat.as_str()),
            ));
        }
        Ok(Self {
            seat,
            outcome_digest: digest,
            saw_construct_output,
        })
    }
}

/// Validates the 5-seat blind handoff invariant:
/// - Seats must be distinct and drawn from the 5-seat protocol.
/// - `Discriminate` MUST remain blind (`saw_construct_output == false`) while recording its own
///   outcome, and both `Construct` and `Discriminate` MUST have recorded outcomes before `Check`,
///   `Critique`, or `Integrate` can execute.
pub fn validate_blind_handoff(outcomes: &[SeatOutcome]) -> Result<(), WolandSwarmError> {
    if outcomes.is_empty() {
        return Err(WolandSwarmError::new(
            "EMPTY_SEAT_OUTCOMES",
            "seat_outcomes must be non-empty",
        ));
    }
    let mut seen = BTreeSet::new();
    let mut has_construct = false;
    let mut has_discriminate = false;

    for row in outcomes {
        if !seen.insert(row.seat) {
            return Err(WolandSwarmError::new(
                "DUPLICATE_SEAT_OUTCOME",
                format!("seat {} recorded more than once", row.seat.as_str()),
            ));
        }
        match row.seat {
            SeatId::Construct => {
                has_construct = true;
            }
            SeatId::Discriminate => {
                if row.saw_construct_output {
                    return Err(WolandSwarmError::new(
                        "BLIND_HANDOFF_VIOLATION",
                        "Discriminate seat must stay isolated from Construct output before both slots record outcomes",
                    ));
                }
                has_discriminate = true;
            }
            SeatId::Check | SeatId::Critique | SeatId::Integrate => {
                if !has_construct || !has_discriminate {
                    return Err(WolandSwarmError::new(
                        "BLIND_HANDOFF_VIOLATION",
                        format!(
                            "seat {} requires both Construct and Discriminate outcomes to be recorded first",
                            row.seat.as_str()
                        ),
                    ));
                }
                if row.seat == SeatId::Integrate
                    && (!seen.contains(&SeatId::Check) || !seen.contains(&SeatId::Critique))
                {
                    return Err(WolandSwarmError::new(
                        "BLIND_HANDOFF_VIOLATION",
                        "Integrate seat requires Check and Critique outcomes first",
                    ));
                }
            }
        }
    }
    Ok(())
}

/// Validates a non-empty 7-stage perimeter sequence in strictly increasing perimeter order.
pub fn validate_stage_sequence(stages: &[SwarmStage]) -> Result<(), WolandSwarmError> {
    if stages.is_empty() {
        return Err(WolandSwarmError::new(
            "EMPTY_STAGE_SEQUENCE",
            "stage sequence must be non-empty",
        ));
    }
    for window in stages.windows(2) {
        if window[1].ordinal() <= window[0].ordinal() {
            return Err(WolandSwarmError::new(
                "STAGE_ORDER_VIOLATION",
                format!(
                    "stage {} cannot follow {}",
                    window[1].as_str(),
                    window[0].as_str()
                ),
            ));
        }
    }
    Ok(())
}

/// Validates a canonical DDC letter trace against `DdcOp::from_canonical_letter`
/// (`{E, R, C, I, Λ, D, M, T}`), explicitly rejecting `"CP"` or any non-canonical letter.
pub fn validate_ddc_trace(letters: &[&str]) -> Result<Vec<DdcOp>, WolandSwarmError> {
    if letters.is_empty() {
        return Err(WolandSwarmError::new(
            "BAD_DDC_TRACE",
            "DDC trace must be non-empty",
        ));
    }
    let mut ops = Vec::with_capacity(letters.len());
    for letter in letters {
        let op = DdcOp::from_canonical_letter(letter).ok_or_else(|| {
            WolandSwarmError::new(
                "INVALID_DDC_LETTER",
                format!("'{letter}' is outside canonical 8-letter DDC alphabet"),
            )
        })?;
        ops.push(op);
    }
    Ok(ops)
}

/// Validates a compact DDC motif string (such as `"CM"` or `"CRΛM"`), rejecting `"CP"` (`OBS-04`).
pub fn validate_ddc_motif(motif: &str) -> Result<Vec<DdcOp>, WolandSwarmError> {
    if motif == "CP" || motif.trim().is_empty() {
        return Err(WolandSwarmError::new(
            "INVALID_DDC_MOTIF",
            format!("motif '{motif}' is refused (OBS-04)"),
        ));
    }
    let mut ops = Vec::with_capacity(motif.chars().count());
    for ch in motif.chars() {
        let mut buf = [0u8; 4];
        let s = ch.encode_utf8(&mut buf);
        let op = DdcOp::from_canonical_letter(s).ok_or_else(|| {
            WolandSwarmError::new(
                "INVALID_DDC_MOTIF",
                format!("motif '{motif}' contains non-DDC letter '{s}'"),
            )
        })?;
        ops.push(op);
    }
    Ok(ops)
}

/// Declared specialization boundary that may only narrow under composition.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SwarmSpecialization {
    pub wings: BTreeSet<SwarmWing>,
    pub ports: BTreeSet<String>,
    pub allowed_colours: BTreeSet<OperadColour>,
}

impl SwarmSpecialization {
    pub fn new(
        wings: impl IntoIterator<Item = SwarmWing>,
        ports: impl IntoIterator<Item = String>,
        allowed_colours: impl IntoIterator<Item = OperadColour>,
    ) -> Self {
        Self {
            wings: wings.into_iter().collect(),
            ports: ports.into_iter().collect(),
            allowed_colours: allowed_colours.into_iter().collect(),
        }
    }

    /// Enforces narrowing-only specialization (`child ⊆ parent`) on wings, ports, and colours.
    pub fn narrow_to(&self, child: &Self) -> Result<Self, WolandSwarmError> {
        if !child.wings.is_subset(&self.wings) {
            return Err(WolandSwarmError::new(
                "SPECIALIZATION_WIDENING_REFUSED",
                "child SwarmSpecialization wings cannot exceed parent wings",
            ));
        }
        if !child.ports.is_subset(&self.ports) {
            return Err(WolandSwarmError::new(
                "SPECIALIZATION_WIDENING_REFUSED",
                "child SwarmSpecialization ports cannot exceed parent ports",
            ));
        }
        if !child.allowed_colours.is_subset(&self.allowed_colours) {
            return Err(WolandSwarmError::new(
                "SPECIALIZATION_WIDENING_REFUSED",
                "child SwarmSpecialization allowed_colours cannot exceed parent allowed_colours",
            ));
        }
        Ok(child.clone())
    }
}

/// Bounded skill-operand selector enforcing `OBS-05` (`<= 3` ops, `<= 400` tok/op, `<= 1200` total,
/// `<= 1600` bytes/op, `Promoted`-only) AND valid DDC motifs (`OBS-04`).
pub fn select_bounded_skill_operands<'a>(
    operands: &'a [SkillOperandV1],
    target_colour: Option<&str>,
) -> Result<Vec<&'a SkillOperandV1>, WolandSwarmError> {
    let selected = select_operands_for_injection_checked(operands, target_colour).map_err(|err| {
        let (code, msg) = match err {
            OperandFilterRefusal::UnpromotedOperandRefused { operand_id, status } => (
                "UNPROMOTED_OPERAND_REFUSED",
                format!("operand '{operand_id}' has status {status:?}; only Promoted allowed"),
            ),
            OperandFilterRefusal::SizeValidationFailed { operand_id, reason } => (
                "OPERAND_SIZE_BOUND_EXCEEDED",
                format!("operand '{operand_id}' failed size bound: {reason}"),
            ),
            OperandFilterRefusal::ColourMismatch {
                expected_target,
                actual_target,
            } => (
                "OPERAND_COLOUR_MISMATCH",
                format!("expected target colour '{expected_target}', got '{actual_target}'"),
            ),
        };
        WolandSwarmError::new(code, msg)
    })?;
    for op in &selected {
        validate_ddc_motif(&op.ddc_motif)?;
    }
    Ok(selected)
}

/// Two-signal adapter verdict backed by `pfp_operads::families::immune_port::ImmuneScreenPort`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ImmuneScreenAdapterVerdict {
    AllowDiagnostic,
    Quarantine {
        rule_id: String,
        reason_code: String,
    },
}

pub fn screen_with_immune_port(
    port: &dyn ImmuneScreenPort,
    req: &ImmuneScreenRequestV1,
) -> Result<ImmuneScreenAdapterVerdict, WolandSwarmError> {
    match port.screen_candidate(req) {
        Ok(verdict) => {
            if verdict.authority_effect != AUTHORITY_EFFECT_NONE {
                return Err(WolandSwarmError::new(
                    "AUTHORITY_VIOLATION",
                    format!(
                        "immune screen verdict authority_effect must be 'None', got '{}'",
                        verdict.authority_effect
                    ),
                ));
            }
            Ok(match verdict.disposition {
                ImmuneScreenDisposition::AllowDiagnostic => {
                    ImmuneScreenAdapterVerdict::AllowDiagnostic
                }
                ImmuneScreenDisposition::Quarantine {
                    rule_id,
                    reason_code,
                } => ImmuneScreenAdapterVerdict::Quarantine {
                    rule_id,
                    reason_code,
                },
            })
        }
        Err(refusal) => Err(WolandSwarmError::new(
            if refusal.code == "TWO_SIGNAL_COLLAPSE" {
                "TWO_SIGNAL_COLLAPSE"
            } else if refusal.code == "CANDIDATE_DIGEST_MISMATCH" {
                "CANDIDATE_DIGEST_MISMATCH"
            } else {
                "IMMUNE_SCREEN_REFUSED"
            },
            format!("{}: {}", refusal.code, refusal.detail),
        )),
    }
}

/// Three-state exact integer micro-USD budget ledger (`DECISION_CLOSURE_REGISTER.md` #8).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BudgetLedgerState {
    PreflightRefused {
        reserved_micro_usd: u64,
    },
    DispatchedInFlight {
        reserved_micro_usd: u64,
    },
    OutcomeUnknown {
        reserved_micro_usd: u64,
    },
    Settled {
        reserved_micro_usd: u64,
        spent_micro_usd: u64,
    },
}

impl BudgetLedgerState {
    pub const fn spend_micro_usd(self) -> u64 {
        match self {
            Self::PreflightRefused { .. } => 0,
            Self::DispatchedInFlight { reserved_micro_usd }
            | Self::OutcomeUnknown { reserved_micro_usd } => reserved_micro_usd,
            Self::Settled {
                spent_micro_usd, ..
            } => spent_micro_usd,
        }
    }

    pub const fn reservation_released(self) -> bool {
        matches!(
            self,
            Self::PreflightRefused { .. } | Self::Settled { .. }
        )
    }

    pub fn settle(self, spent_micro_usd: u64) -> Result<Self, WolandSwarmError> {
        match self {
            Self::DispatchedInFlight { reserved_micro_usd }
            | Self::OutcomeUnknown { reserved_micro_usd } => {
                if spent_micro_usd > reserved_micro_usd {
                    return Err(WolandSwarmError::new(
                        "BUDGET_OVERRUN",
                        format!(
                            "spent {spent_micro_usd} micro-USD exceeds reserved {reserved_micro_usd}"
                        ),
                    ));
                }
                Ok(Self::Settled {
                    reserved_micro_usd,
                    spent_micro_usd,
                })
            }
            Self::PreflightRefused { .. } => Err(WolandSwarmError::new(
                "INVALID_BUDGET_TRANSITION",
                "cannot settle a PreflightRefused reservation",
            )),
            Self::Settled { .. } => Err(WolandSwarmError::new(
                "INVALID_BUDGET_TRANSITION",
                "budget ledger entry is already Settled",
            )),
        }
    }

    pub fn mark_outcome_unknown(self) -> Result<Self, WolandSwarmError> {
        match self {
            Self::DispatchedInFlight { reserved_micro_usd } => {
                Ok(Self::OutcomeUnknown { reserved_micro_usd })
            }
            _ => Err(WolandSwarmError::new(
                "INVALID_BUDGET_TRANSITION",
                "only DispatchedInFlight can transition to OutcomeUnknown (no auto-refund)",
            )),
        }
    }
}

/// Sovereign non-authority Woland operad receipt (`AuthorityEffect: "None"`, `authorized_by: None`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WolandOperadReceipt {
    pub receipt_id: String,
    pub seat: SeatId,
    pub stage: SwarmStage,
    pub ddc_trace: Vec<String>,
    pub holds_on: Vec<String>,
    pub supplies_terms: Vec<String>,
    pub authority_effect: String,
    pub authorized_by: Option<String>,
    pub canonical_payload: String,
    pub digest_sha256: String,
}

impl WolandOperadReceipt {
    pub fn issue(
        receipt_id: impl Into<String>,
        seat: SeatId,
        stage: SwarmStage,
        ddc_ops: &[DdcOp],
        holds_on: Vec<String>,
        supplies_terms: Vec<String>,
    ) -> Result<Self, WolandSwarmError> {
        let receipt_id = receipt_id.into();
        if receipt_id.trim().is_empty() {
            return Err(WolandSwarmError::new(
                "RECEIPT_TAMPERED",
                "receipt_id must be non-empty",
            ));
        }
        if holds_on.is_empty() {
            return Err(WolandSwarmError::new(
                "MISSING_TERMS",
                "receipt must declare non-empty holds_on terms",
            ));
        }
        if ddc_ops.is_empty() {
            return Err(WolandSwarmError::new(
                "BAD_DDC_TRACE",
                "receipt must declare non-empty DDC trace",
            ));
        }
        let ddc_trace: Vec<String> = ddc_ops.iter().map(|op| op.letter().to_owned()).collect();
        let canonical_payload = build_canonical_receipt_payload(
            &receipt_id,
            seat,
            stage,
            &ddc_trace,
            &holds_on,
            &supplies_terms,
        )?;
        let digest_sha256 = hex::encode(Sha256::digest(canonical_payload.as_bytes()));
        Ok(Self {
            receipt_id,
            seat,
            stage,
            ddc_trace,
            holds_on,
            supplies_terms,
            authority_effect: AUTHORITY_EFFECT_NONE.to_owned(),
            authorized_by: None,
            canonical_payload,
            digest_sha256,
        })
    }

    pub fn verify(&self) -> Result<(), WolandSwarmError> {
        if self.authority_effect != AUTHORITY_EFFECT_NONE {
            return Err(WolandSwarmError::new(
                "AUTHORITY_VIOLATION",
                format!(
                    "authority_effect must be 'None', got '{}'",
                    self.authority_effect
                ),
            ));
        }
        if self.authorized_by.is_some() {
            return Err(WolandSwarmError::new(
                "AUTHORITY_VIOLATION",
                "authorized_by must remain None",
            ));
        }
        if self.holds_on.is_empty() {
            return Err(WolandSwarmError::new(
                "MISSING_TERMS",
                "holds_on must be non-empty",
            ));
        }
        let trace_refs: Vec<&str> = self.ddc_trace.iter().map(String::as_str).collect();
        validate_ddc_trace(&trace_refs)?;
        let expected_payload = build_canonical_receipt_payload(
            &self.receipt_id,
            self.seat,
            self.stage,
            &self.ddc_trace,
            &self.holds_on,
            &self.supplies_terms,
        )?;
        let expected_digest = hex::encode(Sha256::digest(expected_payload.as_bytes()));
        if self.canonical_payload != expected_payload || self.digest_sha256 != expected_digest {
            return Err(WolandSwarmError::new(
                "RECEIPT_TAMPERED",
                format!(
                    "receipt digest mismatch: expected {expected_digest}, found {}",
                    self.digest_sha256
                ),
            ));
        }
        Ok(())
    }
}

fn build_canonical_receipt_payload(
    receipt_id: &str,
    seat: SeatId,
    stage: SwarmStage,
    ddc_trace: &[String],
    holds_on: &[String],
    supplies_terms: &[String],
) -> Result<String, WolandSwarmError> {
    let mut map = BTreeMap::new();
    map.insert(
        "authority_effect".to_owned(),
        Value::String(AUTHORITY_EFFECT_NONE.to_owned()),
    );
    map.insert("authorized_by".to_owned(), Value::Null);
    map.insert(
        "ddc_trace".to_owned(),
        Value::Array(ddc_trace.iter().cloned().map(Value::String).collect()),
    );
    map.insert(
        "holds_on".to_owned(),
        Value::Array(holds_on.iter().cloned().map(Value::String).collect()),
    );
    map.insert(
        "receipt_id".to_owned(),
        Value::String(receipt_id.to_owned()),
    );
    map.insert(
        "seat".to_owned(),
        Value::String(seat.as_str().to_owned()),
    );
    map.insert(
        "stage".to_owned(),
        Value::String(stage.as_str().to_owned()),
    );
    map.insert(
        "supplies_terms".to_owned(),
        Value::Array(supplies_terms.iter().cloned().map(Value::String).collect()),
    );
    let value = Value::Object(map.into_iter().collect());
    jcs::canonicalize_value(&value)
        .map_err(|err| WolandSwarmError::new("CANONICAL_JSON_ERROR", err.to_string()))
}

/// Top-level Woland Swarm Operad validator combining specialization, blind handoff,
/// stage/DDC checks, operand bounds, two-signal immune screening, and budget accounting.
#[derive(Debug, Clone)]
pub struct WolandSwarmOperad {
    pub root_specialization: SwarmSpecialization,
}

impl WolandSwarmOperad {
    pub fn new(root_specialization: SwarmSpecialization) -> Self {
        Self {
            root_specialization,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn validate_and_issue_receipt<'a>(
        &self,
        receipt_id: impl Into<String>,
        child_specialization: &SwarmSpecialization,
        seat_outcomes: &[SeatOutcome],
        stages: &[SwarmStage],
        ddc_letters: &[&str],
        operands: &'a [SkillOperandV1],
        target_colour: Option<&str>,
        immune_port: &dyn ImmuneScreenPort,
        immune_request: &ImmuneScreenRequestV1,
        budget: BudgetLedgerState,
        holds_on: Vec<String>,
        supplies_terms: Vec<String>,
    ) -> Result<(WolandOperadReceipt, Vec<&'a SkillOperandV1>, ImmuneScreenAdapterVerdict), WolandSwarmError>
    {
        let _narrowed = self.root_specialization.narrow_to(child_specialization)?;
        validate_blind_handoff(seat_outcomes)?;
        validate_stage_sequence(stages)?;
        let ddc_ops = validate_ddc_trace(ddc_letters)?;
        let selected_operands = select_bounded_skill_operands(operands, target_colour)?;
        let immune_verdict = screen_with_immune_port(immune_port, immune_request)?;
        if let ImmuneScreenAdapterVerdict::Quarantine { .. } = immune_verdict {
            return Err(WolandSwarmError::new(
                "IMMUNE_QUARANTINE",
                "two-signal immune gate quarantined candidate",
            ));
        }
        if let BudgetLedgerState::PreflightRefused { .. } = budget {
            return Err(WolandSwarmError::new(
                "BUDGET_PREFLIGHT_REFUSED",
                "budget ledger is in PreflightRefused state",
            ));
        }
        let last_seat = seat_outcomes
            .last()
            .map(|row| row.seat)
            .ok_or_else(|| {
                WolandSwarmError::new("EMPTY_SEAT_OUTCOMES", "seat_outcomes must be non-empty")
            })?;
        let last_stage = *stages.last().ok_or_else(|| {
            WolandSwarmError::new("EMPTY_STAGE_SEQUENCE", "stage sequence must be non-empty")
        })?;
        let receipt = WolandOperadReceipt::issue(
            receipt_id,
            last_seat,
            last_stage,
            &ddc_ops,
            holds_on,
            supplies_terms,
        )?;
        Ok((receipt, selected_operands, immune_verdict))
    }
}
