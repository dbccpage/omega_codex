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
//! The original port changed nothing but import bindings: the source's
//! pre-reorganization names are rebound to their verified canonical owners —
//! `engine_types::ddc_op` → `omega_types::ddc_op`,
//! `engine_symbol_host_runtime::{jcs, operand}` →
//! `omega_symbol_game_runtime::{jcs, operand}` — while
//! `omega_operad_canon` and `pfp_operads::families::immune_port` keep the
//! names the source already used. Two Atlas components are ported with the
//! composition because their R03 mappings turned out to be concept-level only (see
//! `oe-operational-map.md`): `SwarmSpecialization`/`SwarmWing` (the Atlas
//! record is a different type from `omega_woland::specialization`'s
//! contract and must not be conflated with it) and `BudgetLedgerState`
//! (a per-reservation observation record; `_v0::domain::budget` is a
//! round-level accountant and is not a legal dependency direction from
//! this crate). AuthorityEffect: None.
//!
//! **L4 corrective pass (2027-01-02, PR #2043 review, RED):** historical
//! fidelity is not a correctness argument. The living implementation now
//! intentionally deviates from the Atlas source where the review
//! established invariant violations; every deviation is recorded in
//! `oe-migration-obligations.md` item 3 and in `oe-operational-map.md`.
//! In summary: the narrowed child specialization is an *effective*
//! constraint on operand selection; `SeatOutcome` and
//! `BudgetLedgerState` enforce their invariants on every construction
//! and deserialization path (RULE_RS_003); the composition receipt binds
//! the material evidence and can be minted only by the validated
//! composition path, while digest-only records live in the separate
//! [`IntegrityOnlyReceipt`] type; and the handoff validator attests
//! **declared** blindness only (see [`SeatOutcome`]).
//!
//! Woland Swarm Operad consolidation runtime & validator.
//!
//! Enforces:
//! - 5-seat declared-blind handoff (`Construct`, `Discriminate`, `Check`, `Critique`,
//!   `Integrate`): `Discriminate` *declares* that it did not see the `Construct`
//!   output. This module checks the declaration; it does not witness the
//!   execution that produced it (declared ≠ structural ≠ execution ≠ witnessed
//!   blindness — only the first predicate is established here).
//!   Precisely: `validate_declared_blind_handoff` checks caller-declared
//!   isolation flags, not physical input isolation, until the runtime
//!   supplies input-set digests proving exclusion of Construct's output.
//! - 7-stage perimeter & 8-letter `DdcOp` trace validation (`E, R, C, I, Λ, D, M, T`; rejects `"CP"`).
//! - `SwarmSpecialization` narrowing (child wings/ports/colours subset of parent),
//!   enforced effectively on subsequent operand selection.
//! - `SkillOperandV1` bounded injection (`select_operands_for_injection_checked` + motif validation).
//! - `ImmuneScreenPort` two-signal adapter (`AllowDiagnostic` / `Quarantine` / `TWO_SIGNAL_COLLAPSE`),
//!   bound to the admitted artifact by SHA-256 digest equality.
//! - 4-state `BudgetLedgerState` observation record (exact integer micro-USD, zero floats).
//! - `WolandOperadReceipt` with `authority_effect: "None"`, `authorized_by: None`,
//!   `holds_on`, `supplies_terms`, bound composition evidence, and a SHA-256
//!   canonical JCS digest.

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

/// Canonical SHA-256 digest representation for this module: exactly 64
/// lowercase hexadecimal characters, no prefix. (`outcome_digest` is a
/// cryptographic digest, not an opaque identifier — the name, and the
/// receipt binding built on it, require the digest contract.)
pub fn is_canonical_sha256_digest(value: &str) -> bool {
    value.len() == 64
        && value
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn validate_sha256_digest(value: &str, field: &str) -> Result<(), WolandSwarmError> {
    if value.trim().is_empty() {
        return Err(WolandSwarmError::new(
            "EMPTY_EVIDENCE_DIGEST",
            format!("{field} must be non-empty"),
        ));
    }
    if !is_canonical_sha256_digest(value) {
        return Err(WolandSwarmError::new(
            "INVALID_EVIDENCE_DIGEST",
            format!(
                "{field} must be a canonical SHA-256 digest (64 lowercase hex characters), got '{value}'"
            ),
        ));
    }
    Ok(())
}

/// One seat's recorded outcome in the declared-blind handoff protocol.
///
/// The evidence contract is enforced on **every** admission path
/// (RULE_RS_003): the fields are private, the constructor validates, and
/// deserialization routes through the same validation. Direct construction
/// with arbitrary field values is a compile-time impossibility, e.g.:
///
/// ```compile_fail
/// use omega_woland::woland_swarm_operad::{SeatId, SeatOutcome};
/// let _bad = SeatOutcome {
///     seat: SeatId::Construct,
///     outcome_digest: String::new(),
///     declared_saw_construct_output: false,
/// };
/// ```
///
/// Blindness contract: `declared_saw_construct_output` is a **declaration**
/// by the recording seat. This module establishes *declared* blindness
/// only — the supplied declaration satisfies the protocol. It does not
/// establish structural blindness (disallowed artifacts absent from the
/// constructed input), execution blindness (the dispatched input matched
/// the admitted input), or witnessed blindness (execution evidence for
/// the preceding conditions). Do not cite this type as evidence of any
/// predicate beyond the declared one.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(try_from = "SeatOutcomeWire")]
pub struct SeatOutcome {
    seat: SeatId,
    outcome_digest: String,
    declared_saw_construct_output: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
struct SeatOutcomeWire {
    seat: SeatId,
    outcome_digest: String,
    declared_saw_construct_output: bool,
}

impl TryFrom<SeatOutcomeWire> for SeatOutcome {
    type Error = WolandSwarmError;

    fn try_from(wire: SeatOutcomeWire) -> Result<Self, Self::Error> {
        Self::new(
            wire.seat,
            wire.outcome_digest,
            wire.declared_saw_construct_output,
        )
    }
}

impl SeatOutcome {
    pub fn new(
        seat: SeatId,
        outcome_digest: impl Into<String>,
        declared_saw_construct_output: bool,
    ) -> Result<Self, WolandSwarmError> {
        let outcome_digest = outcome_digest.into();
        validate_sha256_digest(
            &outcome_digest,
            &format!("seat {} outcome_digest", seat.as_str()),
        )?;
        Ok(Self {
            seat,
            outcome_digest,
            declared_saw_construct_output,
        })
    }

    pub fn seat(&self) -> SeatId {
        self.seat
    }

    pub fn outcome_digest(&self) -> &str {
        &self.outcome_digest
    }

    pub fn declared_saw_construct_output(&self) -> bool {
        self.declared_saw_construct_output
    }

    /// Defense-in-depth revalidation of the evidence contract.
    pub fn validate_evidence(&self) -> Result<(), WolandSwarmError> {
        validate_sha256_digest(
            &self.outcome_digest,
            &format!("seat {} outcome_digest", self.seat.as_str()),
        )
    }
}

/// Validates the 5-seat **declared**-blind handoff invariant over a prefix:
/// - Seats must be distinct and drawn from the 5-seat protocol.
/// - `Discriminate` MUST declare blindness (`declared_saw_construct_output == false`)
///   while recording its own outcome, and both `Construct` and `Discriminate` MUST
///   have recorded outcomes before `Check`, `Critique`, or `Integrate` can execute.
///
/// This validates a *prefix*: acceptance means the trajectory so far is
/// admissible, not that it is complete. See [`classify_trajectory`] and
/// [`validate_complete_trajectory`] for the terminal cross-condition.
pub fn validate_declared_blind_handoff(outcomes: &[SeatOutcome]) -> Result<(), WolandSwarmError> {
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
        row.validate_evidence()?;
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
                if row.declared_saw_construct_output {
                    return Err(WolandSwarmError::new(
                        "BLIND_HANDOFF_VIOLATION",
                        "Discriminate seat declared exposure to Construct output; declared blindness is required before both slots record outcomes",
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

/// Whether a trajectory is a valid prefix only, or a complete terminal
/// trajectory. `ValidPrefix` does **not** imply `CompleteTrajectory`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum TrajectoryCompletion {
    Incomplete,
    Complete,
}

/// Classifies a seat/stage trajectory under the explicit terminal
/// cross-condition. Stage-skipping rule: intermediate stages may be
/// skipped freely provided the sequence is strictly increasing; no stage
/// may repeat or reverse. Completion requires **both** terminal markers
/// together: the last seat is `Integrate` (which, under the prefix
/// validator, implies all five seats recorded) **and** the last stage is
/// `Close`. Either marker without the other is an incomplete trajectory.
pub fn classify_trajectory(
    outcomes: &[SeatOutcome],
    stages: &[SwarmStage],
) -> Result<TrajectoryCompletion, WolandSwarmError> {
    validate_declared_blind_handoff(outcomes)?;
    validate_stage_sequence(stages)?;
    let last_seat = outcomes.last().map(|row| row.seat).ok_or_else(|| {
        WolandSwarmError::new("EMPTY_SEAT_OUTCOMES", "seat_outcomes must be non-empty")
    })?;
    let last_stage = stages.last().copied().ok_or_else(|| {
        WolandSwarmError::new("EMPTY_STAGE_SEQUENCE", "stage sequence must be non-empty")
    })?;
    if last_seat == SeatId::Integrate && last_stage == SwarmStage::Close {
        Ok(TrajectoryCompletion::Complete)
    } else {
        Ok(TrajectoryCompletion::Incomplete)
    }
}

/// Requires a complete terminal trajectory (see [`classify_trajectory`]).
pub fn validate_complete_trajectory(
    outcomes: &[SeatOutcome],
    stages: &[SwarmStage],
) -> Result<(), WolandSwarmError> {
    match classify_trajectory(outcomes, stages)? {
        TrajectoryCompletion::Complete => Ok(()),
        TrajectoryCompletion::Incomplete => Err(WolandSwarmError::new(
            "INCOMPLETE_TRAJECTORY",
            "trajectory is a valid prefix but not a complete terminal trajectory (completion requires last seat Integrate and last stage Close together)",
        )),
    }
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

    /// Whether `colour` is inside this specialization's allowed colours.
    pub fn allows_colour(&self, colour: OperadColour) -> bool {
        self.allowed_colours.contains(&colour)
    }

    /// Whether a colour *name* (as carried by `SkillOperandV1`) names a
    /// colour inside this specialization. Unknown names are not allowed.
    pub fn allows_colour_name(&self, name: &str) -> bool {
        OperadColour::from_name(name).is_some_and(|colour| self.allows_colour(colour))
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
    let selected =
        select_operands_for_injection_checked(operands, target_colour).map_err(|err| {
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

/// Operand selection under an **effective** narrowed specialization
/// (P0-001 repair): the narrowed child specialization is a real constraint
/// on execution, not a discarded check. Every supplied operand's source
/// and target colours must lie inside `effective`, and an explicit
/// `target_colour` must also lie inside `effective`; any violation is
/// refused rather than silently filtered, so admitted execution cannot
/// exceed the child specialization:
///
/// ```text
/// C_executed ⊆ C_child ⊆ C_parent
/// ```
pub fn select_bounded_skill_operands_within_specialization<'a>(
    operands: &'a [SkillOperandV1],
    target_colour: Option<&str>,
    effective: &SwarmSpecialization,
) -> Result<Vec<&'a SkillOperandV1>, WolandSwarmError> {
    if let Some(target) = target_colour {
        match OperadColour::from_name(target) {
            Some(colour) if effective.allows_colour(colour) => {}
            _ => {
                return Err(WolandSwarmError::new(
                    "SPECIALIZATION_COLOUR_OUTSIDE_CHILD",
                    format!(
                        "target colour '{target}' is outside the narrowed child specialization"
                    ),
                ));
            }
        }
    }
    for op in operands {
        for (role, name) in [
            ("source", op.source_colour.as_str()),
            ("target", op.target_colour.as_str()),
        ] {
            match OperadColour::from_name(name) {
                Some(colour) if effective.allows_colour(colour) => {}
                _ => {
                    return Err(WolandSwarmError::new(
                        "SPECIALIZATION_COLOUR_OUTSIDE_CHILD",
                        format!(
                            "operand '{}' {role} colour '{name}' is outside the narrowed child specialization",
                            op.operand_id
                        ),
                    ));
                }
            }
        }
    }
    select_bounded_skill_operands(operands, target_colour)
}

/// The admitted artifact for immune-screen binding: the concatenation, in
/// selection order, of the selected operands' injection texts — the exact
/// bytes admitted into the prompt. Its SHA-256 digest (bare lowercase
/// hex) is what an immune screen must have screened.
pub fn admitted_artifact_bytes(selected: &[&SkillOperandV1]) -> Vec<u8> {
    let mut bytes = Vec::new();
    for op in selected {
        bytes.extend_from_slice(op.prompt_injection_text.as_bytes());
    }
    bytes
}

/// SHA-256 digest (bare lowercase hex) of [`admitted_artifact_bytes`].
pub fn admitted_artifact_digest(selected: &[&SkillOperandV1]) -> String {
    hex::encode(Sha256::digest(&admitted_artifact_bytes(selected)))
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

/// The four states of the budget observation record. (The historical
/// documentation said "three-state"; the record has always had four.)
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BudgetLedgerStateKind {
    PreflightRefused,
    DispatchedInFlight,
    OutcomeUnknown,
    Settled,
}

impl BudgetLedgerStateKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::PreflightRefused => "PreflightRefused",
            Self::DispatchedInFlight => "DispatchedInFlight",
            Self::OutcomeUnknown => "OutcomeUnknown",
            Self::Settled => "Settled",
        }
    }
}

/// Four-state exact integer micro-USD budget **observation record**
/// (`DECISION_CLOSURE_REGISTER.md` #8).
///
/// Classification (P1 repair): this type is an immutable *observation* of
/// a budget state, not reservation ownership and not a lifecycle
/// enforcer. It carries no reservation identity, so it cannot by itself
/// prevent duplicate settlement or establish global budget conservation;
/// copying it copies the observation, not a reservation. Unique
/// reservation identity, duplicate-settlement prevention, and global
/// conservation belong to the existing accountant layer
/// (`_v0::domain::budget::BudgetAccountant` on the round path), and this
/// record must not be cited as enforcing them.
///
/// The one invariant this record *does* own — `0 ≤ spent ≤ reserved` for
/// a settled observation — is enforced on **every** admission path
/// (RULE_RS_003): the fields are private, construction goes through
/// validated constructors, and deserialization routes through the same
/// validation. An invalid settled state cannot be constructed:
///
/// ```compile_fail
/// use omega_woland::woland_swarm_operad::BudgetLedgerState;
/// let _bad = BudgetLedgerState::Settled {
///     reserved_micro_usd: 1,
///     spent_micro_usd: 1_000_000,
/// };
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BudgetLedgerState {
    state: BudgetLedgerStateKind,
    reserved_micro_usd: u64,
    spent_micro_usd: Option<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
struct BudgetLedgerStateWire {
    state: BudgetLedgerStateKind,
    reserved_micro_usd: u64,
    spent_micro_usd: Option<u64>,
}

impl Serialize for BudgetLedgerState {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct;
        let mut out = serializer.serialize_struct("BudgetLedgerState", 3)?;
        out.serialize_field("state", &self.state)?;
        out.serialize_field("reserved_micro_usd", &self.reserved_micro_usd)?;
        out.serialize_field("spent_micro_usd", &self.spent_micro_usd)?;
        out.end()
    }
}

impl<'de> Deserialize<'de> for BudgetLedgerState {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let wire = BudgetLedgerStateWire::deserialize(deserializer)?;
        Self::from_parts(wire.state, wire.reserved_micro_usd, wire.spent_micro_usd)
            .map_err(serde::de::Error::custom)
    }
}

impl BudgetLedgerState {
    /// Validated constructor for every state. A `Settled` observation must
    /// carry `spent_micro_usd` with `spent ≤ reserved`; every other state
    /// must carry no spent value.
    pub fn from_parts(
        state: BudgetLedgerStateKind,
        reserved_micro_usd: u64,
        spent_micro_usd: Option<u64>,
    ) -> Result<Self, WolandSwarmError> {
        match (state, spent_micro_usd) {
            (BudgetLedgerStateKind::Settled, Some(spent)) => {
                if spent > reserved_micro_usd {
                    return Err(WolandSwarmError::new(
                        "BUDGET_OVERRUN",
                        format!("spent {spent} micro-USD exceeds reserved {reserved_micro_usd}"),
                    ));
                }
            }
            (BudgetLedgerStateKind::Settled, None) => {
                return Err(WolandSwarmError::new(
                    "INVALID_BUDGET_STATE",
                    "a Settled budget observation must carry spent_micro_usd",
                ));
            }
            (_, Some(_)) => {
                return Err(WolandSwarmError::new(
                    "INVALID_BUDGET_STATE",
                    format!(
                        "a {} budget observation must not carry spent_micro_usd",
                        state.as_str()
                    ),
                ));
            }
            (_, None) => {}
        }
        Ok(Self {
            state,
            reserved_micro_usd,
            spent_micro_usd,
        })
    }

    pub fn preflight_refused(reserved_micro_usd: u64) -> Self {
        Self {
            state: BudgetLedgerStateKind::PreflightRefused,
            reserved_micro_usd,
            spent_micro_usd: None,
        }
    }

    pub fn dispatched_in_flight(reserved_micro_usd: u64) -> Self {
        Self {
            state: BudgetLedgerStateKind::DispatchedInFlight,
            reserved_micro_usd,
            spent_micro_usd: None,
        }
    }

    pub fn outcome_unknown(reserved_micro_usd: u64) -> Self {
        Self {
            state: BudgetLedgerStateKind::OutcomeUnknown,
            reserved_micro_usd,
            spent_micro_usd: None,
        }
    }

    pub fn settled(
        reserved_micro_usd: u64,
        spent_micro_usd: u64,
    ) -> Result<Self, WolandSwarmError> {
        Self::from_parts(
            BudgetLedgerStateKind::Settled,
            reserved_micro_usd,
            Some(spent_micro_usd),
        )
    }

    pub fn state(&self) -> BudgetLedgerStateKind {
        self.state
    }

    pub fn reserved_micro_usd(&self) -> u64 {
        self.reserved_micro_usd
    }

    /// The actual spent amount; `Some` only for a `Settled` observation.
    pub fn spent_micro_usd(&self) -> Option<u64> {
        self.spent_micro_usd
    }

    /// Defense-in-depth revalidation of the record's own invariant.
    pub fn validate(&self) -> Result<(), WolandSwarmError> {
        let checked = Self::from_parts(self.state, self.reserved_micro_usd, self.spent_micro_usd)?;
        if checked != *self {
            return Err(WolandSwarmError::new(
                "INVALID_BUDGET_STATE",
                "budget observation does not satisfy its invariant",
            ));
        }
        Ok(())
    }

    /// Observed spend exposure: `0` when preflight-refused, the reserved
    /// amount while in flight or outcome-unknown (the amount at risk, not
    /// an actual spend), and the actual spent amount once settled.
    pub fn spend_micro_usd(&self) -> u64 {
        match self.state {
            BudgetLedgerStateKind::PreflightRefused => 0,
            BudgetLedgerStateKind::DispatchedInFlight | BudgetLedgerStateKind::OutcomeUnknown => {
                self.reserved_micro_usd
            }
            BudgetLedgerStateKind::Settled => self.spent_micro_usd.unwrap_or(0),
        }
    }

    pub fn reservation_released(&self) -> bool {
        matches!(
            self.state,
            BudgetLedgerStateKind::PreflightRefused | BudgetLedgerStateKind::Settled
        )
    }

    /// Records a settlement observation. Consumes this observation; note
    /// the classification above — settling a *clone* produces a second
    /// observation, and preventing duplicate settlement of one real
    /// reservation is the accountant layer's responsibility, not this
    /// record's.
    pub fn settle(self, spent_micro_usd: u64) -> Result<Self, WolandSwarmError> {
        match self.state {
            BudgetLedgerStateKind::DispatchedInFlight | BudgetLedgerStateKind::OutcomeUnknown => {
                Self::settled(self.reserved_micro_usd, spent_micro_usd)
            }
            BudgetLedgerStateKind::PreflightRefused => Err(WolandSwarmError::new(
                "INVALID_BUDGET_TRANSITION",
                "cannot settle a PreflightRefused reservation",
            )),
            BudgetLedgerStateKind::Settled => Err(WolandSwarmError::new(
                "INVALID_BUDGET_TRANSITION",
                "budget observation is already Settled",
            )),
        }
    }

    pub fn mark_outcome_unknown(self) -> Result<Self, WolandSwarmError> {
        match self.state {
            BudgetLedgerStateKind::DispatchedInFlight => {
                Ok(Self::outcome_unknown(self.reserved_micro_usd))
            }
            _ => Err(WolandSwarmError::new(
                "INVALID_BUDGET_TRANSITION",
                "only DispatchedInFlight can transition to OutcomeUnknown (no auto-refund)",
            )),
        }
    }
}

/// Evidence for one selected operand, bound into a composition receipt.
/// Binds the operand's identity, colours, DDC motif, the SHA-256 digest
/// of its admitted artifact bytes (its injection text), and its replay
/// evidence hash — enough to detect any post-issuance change to the
/// selection evidence (T36/T37 class) without storing the artifact itself.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(try_from = "SelectedOperandEvidenceWire")]
pub struct SelectedOperandEvidence {
    operand_id: String,
    source_colour: String,
    target_colour: String,
    ddc_motif: String,
    artifact_digest_sha256: String,
    replay_evidence_hash: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
struct SelectedOperandEvidenceWire {
    operand_id: String,
    source_colour: String,
    target_colour: String,
    ddc_motif: String,
    artifact_digest_sha256: String,
    replay_evidence_hash: String,
}

impl TryFrom<SelectedOperandEvidenceWire> for SelectedOperandEvidence {
    type Error = WolandSwarmError;

    fn try_from(wire: SelectedOperandEvidenceWire) -> Result<Self, Self::Error> {
        let evidence = Self {
            operand_id: wire.operand_id,
            source_colour: wire.source_colour,
            target_colour: wire.target_colour,
            ddc_motif: wire.ddc_motif,
            artifact_digest_sha256: wire.artifact_digest_sha256,
            replay_evidence_hash: wire.replay_evidence_hash,
        };
        evidence.validate()?;
        Ok(evidence)
    }
}

impl SelectedOperandEvidence {
    fn from_operand(op: &SkillOperandV1) -> Self {
        Self {
            operand_id: op.operand_id.clone(),
            source_colour: op.source_colour.clone(),
            target_colour: op.target_colour.clone(),
            ddc_motif: op.ddc_motif.clone(),
            artifact_digest_sha256: hex::encode(Sha256::digest(
                op.prompt_injection_text.as_bytes(),
            )),
            replay_evidence_hash: op.replay_evidence_hash.clone(),
        }
    }

    pub fn operand_id(&self) -> &str {
        &self.operand_id
    }

    pub fn source_colour(&self) -> &str {
        &self.source_colour
    }

    pub fn target_colour(&self) -> &str {
        &self.target_colour
    }

    pub fn ddc_motif(&self) -> &str {
        &self.ddc_motif
    }

    pub fn artifact_digest_sha256(&self) -> &str {
        &self.artifact_digest_sha256
    }

    pub fn replay_evidence_hash(&self) -> &str {
        &self.replay_evidence_hash
    }

    fn validate(&self) -> Result<(), WolandSwarmError> {
        if self.operand_id.trim().is_empty() {
            return Err(WolandSwarmError::new(
                "INVALID_OPERAND_EVIDENCE",
                "selected operand evidence must carry a non-empty operand_id",
            ));
        }
        validate_sha256_digest(
            &self.artifact_digest_sha256,
            "selected operand artifact_digest_sha256",
        )?;
        validate_ddc_motif(&self.ddc_motif)?;
        Ok(())
    }

    fn validate_within(&self, effective: &SwarmSpecialization) -> Result<(), WolandSwarmError> {
        self.validate()?;
        for (role, name) in [
            ("source", self.source_colour.as_str()),
            ("target", self.target_colour.as_str()),
        ] {
            if !effective.allows_colour_name(name) {
                return Err(WolandSwarmError::new(
                    "SPECIALIZATION_COLOUR_OUTSIDE_CHILD",
                    format!(
                        "selected operand '{}' {role} colour '{name}' is outside the narrowed child specialization",
                        self.operand_id
                    ),
                ));
            }
        }
        Ok(())
    }
}

/// Immune-screen evidence bound into a composition receipt: the digest
/// that was screened, the digest of the artifact actually admitted (the
/// composition requires them equal — T26), the adapter verdict, and the
/// screen's terms id.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(try_from = "ImmuneScreenEvidenceWire")]
pub struct ImmuneScreenEvidence {
    screened_artifact_digest_sha256: String,
    admitted_artifact_digest_sha256: String,
    verdict: ImmuneScreenAdapterVerdict,
    terms_id: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
struct ImmuneScreenEvidenceWire {
    screened_artifact_digest_sha256: String,
    admitted_artifact_digest_sha256: String,
    verdict: ImmuneScreenAdapterVerdict,
    terms_id: String,
}

impl TryFrom<ImmuneScreenEvidenceWire> for ImmuneScreenEvidence {
    type Error = WolandSwarmError;

    fn try_from(wire: ImmuneScreenEvidenceWire) -> Result<Self, Self::Error> {
        let evidence = Self {
            screened_artifact_digest_sha256: wire.screened_artifact_digest_sha256,
            admitted_artifact_digest_sha256: wire.admitted_artifact_digest_sha256,
            verdict: wire.verdict,
            terms_id: wire.terms_id,
        };
        evidence.validate()?;
        Ok(evidence)
    }
}

impl ImmuneScreenEvidence {
    pub fn screened_artifact_digest_sha256(&self) -> &str {
        &self.screened_artifact_digest_sha256
    }

    pub fn admitted_artifact_digest_sha256(&self) -> &str {
        &self.admitted_artifact_digest_sha256
    }

    pub fn verdict(&self) -> &ImmuneScreenAdapterVerdict {
        &self.verdict
    }

    pub fn terms_id(&self) -> &str {
        &self.terms_id
    }

    fn validate(&self) -> Result<(), WolandSwarmError> {
        validate_sha256_digest(
            &self.screened_artifact_digest_sha256,
            "immune screened_artifact_digest_sha256",
        )?;
        validate_sha256_digest(
            &self.admitted_artifact_digest_sha256,
            "immune admitted_artifact_digest_sha256",
        )?;
        if self.screened_artifact_digest_sha256 != self.admitted_artifact_digest_sha256 {
            return Err(WolandSwarmError::new(
                "IMMUNE_ARTIFACT_BINDING_MISMATCH",
                "immune screen screened a different artifact than the composition admitted",
            ));
        }
        if self.verdict != ImmuneScreenAdapterVerdict::AllowDiagnostic {
            return Err(WolandSwarmError::new(
                "IMMUNE_QUARANTINE",
                "a composition receipt cannot bind a quarantined immune verdict",
            ));
        }
        if self.terms_id.trim().is_empty() {
            return Err(WolandSwarmError::new(
                "INVALID_IMMUNE_EVIDENCE",
                "immune screen evidence must carry a non-empty terms_id",
            ));
        }
        Ok(())
    }
}

fn json_value<T: Serialize>(value: &T) -> Result<Value, WolandSwarmError> {
    serde_json::to_value(value)
        .map_err(|err| WolandSwarmError::new("CANONICAL_JSON_ERROR", err.to_string()))
}

fn canonicalize_map(map: BTreeMap<String, Value>) -> Result<String, WolandSwarmError> {
    let value = Value::Object(map.into_iter().collect());
    jcs::canonicalize_value(&value)
        .map_err(|err| WolandSwarmError::new("CANONICAL_JSON_ERROR", err.to_string()))
}

/// Sovereign non-authority **composition-certified** Woland operad receipt
/// (`AuthorityEffect: "None"`, `authorized_by: None`).
///
/// P0-003 repair: digest integrity is separated from composition
/// verification. This receipt binds the material evidence of the
/// composition — root and narrowed child specializations, the complete
/// seat outcomes, the complete stage sequence, the selected-operand
/// evidence, the immune-screen evidence, and the budget observation — into
/// its canonical payload. [`WolandOperadReceipt::verify`] checks the bound
/// evidence's internal consistency (including re-running the validators)
/// *and* the digest, so changing any bound evidence without the receipt
/// is detected, and `Verify(r) ⇒ AdmissibleReceipt(r)`: verification
/// enforces every invariant issuance enforces.
///
/// There is deliberately **no public issuance path** for this type: a
/// composition-certified receipt can be minted only by
/// [`WolandSwarmOperad::validate_and_issue_receipt`] after the full
/// validated composition has run. Digest-only records are available as
/// [`IntegrityOnlyReceipt`], whose type says what it attests.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(try_from = "WolandOperadReceiptWire")]
pub struct WolandOperadReceipt {
    receipt_id: String,
    seat: SeatId,
    stage: SwarmStage,
    ddc_trace: Vec<String>,
    holds_on: Vec<String>,
    supplies_terms: Vec<String>,
    authority_effect: String,
    authorized_by: Option<String>,
    completion: TrajectoryCompletion,
    root_specialization: SwarmSpecialization,
    child_specialization: SwarmSpecialization,
    seat_outcomes: Vec<SeatOutcome>,
    stages: Vec<SwarmStage>,
    selected_operands: Vec<SelectedOperandEvidence>,
    immune_screen: ImmuneScreenEvidence,
    budget: BudgetLedgerState,
    canonical_payload: String,
    digest_sha256: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
struct WolandOperadReceiptWire {
    receipt_id: String,
    seat: SeatId,
    stage: SwarmStage,
    ddc_trace: Vec<String>,
    holds_on: Vec<String>,
    supplies_terms: Vec<String>,
    authority_effect: String,
    authorized_by: Option<String>,
    completion: TrajectoryCompletion,
    root_specialization: SwarmSpecialization,
    child_specialization: SwarmSpecialization,
    seat_outcomes: Vec<SeatOutcome>,
    stages: Vec<SwarmStage>,
    selected_operands: Vec<SelectedOperandEvidence>,
    immune_screen: ImmuneScreenEvidence,
    budget: BudgetLedgerState,
    canonical_payload: String,
    digest_sha256: String,
}

impl TryFrom<WolandOperadReceiptWire> for WolandOperadReceipt {
    type Error = WolandSwarmError;

    fn try_from(wire: WolandOperadReceiptWire) -> Result<Self, Self::Error> {
        let receipt = Self {
            receipt_id: wire.receipt_id,
            seat: wire.seat,
            stage: wire.stage,
            ddc_trace: wire.ddc_trace,
            holds_on: wire.holds_on,
            supplies_terms: wire.supplies_terms,
            authority_effect: wire.authority_effect,
            authorized_by: wire.authorized_by,
            completion: wire.completion,
            root_specialization: wire.root_specialization,
            child_specialization: wire.child_specialization,
            seat_outcomes: wire.seat_outcomes,
            stages: wire.stages,
            selected_operands: wire.selected_operands,
            immune_screen: wire.immune_screen,
            budget: wire.budget,
            canonical_payload: wire.canonical_payload,
            digest_sha256: wire.digest_sha256,
        };
        receipt.verify()?;
        Ok(receipt)
    }
}

impl WolandOperadReceipt {
    /// Composition-only issuance. Private: called solely by
    /// [`WolandSwarmOperad::validate_and_issue_receipt`] with evidence the
    /// validated composition actually produced.
    #[allow(clippy::too_many_arguments)]
    fn issue_composition(
        receipt_id: String,
        root_specialization: SwarmSpecialization,
        child_specialization: SwarmSpecialization,
        seat_outcomes: Vec<SeatOutcome>,
        stages: Vec<SwarmStage>,
        ddc_ops: &[DdcOp],
        selected_operands: Vec<SelectedOperandEvidence>,
        immune_screen: ImmuneScreenEvidence,
        budget: BudgetLedgerState,
        holds_on: Vec<String>,
        supplies_terms: Vec<String>,
    ) -> Result<Self, WolandSwarmError> {
        let seat = seat_outcomes.last().map(|row| row.seat).ok_or_else(|| {
            WolandSwarmError::new("EMPTY_SEAT_OUTCOMES", "seat_outcomes must be non-empty")
        })?;
        let stage = stages.last().copied().ok_or_else(|| {
            WolandSwarmError::new("EMPTY_STAGE_SEQUENCE", "stage sequence must be non-empty")
        })?;
        let ddc_trace: Vec<String> = ddc_ops.iter().map(|op| op.letter().to_owned()).collect();
        let mut receipt = Self {
            receipt_id,
            seat,
            stage,
            ddc_trace,
            holds_on,
            supplies_terms,
            authority_effect: AUTHORITY_EFFECT_NONE.to_owned(),
            authorized_by: None,
            completion: TrajectoryCompletion::Complete,
            root_specialization,
            child_specialization,
            seat_outcomes,
            stages,
            selected_operands,
            immune_screen,
            budget,
            canonical_payload: String::new(),
            digest_sha256: String::new(),
        };
        receipt.canonical_payload = receipt.build_canonical_payload()?;
        receipt.digest_sha256 = hex::encode(Sha256::digest(receipt.canonical_payload.as_bytes()));
        receipt.verify()?;
        Ok(receipt)
    }

    fn build_canonical_payload(&self) -> Result<String, WolandSwarmError> {
        let mut map = BTreeMap::new();
        map.insert(
            "authority_effect".to_owned(),
            Value::String(AUTHORITY_EFFECT_NONE.to_owned()),
        );
        map.insert("authorized_by".to_owned(), Value::Null);
        map.insert("budget".to_owned(), json_value(&self.budget)?);
        map.insert(
            "child_specialization".to_owned(),
            json_value(&self.child_specialization)?,
        );
        map.insert("completion".to_owned(), json_value(&self.completion)?);
        map.insert(
            "ddc_trace".to_owned(),
            Value::Array(self.ddc_trace.iter().cloned().map(Value::String).collect()),
        );
        map.insert(
            "holds_on".to_owned(),
            Value::Array(self.holds_on.iter().cloned().map(Value::String).collect()),
        );
        map.insert("immune_screen".to_owned(), json_value(&self.immune_screen)?);
        map.insert(
            "receipt_id".to_owned(),
            Value::String(self.receipt_id.clone()),
        );
        map.insert(
            "root_specialization".to_owned(),
            json_value(&self.root_specialization)?,
        );
        map.insert(
            "seat".to_owned(),
            Value::String(self.seat.as_str().to_owned()),
        );
        map.insert("seat_outcomes".to_owned(), json_value(&self.seat_outcomes)?);
        map.insert(
            "selected_operands".to_owned(),
            json_value(&self.selected_operands)?,
        );
        map.insert(
            "stage".to_owned(),
            Value::String(self.stage.as_str().to_owned()),
        );
        map.insert("stages".to_owned(), json_value(&self.stages)?);
        map.insert(
            "supplies_terms".to_owned(),
            Value::Array(
                self.supplies_terms
                    .iter()
                    .cloned()
                    .map(Value::String)
                    .collect(),
            ),
        );
        canonicalize_map(map)
    }

    /// Every admission invariant, checked identically by issuance and by
    /// [`WolandOperadReceipt::verify`] (issuer/verifier agreement, P1).
    fn validate_bound_evidence(&self) -> Result<(), WolandSwarmError> {
        if self.receipt_id.trim().is_empty() {
            return Err(WolandSwarmError::new(
                "RECEIPT_TAMPERED",
                "receipt_id must be non-empty",
            ));
        }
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
        if self.holds_on.iter().any(|term| term.trim().is_empty()) {
            return Err(WolandSwarmError::new(
                "MISSING_TERMS",
                "holds_on entries must be non-blank",
            ));
        }
        if self
            .supplies_terms
            .iter()
            .any(|term| term.trim().is_empty())
        {
            return Err(WolandSwarmError::new(
                "MISSING_TERMS",
                "supplies_terms entries must be non-blank",
            ));
        }
        let trace_refs: Vec<&str> = self.ddc_trace.iter().map(String::as_str).collect();
        validate_ddc_trace(&trace_refs)?;
        if self.completion != TrajectoryCompletion::Complete {
            return Err(WolandSwarmError::new(
                "INCOMPLETE_TRAJECTORY",
                "a composition-certified receipt requires a complete terminal trajectory",
            ));
        }
        // The bound child must be a narrowing of the bound root, and the
        // bound selection must lie inside the bound child.
        self.root_specialization
            .narrow_to(&self.child_specialization)?;
        validate_complete_trajectory(&self.seat_outcomes, &self.stages)?;
        let last_seat = self.seat_outcomes.last().map(|row| row.seat);
        let last_stage = self.stages.last().copied();
        if last_seat != Some(self.seat) || last_stage != Some(self.stage) {
            return Err(WolandSwarmError::new(
                "RECEIPT_TAMPERED",
                "receipt seat/stage do not match the terminal markers of the bound evidence",
            ));
        }
        if self.selected_operands.is_empty() {
            return Err(WolandSwarmError::new(
                "EMPTY_SELECTED_OPERANDS",
                "a composition-certified receipt must bind at least one selected operand",
            ));
        }
        for evidence in &self.selected_operands {
            evidence.validate_within(&self.child_specialization)?;
        }
        self.immune_screen.validate()?;
        self.budget.validate()?;
        if self.budget.state() == BudgetLedgerStateKind::PreflightRefused {
            return Err(WolandSwarmError::new(
                "BUDGET_PREFLIGHT_REFUSED",
                "budget observation is in PreflightRefused state",
            ));
        }
        if self.budget.state() != BudgetLedgerStateKind::Settled {
            return Err(WolandSwarmError::new(
                "BUDGET_NOT_SETTLED",
                "a complete composition requires a Settled budget observation",
            ));
        }
        Ok(())
    }

    /// Composition verification: the bound evidence is internally
    /// consistent under the composition's own validators, and the
    /// canonical payload and digest bind exactly that evidence. This is
    /// stronger than digest integrity alone; for digest integrity alone,
    /// see [`IntegrityOnlyReceipt`].
    pub fn verify(&self) -> Result<(), WolandSwarmError> {
        self.validate_bound_evidence()?;
        let expected_payload = self.build_canonical_payload()?;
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

    pub fn receipt_id(&self) -> &str {
        &self.receipt_id
    }

    pub fn seat(&self) -> SeatId {
        self.seat
    }

    pub fn stage(&self) -> SwarmStage {
        self.stage
    }

    pub fn ddc_trace(&self) -> &[String] {
        &self.ddc_trace
    }

    pub fn holds_on(&self) -> &[String] {
        &self.holds_on
    }

    pub fn supplies_terms(&self) -> &[String] {
        &self.supplies_terms
    }

    pub fn authority_effect(&self) -> &str {
        &self.authority_effect
    }

    pub fn authorized_by(&self) -> Option<&str> {
        self.authorized_by.as_deref()
    }

    pub fn completion(&self) -> TrajectoryCompletion {
        self.completion
    }

    pub fn root_specialization(&self) -> &SwarmSpecialization {
        &self.root_specialization
    }

    pub fn child_specialization(&self) -> &SwarmSpecialization {
        &self.child_specialization
    }

    pub fn seat_outcomes(&self) -> &[SeatOutcome] {
        &self.seat_outcomes
    }

    pub fn stages(&self) -> &[SwarmStage] {
        &self.stages
    }

    pub fn selected_operands(&self) -> &[SelectedOperandEvidence] {
        &self.selected_operands
    }

    pub fn immune_screen(&self) -> &ImmuneScreenEvidence {
        &self.immune_screen
    }

    pub fn budget(&self) -> &BudgetLedgerState {
        &self.budget
    }

    pub fn canonical_payload(&self) -> &str {
        &self.canonical_payload
    }

    pub fn digest_sha256(&self) -> &str {
        &self.digest_sha256
    }

    /// A composition-certified receipt attests the validated composition.
    pub fn composition_certified(&self) -> bool {
        true
    }
}

/// A digest-integrity record **only**. It attests that its own canonical
/// payload and SHA-256 digest agree — nothing about any composition,
/// handoff, screen, or budget. It is a distinct type from
/// [`WolandOperadReceipt`] and cannot be converted into one; presenting
/// it as composition evidence is a category error the type system now
/// refuses.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(try_from = "IntegrityOnlyReceiptWire")]
pub struct IntegrityOnlyReceipt {
    receipt_id: String,
    seat: SeatId,
    stage: SwarmStage,
    ddc_trace: Vec<String>,
    holds_on: Vec<String>,
    supplies_terms: Vec<String>,
    authority_effect: String,
    authorized_by: Option<String>,
    canonical_payload: String,
    digest_sha256: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
struct IntegrityOnlyReceiptWire {
    receipt_id: String,
    seat: SeatId,
    stage: SwarmStage,
    ddc_trace: Vec<String>,
    holds_on: Vec<String>,
    supplies_terms: Vec<String>,
    authority_effect: String,
    authorized_by: Option<String>,
    canonical_payload: String,
    digest_sha256: String,
}

impl TryFrom<IntegrityOnlyReceiptWire> for IntegrityOnlyReceipt {
    type Error = WolandSwarmError;

    fn try_from(wire: IntegrityOnlyReceiptWire) -> Result<Self, Self::Error> {
        let receipt = Self {
            receipt_id: wire.receipt_id,
            seat: wire.seat,
            stage: wire.stage,
            ddc_trace: wire.ddc_trace,
            holds_on: wire.holds_on,
            supplies_terms: wire.supplies_terms,
            authority_effect: wire.authority_effect,
            authorized_by: wire.authorized_by,
            canonical_payload: wire.canonical_payload,
            digest_sha256: wire.digest_sha256,
        };
        receipt.verify_integrity()?;
        Ok(receipt)
    }
}

impl IntegrityOnlyReceipt {
    pub fn issue_integrity_only(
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
        let mut receipt = Self {
            receipt_id,
            seat,
            stage,
            ddc_trace,
            holds_on,
            supplies_terms,
            authority_effect: AUTHORITY_EFFECT_NONE.to_owned(),
            authorized_by: None,
            canonical_payload: String::new(),
            digest_sha256: String::new(),
        };
        receipt.canonical_payload = receipt.build_canonical_payload()?;
        receipt.digest_sha256 = hex::encode(Sha256::digest(receipt.canonical_payload.as_bytes()));
        receipt.verify_integrity()?;
        Ok(receipt)
    }

    fn build_canonical_payload(&self) -> Result<String, WolandSwarmError> {
        let mut map = BTreeMap::new();
        map.insert(
            "attestation".to_owned(),
            Value::String("integrity_only".to_owned()),
        );
        map.insert(
            "authority_effect".to_owned(),
            Value::String(AUTHORITY_EFFECT_NONE.to_owned()),
        );
        map.insert("authorized_by".to_owned(), Value::Null);
        map.insert(
            "ddc_trace".to_owned(),
            Value::Array(self.ddc_trace.iter().cloned().map(Value::String).collect()),
        );
        map.insert(
            "holds_on".to_owned(),
            Value::Array(self.holds_on.iter().cloned().map(Value::String).collect()),
        );
        map.insert(
            "receipt_id".to_owned(),
            Value::String(self.receipt_id.clone()),
        );
        map.insert(
            "seat".to_owned(),
            Value::String(self.seat.as_str().to_owned()),
        );
        map.insert(
            "stage".to_owned(),
            Value::String(self.stage.as_str().to_owned()),
        );
        map.insert(
            "supplies_terms".to_owned(),
            Value::Array(
                self.supplies_terms
                    .iter()
                    .cloned()
                    .map(Value::String)
                    .collect(),
            ),
        );
        canonicalize_map(map)
    }

    /// Integrity verification only: admission invariants plus payload /
    /// digest agreement. Enforces the same invariants issuance enforces,
    /// including the non-empty `receipt_id`.
    pub fn verify_integrity(&self) -> Result<(), WolandSwarmError> {
        if self.receipt_id.trim().is_empty() {
            return Err(WolandSwarmError::new(
                "RECEIPT_TAMPERED",
                "receipt_id must be non-empty",
            ));
        }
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
        if self.holds_on.iter().any(|term| term.trim().is_empty()) {
            return Err(WolandSwarmError::new(
                "MISSING_TERMS",
                "holds_on entries must be non-blank",
            ));
        }
        let trace_refs: Vec<&str> = self.ddc_trace.iter().map(String::as_str).collect();
        validate_ddc_trace(&trace_refs)?;
        let expected_payload = self.build_canonical_payload()?;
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

    /// What this record attests: digest integrity only, never a composition.
    pub fn attestation(&self) -> &'static str {
        "integrity_only"
    }

    /// An integrity-only record is never composition-certified.
    pub fn composition_certified(&self) -> bool {
        false
    }

    pub fn receipt_id(&self) -> &str {
        &self.receipt_id
    }

    pub fn canonical_payload(&self) -> &str {
        &self.canonical_payload
    }

    pub fn digest_sha256(&self) -> &str {
        &self.digest_sha256
    }
}

/// Top-level Woland Swarm Operad validator combining effective
/// specialization narrowing, declared-blind handoff, stage/DDC checks,
/// operand bounds, artifact-bound two-signal immune screening, and the
/// budget observation. A successful run is a **complete** terminal
/// trajectory and mints a composition-certified [`WolandOperadReceipt`]
/// binding the evidence it consumed.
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
    ) -> Result<
        (
            WolandOperadReceipt,
            Vec<&'a SkillOperandV1>,
            ImmuneScreenAdapterVerdict,
        ),
        WolandSwarmError,
    > {
        // P0-001: the narrowed specialization is used, not discarded. It
        // constrains operand selection below and is bound into the receipt.
        let narrowed = self.root_specialization.narrow_to(child_specialization)?;
        // Terminal cross-condition: a composition-certified receipt
        // requires a complete trajectory, not merely a valid prefix.
        validate_complete_trajectory(seat_outcomes, stages)?;
        let ddc_ops = validate_ddc_trace(ddc_letters)?;
        let selected_operands = select_bounded_skill_operands_within_specialization(
            operands,
            target_colour,
            &narrowed,
        )?;
        if selected_operands.is_empty() {
            return Err(WolandSwarmError::new(
                "EMPTY_SELECTED_OPERANDS",
                "a composition-certified receipt requires at least one selected operand to bind and screen",
            ));
        }
        // P1 immune binding: the screen must have screened the artifact
        // actually admitted — the selected operands' admitted bytes — not
        // an independently supplied object.
        let admitted_digest = admitted_artifact_digest(&selected_operands);
        let screened_digest = hex::encode(&immune_request.candidate_sha256);
        let canonical_digest = hex::encode(Sha256::digest(&immune_request.canonical_bytes));
        if screened_digest != canonical_digest || screened_digest != admitted_digest {
            return Err(WolandSwarmError::new(
                "IMMUNE_ARTIFACT_BINDING_MISMATCH",
                format!(
                    "immune screen artifact (candidate {screened_digest}, canonical bytes {canonical_digest}) does not match the admitted artifact {admitted_digest}"
                ),
            ));
        }
        let immune_verdict = screen_with_immune_port(immune_port, immune_request)?;
        if let ImmuneScreenAdapterVerdict::Quarantine { .. } = immune_verdict {
            return Err(WolandSwarmError::new(
                "IMMUNE_QUARANTINE",
                "two-signal immune gate quarantined candidate",
            ));
        }
        budget.validate()?;
        if budget.state() == BudgetLedgerStateKind::PreflightRefused {
            return Err(WolandSwarmError::new(
                "BUDGET_PREFLIGHT_REFUSED",
                "budget observation is in PreflightRefused state",
            ));
        }
        if budget.state() != BudgetLedgerStateKind::Settled {
            return Err(WolandSwarmError::new(
                "BUDGET_NOT_SETTLED",
                "a complete composition requires a Settled budget observation; an unsettled reservation cannot claim terminal completion",
            ));
        }
        let selected_evidence: Vec<SelectedOperandEvidence> = selected_operands
            .iter()
            .map(|op| SelectedOperandEvidence::from_operand(op))
            .collect();
        let immune_evidence = ImmuneScreenEvidence {
            screened_artifact_digest_sha256: screened_digest,
            admitted_artifact_digest_sha256: admitted_digest,
            verdict: immune_verdict.clone(),
            terms_id: immune_request.terms_id.clone(),
        };
        let receipt = WolandOperadReceipt::issue_composition(
            receipt_id.into(),
            self.root_specialization.clone(),
            narrowed,
            seat_outcomes.to_vec(),
            stages.to_vec(),
            &ddc_ops,
            selected_evidence,
            immune_evidence,
            budget,
            holds_on,
            supplies_terms,
        )?;
        Ok((receipt, selected_operands, immune_verdict))
    }
}
