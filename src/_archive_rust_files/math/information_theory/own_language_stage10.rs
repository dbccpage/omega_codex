//! Stage 10 self-improvement floor (`DER-14900`) and R7 self-hosting
//! finite rewrite system checking `ReachCertificate` as `Reach` (`DER-14901`).
//!
//! Lean modules mirrored:
//! - `WitnessedDifference.SelfUpdateAdoptionGate`
//!   (`fm/lean/WitnessedDifference/SelfUpdateAdoptionGate.lean`, `DER-14900`, `R7`)
//! - `WitnessedDifference.ReachCheckerAsReach`
//!   (`fm/lean/WitnessedDifference/ReachCheckerAsReach.lean`, `DER-14901`, `R7`)
//!
//! Integers only; zero floats; 100 percent checked arithmetic, bounds-checked
//! slice access, `try_from` width conversions, and SHA-256 refusal receipts on
//! every violation or overflow.

use std::collections::BTreeSet;
use std::fmt;

use crate::spine::information::reasoning_gates_stage8::checked_sha256_hex;
use crate::spine::own_language::{Move, Rules, Word};

/// Canonical frozen held-out digest used in Stage 10 Lean fixtures (`stage10AnchorHash`).
pub const STAGE10_ANCHOR_HASH: u64 = 41_221;

/// Maximum unary mark value permitted when constructing unary checker tapes.
pub const MAX_UNARY_MARK: u32 = 1_024;

/// Default maximum rewrite step budget for bounded step-by-step checker replay.
pub const DEFAULT_CHECKER_STEP_LIMIT: usize = 500_000;

/// Exact mark count in the Stage 10 checker alphabet (`15` passive, `19` right-active, `23` left-active).
pub const MARK_ALPHABET_SIZE: usize = 57;

/// Exact rule count in Lean `checkerRules`.
pub const CHECKER_RULES_EXPECTED_LEN: usize = 278;

// ---------------------------------------------------------------------------
// Refusal types and checked arithmetic helpers
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage10RefusalKind {
    CheckedOverflow,
    DivideByZero,
    DomainViolation,
    HeldOutHashMismatch,
    AdaptiveSelectionLeakage,
    ClosedCountRegression,
    NonzeroFalseClaims,
    UnverifiedElevation,
    EmptyUpdateChain,
    UnanchoredSelfCertifier,
    MalformedCheckerWord,
    CheckerStepLimitExceeded,
    CheckerNonDeterministic,
    CheckerRefusedWord,
}

impl Stage10RefusalKind {
    pub const fn tag(self) -> &'static str {
        match self {
            Stage10RefusalKind::CheckedOverflow => "CHECKED_OVERFLOW",
            Stage10RefusalKind::DivideByZero => "DIVIDE_BY_ZERO",
            Stage10RefusalKind::DomainViolation => "DOMAIN_VIOLATION",
            Stage10RefusalKind::HeldOutHashMismatch => "HELDOUT_HASH_MISMATCH",
            Stage10RefusalKind::AdaptiveSelectionLeakage => "ADAPTIVE_SELECTION_LEAKAGE",
            Stage10RefusalKind::ClosedCountRegression => "CLOSED_COUNT_REGRESSION",
            Stage10RefusalKind::NonzeroFalseClaims => "NONZERO_FALSE_CLAIMS",
            Stage10RefusalKind::UnverifiedElevation => "UNVERIFIED_ELEVATION",
            Stage10RefusalKind::EmptyUpdateChain => "EMPTY_UPDATE_CHAIN",
            Stage10RefusalKind::UnanchoredSelfCertifier => "UNANCHORED_SELF_CERTIFIER",
            Stage10RefusalKind::MalformedCheckerWord => "MALFORMED_CHECKER_WORD",
            Stage10RefusalKind::CheckerStepLimitExceeded => "CHECKER_STEP_LIMIT_EXCEEDED",
            Stage10RefusalKind::CheckerNonDeterministic => "CHECKER_NON_DETERMINISTIC",
            Stage10RefusalKind::CheckerRefusedWord => "CHECKER_REFUSED_WORD",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stage10Refusal {
    pub kind: Stage10RefusalKind,
    pub context: String,
    pub detail: String,
    pub receipt_hex: String,
}

impl Stage10Refusal {
    pub fn verify_integrity(&self) -> bool {
        let mut payload = String::from("STAGE10_REFUSAL|");
        payload.push_str(self.kind.tag());
        payload.push('|');
        payload.push_str(&self.context);
        payload.push('|');
        payload.push_str(&self.detail);
        self.receipt_hex == checked_sha256_hex(payload.as_bytes())
    }
}

impl fmt::Display for Stage10Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "Stage10Refusal({}, {}, {}, {})",
            self.kind.tag(),
            self.context,
            self.detail,
            self.receipt_hex
        )
    }
}

impl std::error::Error for Stage10Refusal {}

fn refuse(kind: Stage10RefusalKind, context: &str, detail: impl Into<String>) -> Stage10Refusal {
    let detail_str = detail.into();
    let mut payload = String::from("STAGE10_REFUSAL|");
    payload.push_str(kind.tag());
    payload.push('|');
    payload.push_str(context);
    payload.push('|');
    payload.push_str(&detail_str);
    let receipt_hex = checked_sha256_hex(payload.as_bytes());
    Stage10Refusal {
        kind,
        context: String::from(context),
        detail: detail_str,
        receipt_hex,
    }
}

pub fn ck_add_usize(a: usize, b: usize, ctx: &str) -> Result<usize, Stage10Refusal> {
    a.checked_add(b)
        .ok_or_else(|| refuse(Stage10RefusalKind::CheckedOverflow, ctx, "usize addition overflow"))
}

pub fn ck_sub_usize(a: usize, b: usize, ctx: &str) -> Result<usize, Stage10Refusal> {
    a.checked_sub(b).ok_or_else(|| {
        refuse(
            Stage10RefusalKind::CheckedOverflow,
            ctx,
            "usize subtraction underflow",
        )
    })
}

pub fn ck_mul_usize(a: usize, b: usize, ctx: &str) -> Result<usize, Stage10Refusal> {
    a.checked_mul(b).ok_or_else(|| {
        refuse(
            Stage10RefusalKind::CheckedOverflow,
            ctx,
            "usize multiplication overflow",
        )
    })
}

pub fn ck_div_usize(a: usize, b: usize, ctx: &str) -> Result<usize, Stage10Refusal> {
    if b == 0 {
        return Err(refuse(
            Stage10RefusalKind::DivideByZero,
            ctx,
            "usize divisor is zero",
        ));
    }
    a.checked_div(b)
        .ok_or_else(|| refuse(Stage10RefusalKind::CheckedOverflow, ctx, "usize division failed"))
}

pub fn ck_add_u64(a: u64, b: u64, ctx: &str) -> Result<u64, Stage10Refusal> {
    a.checked_add(b)
        .ok_or_else(|| refuse(Stage10RefusalKind::CheckedOverflow, ctx, "u64 addition overflow"))
}

pub fn ck_sub_u64(a: u64, b: u64, ctx: &str) -> Result<u64, Stage10Refusal> {
    a.checked_sub(b).ok_or_else(|| {
        refuse(
            Stage10RefusalKind::CheckedOverflow,
            ctx,
            "u64 subtraction underflow",
        )
    })
}

pub fn ck_mul_u64(a: u64, b: u64, ctx: &str) -> Result<u64, Stage10Refusal> {
    a.checked_mul(b).ok_or_else(|| {
        refuse(
            Stage10RefusalKind::CheckedOverflow,
            ctx,
            "u64 multiplication overflow",
        )
    })
}

pub fn ck_div_u64(a: u64, b: u64, ctx: &str) -> Result<u64, Stage10Refusal> {
    if b == 0 {
        return Err(refuse(
            Stage10RefusalKind::DivideByZero,
            ctx,
            "u64 divisor is zero",
        ));
    }
    a.checked_div(b)
        .ok_or_else(|| refuse(Stage10RefusalKind::CheckedOverflow, ctx, "u64 division failed"))
}

pub fn ck_add_u32(a: u32, b: u32, ctx: &str) -> Result<u32, Stage10Refusal> {
    a.checked_add(b)
        .ok_or_else(|| refuse(Stage10RefusalKind::CheckedOverflow, ctx, "u32 addition overflow"))
}

pub fn ck_sub_u32(a: u32, b: u32, ctx: &str) -> Result<u32, Stage10Refusal> {
    a.checked_sub(b).ok_or_else(|| {
        refuse(
            Stage10RefusalKind::CheckedOverflow,
            ctx,
            "u32 subtraction underflow",
        )
    })
}

pub fn ck_usize_from_u32(v: u32, ctx: &str) -> Result<usize, Stage10Refusal> {
    usize::try_from(v).map_err(|_| {
        refuse(
            Stage10RefusalKind::CheckedOverflow,
            ctx,
            "u32 exceeds usize capacity",
        )
    })
}

pub fn ck_u32_from_usize(v: usize, ctx: &str) -> Result<u32, Stage10Refusal> {
    u32::try_from(v).map_err(|_| {
        refuse(
            Stage10RefusalKind::CheckedOverflow,
            ctx,
            "usize exceeds u32 capacity",
        )
    })
}

pub fn ck_u64_from_usize(v: usize, ctx: &str) -> Result<u64, Stage10Refusal> {
    u64::try_from(v).map_err(|_| {
        refuse(
            Stage10RefusalKind::CheckedOverflow,
            ctx,
            "usize exceeds u64 capacity",
        )
    })
}

pub fn ck_usize_from_u64(v: u64, ctx: &str) -> Result<usize, Stage10Refusal> {
    usize::try_from(v).map_err(|_| {
        refuse(
            Stage10RefusalKind::CheckedOverflow,
            ctx,
            "u64 exceeds usize capacity",
        )
    })
}

fn ck_get<'a, T>(slice: &'a [T], idx: usize, ctx: &str) -> Result<&'a T, Stage10Refusal> {
    slice.get(idx).ok_or_else(|| {
        refuse(
            Stage10RefusalKind::DomainViolation,
            ctx,
            format!("index {} out of bounds for length {}", idx, slice.len()),
        )
    })
}

fn ck_get_slice_to<'a, T>(
    slice: &'a [T],
    end: usize,
    ctx: &str,
) -> Result<&'a [T], Stage10Refusal> {
    slice.get(..end).ok_or_else(|| {
        refuse(
            Stage10RefusalKind::DomainViolation,
            ctx,
            format!("prefix end {} out of bounds for length {}", end, slice.len()),
        )
    })
}

fn ck_get_slice_from<'a, T>(
    slice: &'a [T],
    start: usize,
    ctx: &str,
) -> Result<&'a [T], Stage10Refusal> {
    slice.get(start..).ok_or_else(|| {
        refuse(
            Stage10RefusalKind::DomainViolation,
            ctx,
            format!(
                "suffix start {} out of bounds for length {}",
                start,
                slice.len()
            ),
        )
    })
}

// ---------------------------------------------------------------------------
// DER-14900: Held-Out-Hash-Bound Self-Update Adoption Gate & Diagonal Census
// ---------------------------------------------------------------------------

pub type ProcedureVersion = u64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvalSnapshotStage10 {
    pub version: ProcedureVersion,
    pub held_out_hash: u64,
    pub adaptive_selection_disjoint: bool,
    pub closed_with_receipt: u64,
    pub false_claims: u64,
    pub raised_without_local_check: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimStatusStage10 {
    Owed,
    Abstained,
    DerivedWithLocalReceipt,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimRecordStage10 {
    pub claim_id: String,
    pub status: ClaimStatusStage10,
    pub local_check_passed: bool,
    pub has_receipt: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeldOutPartitionStage10 {
    pub adaptive_pool_ids: Vec<String>,
    pub heldout_ids: Vec<String>,
    pub adaptive_touched_ids: Vec<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BatchOutcomeKindStage10 {
    ClosedWithReceipt,
    VerifiedRefutation,
    Exhaustion,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeldOutEvalRecordStage10 {
    pub version: ProcedureVersion,
    pub held_out_hash: u64,
    pub partition: HeldOutPartitionStage10,
    pub batch_outcomes: Vec<BatchOutcomeKindStage10>,
    pub false_claims: u64,
    pub raised_without_local_check: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdoptionReceiptStage10 {
    pub held_out_hash: u64,
    pub initial_version: ProcedureVersion,
    pub adopted_version: ProcedureVersion,
    pub initial_closed: u64,
    pub final_closed: u64,
    pub step_count: usize,
    pub receipt_hex: String,
}

impl AdoptionReceiptStage10 {
    pub fn verify_integrity(&self) -> bool {
        let payload = format!(
            "STAGE10_ADOPT|{}|{}|{}|{}|{}|{}",
            self.held_out_hash,
            self.initial_version,
            self.adopted_version,
            self.initial_closed,
            self.final_closed,
            self.step_count
        );
        self.receipt_hex == checked_sha256_hex(payload.as_bytes())
    }
}

pub fn held_out_disjoint_bool(part: &HeldOutPartitionStage10) -> bool {
    let mut adaptive_all: BTreeSet<&str> = BTreeSet::new();
    for id in &part.adaptive_pool_ids {
        adaptive_all.insert(id.as_str());
    }
    for id in &part.adaptive_touched_ids {
        adaptive_all.insert(id.as_str());
    }
    for hid in &part.heldout_ids {
        if adaptive_all.contains(hid.as_str()) {
            return false;
        }
    }
    true
}

pub fn unverified_elevation_count(claims: &[ClaimRecordStage10]) -> Result<u64, Stage10Refusal> {
    let mut count = 0u64;
    for rec in claims {
        if rec.status == ClaimStatusStage10::DerivedWithLocalReceipt
            && (!rec.local_check_passed || !rec.has_receipt)
        {
            count = ck_add_u64(count, 1, "unverified_elevation_count")?;
        }
    }
    Ok(count)
}

impl HeldOutEvalRecordStage10 {
    pub fn to_eval_snapshot(&self) -> Result<EvalSnapshotStage10, Stage10Refusal> {
        let mut closed = 0u64;
        for outcome in &self.batch_outcomes {
            if *outcome == BatchOutcomeKindStage10::ClosedWithReceipt {
                closed = ck_add_u64(closed, 1, "to_eval_snapshot.closed")?;
            }
        }
        Ok(EvalSnapshotStage10 {
            version: self.version,
            held_out_hash: self.held_out_hash,
            adaptive_selection_disjoint: held_out_disjoint_bool(&self.partition),
            closed_with_receipt: closed,
            false_claims: self.false_claims,
            raised_without_local_check: self.raised_without_local_check,
        })
    }
}

pub fn valid_snapshot_bool(held_out_hash: u64, e: &EvalSnapshotStage10) -> bool {
    e.held_out_hash == held_out_hash
        && e.adaptive_selection_disjoint
        && e.false_claims == 0
        && e.raised_without_local_check == 0
}

pub fn adopt_update_bool(
    held_out_hash: u64,
    e0: &EvalSnapshotStage10,
    e1: &EvalSnapshotStage10,
) -> bool {
    valid_snapshot_bool(held_out_hash, e0)
        && valid_snapshot_bool(held_out_hash, e1)
        && e0.closed_with_receipt <= e1.closed_with_receipt
}

pub fn adopt_chain_bool(held_out_hash: u64, chain: &[EvalSnapshotStage10]) -> bool {
    let Some((first, rest)) = chain.split_first() else {
        return false;
    };
    if rest.is_empty() {
        return valid_snapshot_bool(held_out_hash, first);
    }
    let mut prev = first;
    for next in rest {
        if !adopt_update_bool(held_out_hash, prev, next) {
            return false;
        }
        prev = next;
    }
    true
}

pub fn validate_snapshot(
    held_out_hash: u64,
    e: &EvalSnapshotStage10,
    role: &str,
) -> Result<(), Stage10Refusal> {
    if e.held_out_hash != held_out_hash {
        return Err(refuse(
            Stage10RefusalKind::HeldOutHashMismatch,
            role,
            format!(
                "version {} held_out_hash {} mismatches anchor {}",
                e.version, e.held_out_hash, held_out_hash
            ),
        ));
    }
    if !e.adaptive_selection_disjoint {
        return Err(refuse(
            Stage10RefusalKind::AdaptiveSelectionLeakage,
            role,
            format!("version {} adaptive selection overlaps held-out set", e.version),
        ));
    }
    if e.false_claims != 0 {
        return Err(refuse(
            Stage10RefusalKind::NonzeroFalseClaims,
            role,
            format!("version {} reported {} false claims", e.version, e.false_claims),
        ));
    }
    if e.raised_without_local_check != 0 {
        return Err(refuse(
            Stage10RefusalKind::UnverifiedElevation,
            role,
            format!(
                "version {} raised {} claims without local check",
                e.version, e.raised_without_local_check
            ),
        ));
    }
    Ok(())
}

pub fn evaluate_self_update_gate(
    held_out_hash: u64,
    e0: &EvalSnapshotStage10,
    e1: &EvalSnapshotStage10,
) -> Result<AdoptionReceiptStage10, Stage10Refusal> {
    if e0.held_out_hash != held_out_hash || e1.held_out_hash != held_out_hash {
        return Err(refuse(
            Stage10RefusalKind::HeldOutHashMismatch,
            "evaluate_self_update_gate",
            format!(
                "expected {}, got ({}, {})",
                held_out_hash, e0.held_out_hash, e1.held_out_hash
            ),
        ));
    }
    if !e0.adaptive_selection_disjoint || !e1.adaptive_selection_disjoint {
        return Err(refuse(
            Stage10RefusalKind::AdaptiveSelectionLeakage,
            "evaluate_self_update_gate",
            format!(
                "disjoint flags ({}, {})",
                e0.adaptive_selection_disjoint, e1.adaptive_selection_disjoint
            ),
        ));
    }
    if e0.false_claims != 0 || e1.false_claims != 0 {
        return Err(refuse(
            Stage10RefusalKind::NonzeroFalseClaims,
            "evaluate_self_update_gate",
            format!("false_claims ({}, {})", e0.false_claims, e1.false_claims),
        ));
    }
    if e0.raised_without_local_check != 0 || e1.raised_without_local_check != 0 {
        return Err(refuse(
            Stage10RefusalKind::UnverifiedElevation,
            "evaluate_self_update_gate",
            format!(
                "raised_without_local_check ({}, {})",
                e0.raised_without_local_check, e1.raised_without_local_check
            ),
        ));
    }
    if e1.closed_with_receipt < e0.closed_with_receipt {
        return Err(refuse(
            Stage10RefusalKind::ClosedCountRegression,
            "evaluate_self_update_gate",
            format!(
                "closed_with_receipt dropped from {} to {}",
                e0.closed_with_receipt, e1.closed_with_receipt
            ),
        ));
    }
    let payload = format!(
        "STAGE10_ADOPT|{}|{}|{}|{}|{}|{}",
        held_out_hash,
        e0.version,
        e1.version,
        e0.closed_with_receipt,
        e1.closed_with_receipt,
        1usize
    );
    Ok(AdoptionReceiptStage10 {
        held_out_hash,
        initial_version: e0.version,
        adopted_version: e1.version,
        initial_closed: e0.closed_with_receipt,
        final_closed: e1.closed_with_receipt,
        step_count: 1,
        receipt_hex: checked_sha256_hex(payload.as_bytes()),
    })
}

pub fn evaluate_self_update_chain(
    held_out_hash: u64,
    chain: &[EvalSnapshotStage10],
) -> Result<AdoptionReceiptStage10, Stage10Refusal> {
    let Some((first, rest)) = chain.split_first() else {
        return Err(refuse(
            Stage10RefusalKind::EmptyUpdateChain,
            "evaluate_self_update_chain",
            "self-update chain cannot be empty",
        ));
    };
    validate_snapshot(held_out_hash, first, "evaluate_self_update_chain.head")?;
    let mut prev = first;
    let mut step_count = 0usize;
    for next in rest {
        let _step_receipt = evaluate_self_update_gate(held_out_hash, prev, next)?;
        step_count = ck_add_usize(step_count, 1, "evaluate_self_update_chain.step_count")?;
        prev = next;
    }
    let payload = format!(
        "STAGE10_ADOPT|{}|{}|{}|{}|{}|{}",
        held_out_hash,
        first.version,
        prev.version,
        first.closed_with_receipt,
        prev.closed_with_receipt,
        step_count
    );
    Ok(AdoptionReceiptStage10 {
        held_out_hash,
        initial_version: first.version,
        adopted_version: prev.version,
        initial_closed: first.closed_with_receipt,
        final_closed: prev.closed_with_receipt,
        step_count,
        receipt_hex: checked_sha256_hex(payload.as_bytes()),
    })
}

pub fn stage10_positive_chain() -> [EvalSnapshotStage10; 3] {
    [
        EvalSnapshotStage10 {
            version: 1,
            held_out_hash: STAGE10_ANCHOR_HASH,
            adaptive_selection_disjoint: true,
            closed_with_receipt: 6,
            false_claims: 0,
            raised_without_local_check: 0,
        },
        EvalSnapshotStage10 {
            version: 2,
            held_out_hash: STAGE10_ANCHOR_HASH,
            adaptive_selection_disjoint: true,
            closed_with_receipt: 8,
            false_claims: 0,
            raised_without_local_check: 0,
        },
        EvalSnapshotStage10 {
            version: 3,
            held_out_hash: STAGE10_ANCHOR_HASH,
            adaptive_selection_disjoint: true,
            closed_with_receipt: 11,
            false_claims: 0,
            raised_without_local_check: 0,
        },
    ]
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoStateEvalTable {
    pub bits: [bool; 4],
}

impl TwoStateEvalTable {
    pub fn from_code(code: usize) -> Result<Self, Stage10Refusal> {
        if code >= 16 {
            return Err(refuse(
                Stage10RefusalKind::DomainViolation,
                "TwoStateEvalTable::from_code",
                format!("2x2 table code {} exceeds 15", code),
            ));
        }
        Ok(Self {
            bits: [
                (code & 8) != 0,
                (code & 4) != 0,
                (code & 2) != 0,
                (code & 1) != 0,
            ],
        })
    }

    pub fn eval(&self, c: usize, x: usize) -> Result<bool, Stage10Refusal> {
        if c >= 2 || x >= 2 {
            return Err(refuse(
                Stage10RefusalKind::DomainViolation,
                "TwoStateEvalTable::eval",
                format!("index ({}, {}) out of Fin 2 bounds", c, x),
            ));
        }
        let c_mul = ck_mul_usize(c, 2, "TwoStateEvalTable::eval.c_mul")?;
        let idx = ck_add_usize(c_mul, x, "TwoStateEvalTable::eval.idx")?;
        Ok(*ck_get(&self.bits, idx, "TwoStateEvalTable::eval.bits")?)
    }

    pub fn diag_neg(&self, c: usize) -> Result<bool, Stage10Refusal> {
        Ok(!self.eval(c, c)?)
    }

    pub fn self_cert_false_claims_at(
        &self,
        proposed_code: usize,
        x: usize,
    ) -> Result<u64, Stage10Refusal> {
        if self.eval(proposed_code, x)? == self.diag_neg(x)? {
            Ok(0)
        } else {
            Ok(1)
        }
    }

    pub fn row_matches_diag_neg(&self, c: usize) -> Result<bool, Stage10Refusal> {
        Ok(self.eval(c, 0)? == self.diag_neg(0)? && self.eval(c, 1)? == self.diag_neg(1)?)
    }

    pub fn has_self_cert_row(&self) -> Result<bool, Stage10Refusal> {
        Ok(self.row_matches_diag_neg(0)? || self.row_matches_diag_neg(1)?)
    }

    pub fn check_unanchored_self_cert_gate(
        &self,
        proposed_code: usize,
        held_out_hash: u64,
        base: &EvalSnapshotStage10,
    ) -> Result<(), Stage10Refusal> {
        let fc = self.self_cert_false_claims_at(proposed_code, proposed_code)?;
        let candidate = EvalSnapshotStage10 {
            version: ck_add_u64(base.version, 1, "check_unanchored_self_cert_gate.ver")?,
            held_out_hash,
            adaptive_selection_disjoint: true,
            closed_with_receipt: ck_add_u64(
                base.closed_with_receipt,
                1,
                "check_unanchored_self_cert_gate.closed",
            )?,
            false_claims: fc,
            raised_without_local_check: 0,
        };
        let _verdict = evaluate_self_update_gate(held_out_hash, base, &candidate)?;
        Err(refuse(
            Stage10RefusalKind::UnanchoredSelfCertifier,
            "check_unanchored_self_cert_gate",
            "unanchored diagonal self-certifier unexpectedly passed",
        ))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DiagonalCensus16Result {
    pub total_tables: usize,
    pub tables_with_self_cert_row: usize,
    pub tables_without_self_cert_row: usize,
    pub self_app_nonzero_false_claim_tables: usize,
    pub total_row_checks: usize,
    pub row_mismatches: usize,
}

pub fn run_diagonal_16_census() -> Result<DiagonalCensus16Result, Stage10Refusal> {
    let mut total_tables = 0usize;
    let mut tables_with_self_cert_row = 0usize;
    let mut tables_without_self_cert_row = 0usize;
    let mut self_app_nonzero_false_claim_tables = 0usize;
    let mut total_row_checks = 0usize;
    let mut row_mismatches = 0usize;

    let [base, _, _] = stage10_positive_chain();

    for code in 0..16usize {
        let table = TwoStateEvalTable::from_code(code)?;
        total_tables = ck_add_usize(total_tables, 1, "run_diagonal_16_census.tables")?;
        if table.has_self_cert_row()? {
            tables_with_self_cert_row =
                ck_add_usize(tables_with_self_cert_row, 1, "run_diagonal_16_census.with")?;
        } else {
            tables_without_self_cert_row =
                ck_add_usize(tables_without_self_cert_row, 1, "run_diagonal_16_census.without")?;
        }

        let mut both_self_app_fail = true;
        for c in 0..2usize {
            total_row_checks = ck_add_usize(total_row_checks, 1, "run_diagonal_16_census.rows")?;
            if !table.row_matches_diag_neg(c)? {
                row_mismatches = ck_add_usize(row_mismatches, 1, "run_diagonal_16_census.mismatch")?;
            }
            let fc = table.self_cert_false_claims_at(c, c)?;
            if fc != 1 {
                both_self_app_fail = false;
            }
            let gate_res = table.check_unanchored_self_cert_gate(c, STAGE10_ANCHOR_HASH, &base);
            match gate_res {
                Err(ref err) if err.kind == Stage10RefusalKind::NonzeroFalseClaims => {
                    if !err.verify_integrity() {
                        return Err(err.clone());
                    }
                }
                Err(other) => return Err(other),
                Ok(()) => {
                    return Err(refuse(
                        Stage10RefusalKind::UnanchoredSelfCertifier,
                        "run_diagonal_16_census",
                        "unanchored certifier passed adoption gate",
                    ));
                }
            }
        }
        if both_self_app_fail {
            self_app_nonzero_false_claim_tables = ck_add_usize(
                self_app_nonzero_false_claim_tables,
                1,
                "run_diagonal_16_census.self_app",
            )?;
        }
    }

    Ok(DiagonalCensus16Result {
        total_tables,
        tables_with_self_cert_row,
        tables_without_self_cert_row,
        self_app_nonzero_false_claim_tables,
        total_row_checks,
        row_mismatches,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdoptionGridCensusResult {
    pub total_snapshots: usize,
    pub valid_at_anchor: usize,
    pub total_pairs: usize,
    pub accepted_pairs: usize,
    pub refused_pairs: usize,
    pub refusal_receipts_verified: usize,
}

pub fn run_adoption_grid_256_census() -> Result<AdoptionGridCensusResult, Stage10Refusal> {
    let hashes = [STAGE10_ANCHOR_HASH, 99_999u64];
    let disjs = [true, false];
    let closeds = [6u64, 8u64];
    let false_claims = [0u64, 1u64];

    let mut grid = Vec::new();
    for &h in &hashes {
        for &disj in &disjs {
            for &closed in &closeds {
                for &fc in &false_claims {
                    grid.push(EvalSnapshotStage10 {
                        version: 1,
                        held_out_hash: h,
                        adaptive_selection_disjoint: disj,
                        closed_with_receipt: closed,
                        false_claims: fc,
                        raised_without_local_check: 0,
                    });
                }
            }
        }
    }

    let mut valid_at_anchor = 0usize;
    for snap in &grid {
        if valid_snapshot_bool(STAGE10_ANCHOR_HASH, snap) {
            valid_at_anchor = ck_add_usize(valid_at_anchor, 1, "grid.valid_at_anchor")?;
        }
    }

    let mut total_pairs = 0usize;
    let mut accepted_pairs = 0usize;
    let mut refused_pairs = 0usize;
    let mut refusal_receipts_verified = 0usize;

    for e0 in &grid {
        for e1 in &grid {
            total_pairs = ck_add_usize(total_pairs, 1, "grid.total_pairs")?;
            let bool_ok = adopt_update_bool(STAGE10_ANCHOR_HASH, e0, e1);
            match evaluate_self_update_gate(STAGE10_ANCHOR_HASH, e0, e1) {
                Ok(receipt) => {
                    if !bool_ok || !receipt.verify_integrity() {
                        return Err(refuse(
                            Stage10RefusalKind::DomainViolation,
                            "run_adoption_grid_256_census",
                            "gate acceptance disagreed with boolean decider",
                        ));
                    }
                    accepted_pairs = ck_add_usize(accepted_pairs, 1, "grid.accepted_pairs")?;
                }
                Err(err) => {
                    if bool_ok || !err.verify_integrity() {
                        return Err(refuse(
                            Stage10RefusalKind::DomainViolation,
                            "run_adoption_grid_256_census",
                            "gate refusal disagreed with boolean decider",
                        ));
                    }
                    refused_pairs = ck_add_usize(refused_pairs, 1, "grid.refused_pairs")?;
                    refusal_receipts_verified = ck_add_usize(
                        refusal_receipts_verified,
                        1,
                        "grid.refusal_receipts_verified",
                    )?;
                }
            }
        }
    }

    Ok(AdoptionGridCensusResult {
        total_snapshots: grid.len(),
        valid_at_anchor,
        total_pairs,
        accepted_pairs,
        refused_pairs,
        refusal_receipts_verified,
    })
}

// ---------------------------------------------------------------------------
// DER-14901: Finite Codex Rewrite System Checking ReachCertificate as Reach
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Mark {
    // Passive data, rule, cursor, boundary, and terminal marks (15)
    U,
    WSep,
    UMark,
    WSepMark,
    RMid,
    REnd,
    CurW,
    CurR,
    BL,
    BTW,
    BWR,
    BRC,
    BR,
    AcceptMark,
    RefuseMark,
    // Right-looking active head states (`[a, x]`, 19)
    HStep,
    HIdx,
    HStepRule,
    HBackToStep,
    HCheckR,
    HBackToK,
    HReadK,
    HStepW,
    HMatchReadL,
    HChkWU,
    HChkWS,
    HToRMatch,
    HCopyReadR,
    HToRCopy,
    HSkipToMid,
    HToStep,
    HCmpBack,
    WipeAccR,
    WipeRefR,
    // Left-looking active head states (`[x, a]`, 23)
    HAdvR,
    HSeekR,
    HAdvW,
    HStartMatch,
    HMatchCarryU,
    HMatchCarryS,
    HCopyCarryU,
    HCopyCarryS,
    HUnmarkR,
    HResetR,
    HResetW,
    HPullW,
    HDone,
    HEraseRules,
    HFindCurW,
    HCmpEndU,
    HCmpCheckTU,
    HCmpEndS,
    HCmpCheckTS,
    HCmpEmpty,
    HCheckTEmpty,
    WipeAccL,
    WipeRefL,
}

pub const ALL_PASSIVE_MARKS: [Mark; 15] = [
    Mark::U,
    Mark::WSep,
    Mark::UMark,
    Mark::WSepMark,
    Mark::RMid,
    Mark::REnd,
    Mark::CurW,
    Mark::CurR,
    Mark::BL,
    Mark::BTW,
    Mark::BWR,
    Mark::BRC,
    Mark::BR,
    Mark::AcceptMark,
    Mark::RefuseMark,
];

pub const ALL_RIGHT_ACTIVE_MARKS: [Mark; 19] = [
    Mark::HStep,
    Mark::HIdx,
    Mark::HStepRule,
    Mark::HBackToStep,
    Mark::HCheckR,
    Mark::HBackToK,
    Mark::HReadK,
    Mark::HStepW,
    Mark::HMatchReadL,
    Mark::HChkWU,
    Mark::HChkWS,
    Mark::HToRMatch,
    Mark::HCopyReadR,
    Mark::HToRCopy,
    Mark::HSkipToMid,
    Mark::HToStep,
    Mark::HCmpBack,
    Mark::WipeAccR,
    Mark::WipeRefR,
];

pub const ALL_LEFT_ACTIVE_MARKS: [Mark; 23] = [
    Mark::HAdvR,
    Mark::HSeekR,
    Mark::HAdvW,
    Mark::HStartMatch,
    Mark::HMatchCarryU,
    Mark::HMatchCarryS,
    Mark::HCopyCarryU,
    Mark::HCopyCarryS,
    Mark::HUnmarkR,
    Mark::HResetR,
    Mark::HResetW,
    Mark::HPullW,
    Mark::HDone,
    Mark::HEraseRules,
    Mark::HFindCurW,
    Mark::HCmpEndU,
    Mark::HCmpCheckTU,
    Mark::HCmpEndS,
    Mark::HCmpCheckTS,
    Mark::HCmpEmpty,
    Mark::HCheckTEmpty,
    Mark::WipeAccL,
    Mark::WipeRefL,
];

pub const ALL_ACTIVE_MARKS: [Mark; 42] = [
    Mark::HStep,
    Mark::HIdx,
    Mark::HStepRule,
    Mark::HBackToStep,
    Mark::HCheckR,
    Mark::HBackToK,
    Mark::HReadK,
    Mark::HStepW,
    Mark::HMatchReadL,
    Mark::HChkWU,
    Mark::HChkWS,
    Mark::HToRMatch,
    Mark::HCopyReadR,
    Mark::HToRCopy,
    Mark::HSkipToMid,
    Mark::HToStep,
    Mark::HCmpBack,
    Mark::WipeAccR,
    Mark::WipeRefR,
    Mark::HAdvR,
    Mark::HSeekR,
    Mark::HAdvW,
    Mark::HStartMatch,
    Mark::HMatchCarryU,
    Mark::HMatchCarryS,
    Mark::HCopyCarryU,
    Mark::HCopyCarryS,
    Mark::HUnmarkR,
    Mark::HResetR,
    Mark::HResetW,
    Mark::HPullW,
    Mark::HDone,
    Mark::HEraseRules,
    Mark::HFindCurW,
    Mark::HCmpEndU,
    Mark::HCmpCheckTU,
    Mark::HCmpEndS,
    Mark::HCmpCheckTS,
    Mark::HCmpEmpty,
    Mark::HCheckTEmpty,
    Mark::WipeAccL,
    Mark::WipeRefL,
];

impl Mark {
    pub const fn index(self) -> usize {
        match self {
            Mark::U => 0,
            Mark::WSep => 1,
            Mark::UMark => 2,
            Mark::WSepMark => 3,
            Mark::RMid => 4,
            Mark::REnd => 5,
            Mark::CurW => 6,
            Mark::CurR => 7,
            Mark::BL => 8,
            Mark::BTW => 9,
            Mark::BWR => 10,
            Mark::BRC => 11,
            Mark::BR => 12,
            Mark::AcceptMark => 13,
            Mark::RefuseMark => 14,
            Mark::HStep => 15,
            Mark::HIdx => 16,
            Mark::HStepRule => 17,
            Mark::HBackToStep => 18,
            Mark::HCheckR => 19,
            Mark::HBackToK => 20,
            Mark::HReadK => 21,
            Mark::HStepW => 22,
            Mark::HMatchReadL => 23,
            Mark::HChkWU => 24,
            Mark::HChkWS => 25,
            Mark::HToRMatch => 26,
            Mark::HCopyReadR => 27,
            Mark::HToRCopy => 28,
            Mark::HSkipToMid => 29,
            Mark::HToStep => 30,
            Mark::HCmpBack => 31,
            Mark::WipeAccR => 32,
            Mark::WipeRefR => 33,
            Mark::HAdvR => 34,
            Mark::HSeekR => 35,
            Mark::HAdvW => 36,
            Mark::HStartMatch => 37,
            Mark::HMatchCarryU => 38,
            Mark::HMatchCarryS => 39,
            Mark::HCopyCarryU => 40,
            Mark::HCopyCarryS => 41,
            Mark::HUnmarkR => 42,
            Mark::HResetR => 43,
            Mark::HResetW => 44,
            Mark::HPullW => 45,
            Mark::HDone => 46,
            Mark::HEraseRules => 47,
            Mark::HFindCurW => 48,
            Mark::HCmpEndU => 49,
            Mark::HCmpCheckTU => 50,
            Mark::HCmpEndS => 51,
            Mark::HCmpCheckTS => 52,
            Mark::HCmpEmpty => 53,
            Mark::HCheckTEmpty => 54,
            Mark::WipeAccL => 55,
            Mark::WipeRefL => 56,
        }
    }

    pub const fn is_right_active(self) -> bool {
        matches!(
            self,
            Mark::HStep
                | Mark::HIdx
                | Mark::HStepRule
                | Mark::HBackToStep
                | Mark::HCheckR
                | Mark::HBackToK
                | Mark::HReadK
                | Mark::HStepW
                | Mark::HMatchReadL
                | Mark::HChkWU
                | Mark::HChkWS
                | Mark::HToRMatch
                | Mark::HCopyReadR
                | Mark::HToRCopy
                | Mark::HSkipToMid
                | Mark::HToStep
                | Mark::HCmpBack
                | Mark::WipeAccR
                | Mark::WipeRefR
        )
    }

    pub const fn is_left_active(self) -> bool {
        matches!(
            self,
            Mark::HAdvR
                | Mark::HSeekR
                | Mark::HAdvW
                | Mark::HStartMatch
                | Mark::HMatchCarryU
                | Mark::HMatchCarryS
                | Mark::HCopyCarryU
                | Mark::HCopyCarryS
                | Mark::HUnmarkR
                | Mark::HResetR
                | Mark::HResetW
                | Mark::HPullW
                | Mark::HDone
                | Mark::HEraseRules
                | Mark::HFindCurW
                | Mark::HCmpEndU
                | Mark::HCmpCheckTU
                | Mark::HCmpEndS
                | Mark::HCmpCheckTS
                | Mark::HCmpEmpty
                | Mark::HCheckTEmpty
                | Mark::WipeAccL
                | Mark::WipeRefL
        )
    }

    pub const fn is_active(self) -> bool {
        self.is_right_active() || self.is_left_active()
    }
}

pub fn active_count(w: &[Mark]) -> Result<usize, Stage10Refusal> {
    let mut cnt = 0usize;
    for &m in w {
        if m.is_active() {
            cnt = ck_add_usize(cnt, 1, "active_count")?;
        }
    }
    Ok(cnt)
}

fn push_encoded_nat(out: &mut Vec<Mark>, n: u32, ctx: &str) -> Result<(), Stage10Refusal> {
    if n > MAX_UNARY_MARK {
        return Err(refuse(
            Stage10RefusalKind::DomainViolation,
            ctx,
            format!("unary mark {} exceeds MAX_UNARY_MARK {}", n, MAX_UNARY_MARK),
        ));
    }
    let count = ck_usize_from_u32(n, ctx)?;
    for _ in 0..count {
        out.push(Mark::U);
    }
    out.push(Mark::WSep);
    Ok(())
}

pub fn encode_nat(n: u32) -> Result<Vec<Mark>, Stage10Refusal> {
    let mut out = Vec::new();
    push_encoded_nat(&mut out, n, "encode_nat")?;
    Ok(out)
}

pub fn encode_word(w: &[u32]) -> Result<Vec<Mark>, Stage10Refusal> {
    let mut out = Vec::new();
    for &n in w {
        push_encoded_nat(&mut out, n, "encode_word")?;
    }
    Ok(out)
}

pub fn encode_rule(lhs: &[u32], rhs: &[u32]) -> Result<Vec<Mark>, Stage10Refusal> {
    let mut out = encode_word(lhs)?;
    out.push(Mark::RMid);
    out.extend(encode_word(rhs)?);
    out.push(Mark::REnd);
    Ok(out)
}

pub fn encode_rules(rules: &Rules) -> Result<Vec<Mark>, Stage10Refusal> {
    let mut out = Vec::new();
    for (lhs, rhs) in rules {
        out.extend(encode_rule(lhs, rhs)?);
    }
    Ok(out)
}

pub fn encode_move(mv: Move) -> Result<Vec<Mark>, Stage10Refusal> {
    let mut out = Vec::new();
    push_encoded_nat(&mut out, mv.0, "encode_move.rule_idx")?;
    push_encoded_nat(&mut out, mv.1, "encode_move.offset")?;
    Ok(out)
}

pub fn encode_cert(cert: &[Move]) -> Result<Vec<Mark>, Stage10Refusal> {
    let mut out = Vec::new();
    for &mv in cert {
        out.extend(encode_move(mv)?);
    }
    Ok(out)
}

pub fn encode_checker_word(
    rules: &Rules,
    s: &[u32],
    t: &[u32],
    cert: &[Move],
) -> Result<Vec<Mark>, Stage10Refusal> {
    let mut out = vec![Mark::BL];
    out.extend(encode_word(t)?);
    out.push(Mark::BTW);
    out.push(Mark::CurW);
    out.extend(encode_word(s)?);
    out.push(Mark::BWR);
    out.push(Mark::CurR);
    out.extend(encode_rules(rules)?);
    out.push(Mark::BRC);
    out.push(Mark::HStep);
    out.extend(encode_cert(cert)?);
    out.push(Mark::BR);
    Ok(out)
}

fn pass_pairs(a: Mark, xs: &[Mark]) -> Vec<(Mark, Vec<Mark>)> {
    xs.iter().map(|&x| (x, vec![x, a])).collect()
}

fn pass_left_pairs(a: Mark, xs: &[Mark]) -> Vec<(Mark, Vec<Mark>)> {
    xs.iter().map(|&x| (x, vec![a, x])).collect()
}

fn refuse_except_pairs(allowed: &[Mark]) -> Vec<(Mark, Vec<Mark>)> {
    ALL_PASSIVE_MARKS
        .iter()
        .filter(|x| !allowed.contains(x))
        .map(|&x| (x, vec![x, Mark::WipeRefR]))
        .collect()
}

fn wipe_right_pairs(a: Mark, next_l: Mark) -> Vec<(Mark, Vec<Mark>)> {
    ALL_PASSIVE_MARKS
        .iter()
        .map(|&x| {
            if x == Mark::BR {
                (x, vec![next_l])
            } else {
                (x, vec![a])
            }
        })
        .collect()
}

fn wipe_left_pairs(a: Mark, term: Mark) -> Vec<(Mark, Vec<Mark>)> {
    ALL_PASSIVE_MARKS
        .iter()
        .map(|&x| {
            if x == Mark::BL {
                (x, vec![term])
            } else {
                (x, vec![a])
            }
        })
        .collect()
}

/// Exact partner-and-RHS transitions indexed by each active head, matching `rulesFor`.
pub fn rules_for(a: Mark) -> Vec<(Mark, Vec<Mark>)> {
    match a {
        // Phase 0
        Mark::HStep => {
            let mut out = vec![
                (Mark::U, vec![Mark::HAdvR]),
                (Mark::WSep, vec![Mark::HSeekR]),
                (Mark::BR, vec![Mark::HDone, Mark::BR]),
            ];
            out.extend(refuse_except_pairs(&[Mark::U, Mark::WSep, Mark::BR]));
            out
        }
        Mark::HIdx => {
            let mut out = vec![
                (Mark::U, vec![Mark::HAdvR]),
                (Mark::WSep, vec![Mark::HSeekR]),
                (Mark::BR, vec![Mark::WipeRefL]),
            ];
            out.extend(refuse_except_pairs(&[Mark::U, Mark::WSep, Mark::BR]));
            out
        }
        Mark::HAdvR => {
            let mut out = pass_left_pairs(
                Mark::HAdvR,
                &[Mark::U, Mark::WSep, Mark::RMid, Mark::REnd, Mark::BRC],
            );
            out.push((Mark::CurR, vec![Mark::HStepRule]));
            out
        }
        Mark::HStepRule => {
            let mut out = pass_pairs(Mark::HStepRule, &[Mark::U, Mark::WSep, Mark::RMid]);
            out.push((Mark::REnd, vec![Mark::REnd, Mark::CurR, Mark::HBackToStep]));
            out.push((Mark::BRC, vec![Mark::BRC, Mark::WipeRefR]));
            out
        }
        Mark::HBackToStep => {
            let mut out = pass_pairs(
                Mark::HBackToStep,
                &[Mark::U, Mark::WSep, Mark::RMid, Mark::REnd],
            );
            out.push((Mark::BRC, vec![Mark::BRC, Mark::HIdx]));
            out
        }
        Mark::HSeekR => {
            let mut out = pass_left_pairs(
                Mark::HSeekR,
                &[Mark::U, Mark::WSep, Mark::RMid, Mark::REnd, Mark::BRC],
            );
            out.push((Mark::CurR, vec![Mark::CurR, Mark::HCheckR]));
            out
        }
        Mark::HCheckR => vec![
            (Mark::U, vec![Mark::U, Mark::HBackToK]),
            (Mark::WSep, vec![Mark::WSep, Mark::HBackToK]),
            (Mark::RMid, vec![Mark::RMid, Mark::HBackToK]),
            (Mark::REnd, vec![Mark::REnd, Mark::WipeRefR]),
            (Mark::BRC, vec![Mark::BRC, Mark::WipeRefR]),
        ],
        Mark::HBackToK => {
            let mut out = pass_pairs(
                Mark::HBackToK,
                &[
                    Mark::U,
                    Mark::WSep,
                    Mark::BWR,
                    Mark::CurR,
                    Mark::RMid,
                    Mark::REnd,
                ],
            );
            out.push((Mark::BRC, vec![Mark::BRC, Mark::HReadK]));
            out
        }
        // Phase 1
        Mark::HReadK => {
            let mut out = vec![
                (Mark::U, vec![Mark::HAdvW]),
                (Mark::WSep, vec![Mark::HStartMatch]),
                (Mark::BR, vec![Mark::WipeRefL]),
            ];
            out.extend(refuse_except_pairs(&[Mark::U, Mark::WSep, Mark::BR]));
            out
        }
        Mark::HAdvW => {
            let mut out = pass_left_pairs(
                Mark::HAdvW,
                &[
                    Mark::U,
                    Mark::WSep,
                    Mark::RMid,
                    Mark::REnd,
                    Mark::CurR,
                    Mark::BWR,
                    Mark::BRC,
                ],
            );
            out.push((Mark::CurW, vec![Mark::HStepW]));
            out
        }
        Mark::HStepW => {
            let mut out = pass_pairs(Mark::HStepW, &[Mark::U]);
            out.push((Mark::WSep, vec![Mark::WSep, Mark::CurW, Mark::HBackToK]));
            out.push((Mark::BWR, vec![Mark::CurW, Mark::BWR, Mark::HBackToK]));
            out
        }
        // Phase 2
        Mark::HStartMatch => {
            let mut out = pass_left_pairs(
                Mark::HStartMatch,
                &[Mark::U, Mark::WSep, Mark::RMid, Mark::REnd, Mark::BRC],
            );
            out.push((Mark::CurR, vec![Mark::CurR, Mark::HMatchReadL]));
            out
        }
        Mark::HMatchReadL => {
            let mut out = pass_pairs(Mark::HMatchReadL, &[Mark::UMark, Mark::WSepMark]);
            out.push((Mark::U, vec![Mark::HMatchCarryU, Mark::UMark]));
            out.push((Mark::WSep, vec![Mark::HMatchCarryS, Mark::WSepMark]));
            out.push((Mark::RMid, vec![Mark::RMid, Mark::HCopyReadR]));
            out
        }
        Mark::HMatchCarryU => {
            let mut out = pass_left_pairs(
                Mark::HMatchCarryU,
                &[
                    Mark::UMark,
                    Mark::WSepMark,
                    Mark::CurR,
                    Mark::U,
                    Mark::WSep,
                    Mark::RMid,
                    Mark::REnd,
                    Mark::BWR,
                ],
            );
            out.push((Mark::CurW, vec![Mark::CurW, Mark::HChkWU]));
            out
        }
        Mark::HMatchCarryS => {
            let mut out = pass_left_pairs(
                Mark::HMatchCarryS,
                &[
                    Mark::UMark,
                    Mark::WSepMark,
                    Mark::CurR,
                    Mark::U,
                    Mark::WSep,
                    Mark::RMid,
                    Mark::REnd,
                    Mark::BWR,
                ],
            );
            out.push((Mark::CurW, vec![Mark::CurW, Mark::HChkWS]));
            out
        }
        Mark::HChkWU => vec![
            (Mark::U, vec![Mark::HToRMatch]),
            (Mark::WSep, vec![Mark::WSep, Mark::WipeRefR]),
            (Mark::BWR, vec![Mark::BWR, Mark::WipeRefR]),
        ],
        Mark::HChkWS => vec![
            (Mark::WSep, vec![Mark::HToRMatch]),
            (Mark::U, vec![Mark::U, Mark::WipeRefR]),
            (Mark::BWR, vec![Mark::BWR, Mark::WipeRefR]),
        ],
        Mark::HToRMatch => {
            let mut out = pass_pairs(
                Mark::HToRMatch,
                &[Mark::U, Mark::WSep, Mark::BWR, Mark::RMid, Mark::REnd],
            );
            out.push((Mark::CurR, vec![Mark::CurR, Mark::HMatchReadL]));
            out
        }
        Mark::HCopyReadR => {
            let mut out = pass_pairs(Mark::HCopyReadR, &[Mark::UMark, Mark::WSepMark]);
            out.push((Mark::U, vec![Mark::HCopyCarryU, Mark::UMark]));
            out.push((Mark::WSep, vec![Mark::HCopyCarryS, Mark::WSepMark]));
            out.push((Mark::REnd, vec![Mark::HUnmarkR, Mark::REnd]));
            out
        }
        Mark::HCopyCarryU => {
            let mut out = pass_left_pairs(
                Mark::HCopyCarryU,
                &[
                    Mark::UMark,
                    Mark::WSepMark,
                    Mark::RMid,
                    Mark::CurR,
                    Mark::U,
                    Mark::WSep,
                    Mark::REnd,
                    Mark::BWR,
                ],
            );
            out.push((Mark::CurW, vec![Mark::U, Mark::CurW, Mark::HToRCopy]));
            out
        }
        Mark::HCopyCarryS => {
            let mut out = pass_left_pairs(
                Mark::HCopyCarryS,
                &[
                    Mark::UMark,
                    Mark::WSepMark,
                    Mark::RMid,
                    Mark::CurR,
                    Mark::U,
                    Mark::WSep,
                    Mark::REnd,
                    Mark::BWR,
                ],
            );
            out.push((Mark::CurW, vec![Mark::WSep, Mark::CurW, Mark::HToRCopy]));
            out
        }
        Mark::HToRCopy => {
            let mut out = pass_pairs(
                Mark::HToRCopy,
                &[Mark::U, Mark::WSep, Mark::BWR, Mark::RMid, Mark::REnd],
            );
            out.push((Mark::CurR, vec![Mark::CurR, Mark::HSkipToMid]));
            out
        }
        Mark::HSkipToMid => {
            let mut out = pass_pairs(Mark::HSkipToMid, &[Mark::UMark, Mark::WSepMark]);
            out.push((Mark::RMid, vec![Mark::RMid, Mark::HCopyReadR]));
            out
        }
        Mark::HUnmarkR => vec![
            (Mark::UMark, vec![Mark::HUnmarkR, Mark::U]),
            (Mark::WSepMark, vec![Mark::HUnmarkR, Mark::WSep]),
            (Mark::RMid, vec![Mark::HUnmarkR, Mark::RMid]),
            (Mark::CurR, vec![Mark::HResetR]),
        ],
        Mark::HResetR => {
            let mut out = pass_left_pairs(
                Mark::HResetR,
                &[Mark::U, Mark::WSep, Mark::RMid, Mark::REnd],
            );
            out.push((Mark::BWR, vec![Mark::HResetW, Mark::BWR, Mark::CurR]));
            out
        }
        Mark::HResetW => {
            let mut out = pass_left_pairs(Mark::HResetW, &[Mark::U, Mark::WSep]);
            out.push((Mark::CurW, vec![Mark::HPullW]));
            out
        }
        Mark::HPullW => {
            let mut out = pass_left_pairs(Mark::HPullW, &[Mark::U, Mark::WSep]);
            out.push((Mark::BTW, vec![Mark::BTW, Mark::CurW, Mark::HToStep]));
            out
        }
        Mark::HToStep => {
            let mut out = pass_pairs(
                Mark::HToStep,
                &[
                    Mark::U,
                    Mark::WSep,
                    Mark::BWR,
                    Mark::CurR,
                    Mark::RMid,
                    Mark::REnd,
                ],
            );
            out.push((Mark::BRC, vec![Mark::BRC, Mark::HStep]));
            out
        }
        // Phase 3
        Mark::HDone => vec![(Mark::BRC, vec![Mark::HEraseRules])],
        Mark::HEraseRules => vec![
            (Mark::U, vec![Mark::HEraseRules]),
            (Mark::WSep, vec![Mark::HEraseRules]),
            (Mark::RMid, vec![Mark::HEraseRules]),
            (Mark::REnd, vec![Mark::HEraseRules]),
            (Mark::CurR, vec![Mark::HEraseRules]),
            (Mark::BWR, vec![Mark::HFindCurW]),
        ],
        Mark::HFindCurW => vec![
            (Mark::U, vec![Mark::HCmpEndU]),
            (Mark::WSep, vec![Mark::HCmpEndS]),
            (Mark::CurW, vec![Mark::HCmpEmpty]),
        ],
        Mark::HCmpEndU => {
            let mut out = pass_left_pairs(Mark::HCmpEndU, &[Mark::U, Mark::WSep, Mark::CurW]);
            out.push((Mark::BTW, vec![Mark::HCmpCheckTU, Mark::BTW]));
            out
        }
        Mark::HCmpCheckTU => vec![
            (Mark::U, vec![Mark::HCmpBack]),
            (Mark::WSep, vec![Mark::WSep, Mark::WipeRefR]),
            (Mark::BL, vec![Mark::BL, Mark::WipeRefR]),
        ],
        Mark::HCmpEndS => {
            let mut out = pass_left_pairs(Mark::HCmpEndS, &[Mark::U, Mark::WSep, Mark::CurW]);
            out.push((Mark::BTW, vec![Mark::HCmpCheckTS, Mark::BTW]));
            out
        }
        Mark::HCmpCheckTS => vec![
            (Mark::WSep, vec![Mark::HCmpBack]),
            (Mark::U, vec![Mark::U, Mark::WipeRefR]),
            (Mark::BL, vec![Mark::BL, Mark::WipeRefR]),
        ],
        Mark::HCmpEmpty => vec![(Mark::BTW, vec![Mark::HCheckTEmpty])],
        Mark::HCheckTEmpty => vec![
            (Mark::BL, vec![Mark::BL, Mark::WipeAccR]),
            (Mark::U, vec![Mark::U, Mark::WipeRefR]),
            (Mark::WSep, vec![Mark::WSep, Mark::WipeRefR]),
        ],
        Mark::HCmpBack => {
            let mut out = pass_pairs(Mark::HCmpBack, &[Mark::BTW, Mark::CurW, Mark::U, Mark::WSep]);
            out.push((Mark::BR, vec![Mark::HFindCurW, Mark::BR]));
            out
        }
        // Phase 4
        Mark::WipeAccR => wipe_right_pairs(Mark::WipeAccR, Mark::WipeAccL),
        Mark::WipeAccL => wipe_left_pairs(Mark::WipeAccL, Mark::AcceptMark),
        Mark::WipeRefR => wipe_right_pairs(Mark::WipeRefR, Mark::WipeRefL),
        Mark::WipeRefL => wipe_left_pairs(Mark::WipeRefL, Mark::RefuseMark),
        _ => Vec::new(),
    }
}

pub fn rules_expanded_for(a: Mark) -> Vec<(Vec<Mark>, Vec<Mark>)> {
    if a.is_right_active() {
        rules_for(a)
            .into_iter()
            .map(|(x, rhs)| (vec![a, x], rhs))
            .collect()
    } else if a.is_left_active() {
        rules_for(a)
            .into_iter()
            .map(|(x, rhs)| (vec![x, a], rhs))
            .collect()
    } else {
        Vec::new()
    }
}

pub fn checker_rules() -> Vec<(Vec<Mark>, Vec<Mark>)> {
    let mut out = Vec::new();
    for &a in &ALL_ACTIVE_MARKS {
        out.extend(rules_expanded_for(a));
    }
    out
}

fn all_distinct_marks(xs: &[Mark]) -> bool {
    for (i, &x) in xs.iter().enumerate() {
        if let Some(tail) = xs.get(..i) {
            if tail.contains(&x) {
                return false;
            }
        }
    }
    true
}

pub fn mark_rules_ok(a: Mark) -> Result<bool, Stage10Refusal> {
    if a.is_right_active() == a.is_left_active() {
        return Ok(false);
    }
    let pairs = rules_for(a);
    let partners: Vec<Mark> = pairs.iter().map(|&(x, _)| x).collect();
    if !all_distinct_marks(&partners) {
        return Ok(false);
    }
    for (x, rhs) in pairs {
        if x.is_active() {
            return Ok(false);
        }
        if active_count(&rhs)? > 1 {
            return Ok(false);
        }
    }
    Ok(true)
}

pub fn all_marks_ok() -> Result<bool, Stage10Refusal> {
    if !all_distinct_marks(&ALL_ACTIVE_MARKS) {
        return Ok(false);
    }
    for &a in &ALL_ACTIVE_MARKS {
        if !mark_rules_ok(a)? {
            return Ok(false);
        }
    }
    Ok(true)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RewriteStepWitness {
    pub offset: usize,
    pub rule_idx: usize,
    pub lhs: Vec<Mark>,
    pub rhs: Vec<Mark>,
    pub next_word: Vec<Mark>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckerExecutionOutcome {
    pub steps: usize,
    pub final_word: Vec<Mark>,
    pub accepted: bool,
    pub refused: bool,
}

#[derive(Clone, Debug)]
pub struct RuleLookupTable {
    rules: Vec<(Vec<Mark>, Vec<Mark>)>,
    entries: Vec<Vec<Option<usize>>>,
}

impl RuleLookupTable {
    pub fn from_rules(rules: &[(Vec<Mark>, Vec<Mark>)]) -> Result<Self, Stage10Refusal> {
        let mut entries = vec![vec![None; MARK_ALPHABET_SIZE]; MARK_ALPHABET_SIZE];
        for (rule_idx, (lhs, rhs)) in rules.iter().enumerate() {
            if lhs.len() != 2 {
                return Err(refuse(
                    Stage10RefusalKind::MalformedCheckerWord,
                    "RuleLookupTable::from_rules",
                    format!("rule {} LHS length {} != 2", rule_idx, lhs.len()),
                ));
            }
            if active_count(lhs)? != 1 || active_count(rhs)? > 1 {
                return Err(refuse(
                    Stage10RefusalKind::MalformedCheckerWord,
                    "RuleLookupTable::from_rules",
                    format!("rule {} violates active-mark count discipline", rule_idx),
                ));
            }
            let a = *ck_get(lhs, 0, "RuleLookupTable::from_rules.lhs0")?;
            let b = *ck_get(lhs, 1, "RuleLookupTable::from_rules.lhs1")?;
            let row = entries.get_mut(a.index()).ok_or_else(|| {
                refuse(
                    Stage10RefusalKind::DomainViolation,
                    "RuleLookupTable::from_rules",
                    "row index out of range",
                )
            })?;
            let slot = row.get_mut(b.index()).ok_or_else(|| {
                refuse(
                    Stage10RefusalKind::DomainViolation,
                    "RuleLookupTable::from_rules",
                    "col index out of range",
                )
            })?;
            if slot.is_some() {
                return Err(refuse(
                    Stage10RefusalKind::CheckerNonDeterministic,
                    "RuleLookupTable::from_rules",
                    "duplicate LHS pair in checker rules",
                ));
            }
            *slot = Some(rule_idx);
        }
        Ok(Self {
            rules: rules.to_vec(),
            entries,
        })
    }

    pub fn lookup(&self, a: Mark, b: Mark) -> Result<Option<(usize, &[Mark])>, Stage10Refusal> {
        let row = ck_get(&self.entries, a.index(), "RuleLookupTable::lookup.row")?;
        let cell = ck_get(row, b.index(), "RuleLookupTable::lookup.col")?;
        match *cell {
            None => Ok(None),
            Some(rule_idx) => {
                let (_, rhs) = ck_get(&self.rules, rule_idx, "RuleLookupTable::lookup.rule")?;
                Ok(Some((rule_idx, rhs.as_slice())))
            }
        }
    }

    pub fn rules(&self) -> &[(Vec<Mark>, Vec<Mark>)] {
        &self.rules
    }
}

/// Scans EVERY adjacent pair in `w` against `table`, verifying single-step determinism.
pub fn step_word_once(
    table: &RuleLookupTable,
    w: &[Mark],
) -> Result<Option<RewriteStepWitness>, Stage10Refusal> {
    if active_count(w)? > 1 {
        return Err(refuse(
            Stage10RefusalKind::CheckerNonDeterministic,
            "step_word_once",
            "word contains more than one active mark",
        ));
    }
    let mut found: Option<(usize, usize)> = None;
    let mut windows = w.windows(2).enumerate();
    while let Some((offset, pair)) = windows.next() {
        let a = *ck_get(pair, 0, "step_word_once.a")?;
        let b = *ck_get(pair, 1, "step_word_once.b")?;
        if let Some((rule_idx, _)) = table.lookup(a, b)? {
            if found.is_some() {
                return Err(refuse(
                    Stage10RefusalKind::CheckerNonDeterministic,
                    "step_word_once",
                    "multiple rules matched in a single word",
                ));
            }
            found = Some((offset, rule_idx));
        }
    }
    let Some((offset, rule_idx)) = found else {
        return Ok(None);
    };
    let (lhs, rhs) = ck_get(table.rules(), rule_idx, "step_word_once.rule")?;
    let end = ck_add_usize(offset, 2, "step_word_once.end")?;
    let prefix = ck_get_slice_to(w, offset, "step_word_once.prefix")?;
    let suffix = ck_get_slice_from(w, end, "step_word_once.suffix")?;
    let mut next_word = Vec::with_capacity(ck_add_usize(
        prefix.len(),
        ck_add_usize(rhs.len(), suffix.len(), "step_word_once.cap_rhs")?,
        "step_word_once.cap_total",
    )?);
    next_word.extend_from_slice(prefix);
    next_word.extend_from_slice(rhs);
    next_word.extend_from_slice(suffix);
    Ok(Some(RewriteStepWitness {
        offset,
        rule_idx,
        lhs: lhs.clone(),
        rhs: rhs.clone(),
        next_word,
    }))
}

/// Full-word step-by-step trace replay verifying every intermediate step's `Step` witness.
pub fn replay_checker_steps_full(
    table: &RuleLookupTable,
    initial: &[Mark],
    max_steps: usize,
) -> Result<(CheckerExecutionOutcome, Vec<RewriteStepWitness>), Stage10Refusal> {
    let mut current = initial.to_vec();
    let mut trace = Vec::new();
    let mut steps = 0usize;
    loop {
        match step_word_once(table, &current)? {
            None => {
                let accepted = current == [Mark::AcceptMark];
                let refused = current == [Mark::RefuseMark];
                return Ok((
                    CheckerExecutionOutcome {
                        steps,
                        final_word: current,
                        accepted,
                        refused,
                    },
                    trace,
                ));
            }
            Some(witness) => {
                if steps >= max_steps {
                    return Err(refuse(
                        Stage10RefusalKind::CheckerStepLimitExceeded,
                        "replay_checker_steps_full",
                        format!("exceeded max_steps {}", max_steps),
                    ));
                }
                current = witness.next_word.clone();
                trace.push(witness);
                steps = ck_add_usize(steps, 1, "replay_checker_steps_full.steps")?;
            }
        }
    }
}

/// O(1)-per-step zipper execution of `table`, identical to `step_word_once` for `active_count <= 1`.
pub fn execute_checker_zipper(
    table: &RuleLookupTable,
    initial: &[Mark],
    max_steps: usize,
) -> Result<CheckerExecutionOutcome, Stage10Refusal> {
    let act = active_count(initial)?;
    if act > 1 {
        return Err(refuse(
            Stage10RefusalKind::CheckerNonDeterministic,
            "execute_checker_zipper",
            format!("initial active_count {} > 1", act),
        ));
    }
    if act == 0 {
        return Ok(CheckerExecutionOutcome {
            steps: 0,
            final_word: initial.to_vec(),
            accepted: initial == [Mark::AcceptMark],
            refused: initial == [Mark::RefuseMark],
        });
    }

    let mut left: Vec<Mark> = Vec::with_capacity(initial.len());
    let mut active_opt: Option<Mark> = None;
    let mut right_rev: Vec<Mark> = Vec::with_capacity(initial.len());

    let mut iter = initial.iter().copied();
    while let Some(m) = iter.next() {
        if m.is_active() {
            active_opt = Some(m);
            let tail: Vec<Mark> = iter.collect();
            for t in tail.into_iter().rev() {
                right_rev.push(t);
            }
            break;
        }
        left.push(m);
    }

    let mut steps = 0usize;
    while let Some(a) = active_opt {
        let lookup_res = if a.is_right_active() {
            let Some(b) = right_rev.pop() else {
                active_opt = Some(a);
                break;
            };
            match table.lookup(a, b)? {
                Some((_, rhs)) => Some(rhs),
                None => {
                    right_rev.push(b);
                    None
                }
            }
        } else {
            let Some(x) = left.pop() else {
                active_opt = Some(a);
                break;
            };
            match table.lookup(x, a)? {
                Some((_, rhs)) => Some(rhs),
                None => {
                    left.push(x);
                    None
                }
            }
        };

        let Some(rhs) = lookup_res else {
            active_opt = Some(a);
            break;
        };

        if steps >= max_steps {
            return Err(refuse(
                Stage10RefusalKind::CheckerStepLimitExceeded,
                "execute_checker_zipper",
                format!("exceeded max_steps {}", max_steps),
            ));
        }
        steps = ck_add_usize(steps, 1, "execute_checker_zipper.steps")?;

        let mut next_active: Option<Mark> = None;
        let mut after_active: Vec<Mark> = Vec::new();
        for &m in rhs {
            if m.is_active() {
                if next_active.is_some() {
                    return Err(refuse(
                        Stage10RefusalKind::CheckerNonDeterministic,
                        "execute_checker_zipper",
                        "rule RHS contained more than one active mark",
                    ));
                }
                next_active = Some(m);
            } else if next_active.is_none() {
                left.push(m);
            } else {
                after_active.push(m);
            }
        }
        for m in after_active.into_iter().rev() {
            right_rev.push(m);
        }
        active_opt = next_active;
    }

    let mut final_word = left;
    if let Some(a) = active_opt {
        final_word.push(a);
    }
    while let Some(m) = right_rev.pop() {
        final_word.push(m);
    }
    let accepted = final_word == [Mark::AcceptMark];
    let refused = final_word == [Mark::RefuseMark];
    Ok(CheckerExecutionOutcome {
        steps,
        final_word,
        accepted,
        refused,
    })
}

pub fn check_via_checker_rules(
    table: &RuleLookupTable,
    rules: &Rules,
    s: &[u32],
    t: &[u32],
    cert: &[Move],
    max_steps: usize,
) -> Result<CheckerExecutionOutcome, Stage10Refusal> {
    let tape = encode_checker_word(rules, s, t, cert)?;
    let outcome = execute_checker_zipper(table, &tape, max_steps)?;
    if !outcome.accepted && !outcome.refused {
        return Err(refuse(
            Stage10RefusalKind::MalformedCheckerWord,
            "check_via_checker_rules",
            "checker halted at non-terminal word",
        ));
    }
    Ok(outcome)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckerParityCensusResult {
    pub one_rule_systems_checked: usize,
    pub start_words_checked: usize,
    pub target_words_checked: usize,
    pub certificates_checked: usize,
    pub total_tuples_checked: usize,
    pub accepted_matches: usize,
    pub refused_matches: usize,
    pub max_steps_observed: usize,
}

pub fn enumerate_binary_words_up_to_2() -> Vec<Word> {
    vec![
        vec![],
        vec![0],
        vec![1],
        vec![0, 0],
        vec![0, 1],
        vec![1, 0],
        vec![1, 1],
    ]
}

pub fn run_exhaustive_small_parity_census(
    table: &RuleLookupTable,
) -> Result<CheckerParityCensusResult, Stage10Refusal> {
    let words = enumerate_binary_words_up_to_2();
    let mut systems: Vec<Rules> = Vec::with_capacity(50);
    systems.push(Vec::new());
    for l in &words {
        for r in &words {
            systems.push(vec![(l.clone(), r.clone())]);
        }
    }

    let mut moves: Vec<Move> = Vec::with_capacity(8);
    for i in 0..=1u32 {
        for k in 0..=3u32 {
            moves.push((i, k));
        }
    }
    let mut certs: Vec<Vec<Move>> = Vec::with_capacity(73);
    certs.push(Vec::new());
    for &m1 in &moves {
        certs.push(vec![m1]);
    }
    for &m1 in &moves {
        for &m2 in &moves {
            certs.push(vec![m1, m2]);
        }
    }

    let mut total_tuples_checked = 0usize;
    let mut accepted_matches = 0usize;
    let mut refused_matches = 0usize;
    let mut max_steps_observed = 0usize;

    for rl in &systems {
        for s in &words {
            for t in &words {
                for cert in &certs {
                    let expected = crate::spine::own_language::check(rl, s, t, cert);
                    let outcome = check_via_checker_rules(
                        table,
                        rl,
                        s,
                        t,
                        cert,
                        DEFAULT_CHECKER_STEP_LIMIT,
                    )?;
                    if outcome.accepted != expected || outcome.refused == expected {
                        return Err(refuse(
                            Stage10RefusalKind::CheckerRefusedWord,
                            "run_exhaustive_small_parity_census",
                            format!(
                                "parity mismatch expected={} accepted={} refused={}",
                                expected, outcome.accepted, outcome.refused
                            ),
                        ));
                    }
                    total_tuples_checked =
                        ck_add_usize(total_tuples_checked, 1, "parity_census.tuples")?;
                    if expected {
                        accepted_matches =
                            ck_add_usize(accepted_matches, 1, "parity_census.accepted")?;
                    } else {
                        refused_matches =
                            ck_add_usize(refused_matches, 1, "parity_census.refused")?;
                    }
                    if outcome.steps > max_steps_observed {
                        max_steps_observed = outcome.steps;
                    }
                }
            }
        }
    }

    Ok(CheckerParityCensusResult {
        one_rule_systems_checked: systems.len(),
        start_words_checked: words.len(),
        target_words_checked: words.len(),
        certificates_checked: certs.len(),
        total_tuples_checked,
        accepted_matches,
        refused_matches,
        max_steps_observed,
    })
}
