//! DER-14800, DER-14801, and DER-14802. Stage 8 finite checks for executable reasoning
//! gates and five adversarial refusal classes (`DER-14800` on `R4`, building on
//! `DER-13000..13004`, `DER-160`, `DER-14500`, and `DER-14502`), transcript-computed
//! equivalence-closure evaluator sharpness on partition-fixing probe transcripts
//! (`DER-14801` on `R4`, retiring `OWE-18` `transcript_evaluator_converse_terms` over
//! `DER-122`), and unary Boolean separation vs context separability on well-formed
//! arity-one rung regimes (`DER-14802` on `R7`, retiring `OWE-22`
//! `unary_check_converse_terms` over `DER-106`).
//!
//! Lean modules mirrored:
//! - `WitnessedDifference.EngineReasoningGates`
//!   (`fm/lean/WitnessedDifference/EngineReasoningGates.lean`)
//! - `WitnessedDifference.TranscriptEvaluatorConverse`
//!   (`fm/lean/WitnessedDifference/TranscriptEvaluatorConverse.lean`)
//! - `WitnessedDifference.UnaryCheckConverse`
//!   (`fm/lean/WitnessedDifference/UnaryCheckConverse.lean`)
//!
//! Legacy source: none. Integers only; zero floats; 100 percent checked arithmetic,
//! bounds-checked slice access, `try_from` width conversions, and structured
//! [`ReasoningGateRefusal`] receipts on every refusal path.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as FmtWrite;

/// Maximum record carrier cardinality accepted by Stage 8 finite gate checks.
pub const MAX_GATE_RECORDS: usize = 4_096;
/// Maximum report family size accepted by Stage 8 closure checks.
pub const MAX_REPORT_FAMILY: usize = 64;
/// Maximum graph vertex count accepted by Stage 8 holonomy checks.
pub const MAX_HOLONOMY_PLACES: usize = 1_024;
/// Maximum graph link count accepted by Stage 8 holonomy checks.
pub const MAX_HOLONOMY_LINKS: usize = 4_096;
/// Maximum walk step count accepted by Stage 8 holonomy checks.
pub const MAX_WALK_STEPS_STAGE8: usize = 8_192;
/// Maximum probe range `n` accepted by exhaustive partition censuses.
pub const MAX_PROBE_RANGE: usize = 6;
/// Maximum datum count accepted by exhaustive rung-regime context checks.
pub const MAX_REGIME_DATA: usize = 6;
/// Maximum form arity accepted by exhaustive rung-regime context checks.
pub const MAX_REGIME_ARITY: usize = 4;

/// Gate domain classifying a Stage 8 certificate or refusal receipt.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum GateKind {
    Arithmetic,
    Domain,
    Descent,
    Closure,
    Holonomy,
    Determination,
    ClaimReceipt,
    Custody,
    WolandCrossCheck,
    TranscriptConverse,
    UnaryConverse,
}

impl GateKind {
    /// Canonical uppercase tag included in deterministic SHA-256 receipt payloads.
    pub const fn tag(self) -> &'static str {
        match self {
            GateKind::Arithmetic => "ARITHMETIC",
            GateKind::Domain => "DOMAIN",
            GateKind::Descent => "DESCENT_DER_13002",
            GateKind::Closure => "CLOSURE_DER_13004",
            GateKind::Holonomy => "HOLONOMY_DER_13003",
            GateKind::Determination => "DETERMINATION_DER_160",
            GateKind::ClaimReceipt => "CLAIM_RECEIPT_DER_13000",
            GateKind::Custody => "CUSTODY_DER_13001",
            GateKind::WolandCrossCheck => "WOLAND_CROSS_CHECK",
            GateKind::TranscriptConverse => "TRANSCRIPT_CONVERSE_DER_14801",
            GateKind::UnaryConverse => "UNARY_CONVERSE_DER_14802",
        }
    }
}

/// Directed walk step along a link index with forward (`true`) or reverse (`false`) orientation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct DirectedWalkStep {
    pub link_index: usize,
    pub forward: bool,
}

/// Directed integer-tally link between two places `src` and `dst`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DirectedTallyLink {
    pub src: usize,
    pub dst: usize,
    pub tally: i64,
}

/// Structured payload detailing why a Stage 8 check refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReasoningRefusalDetail {
    Overflow {
        op: &'static str,
    },
    DomainBound {
        param: &'static str,
        given: usize,
        max: usize,
    },
    ShapeMismatch {
        what: &'static str,
        expected: usize,
        actual: usize,
    },
    InvalidModel {
        reason: &'static str,
    },
    DescentResiduePair {
        record_left: usize,
        record_right: usize,
        shared_report: u32,
        readout_left: i64,
        readout_right: i64,
    },
    ClosureResiduePair {
        record_left: usize,
        record_right: usize,
        joint_reports: Vec<u32>,
        readout_left: i64,
        readout_right: i64,
    },
    HolonomyNonzeroWalk {
        root: usize,
        walk: Vec<DirectedWalkStep>,
        tally: i128,
    },
    DeterminationFiberCounterwitness {
        target_state: usize,
        witness_state: usize,
        shared_record: u32,
    },
    EmptyTermsList,
    ImaginedTermsProvider {
        provider_node: String,
        term_id: String,
    },
    UnsuppliedTerm {
        term_id: String,
    },
    MissingCheckerReceipt,
    FailedCheckerReceipt {
        artifact_id: String,
    },
    ChangedClaimDigest {
        expected_sha256: String,
        recomputed_sha256: String,
    },
    TransplantedEvidence {
        receipt_claim_id: String,
        target_claim_id: String,
        receipt_record_sha256: String,
        target_record_sha256: String,
        receipt_scope_tag: String,
        target_scope_tag: String,
    },
    InterruptedRelayCustody {
        report_tag: u32,
        reason: &'static str,
    },
    DuplicateOriginInsufficientWitnesses {
        distinct_origins: usize,
        bound_reports: usize,
        required_witnesses: usize,
    },
    SharedCheckerId {
        checker_id: String,
    },
    ReceiptDigestTampered {
        expected_sha256: String,
        actual_sha256: String,
    },
}

impl ReasoningRefusalDetail {
    /// Stable refusal code matching the failure mode.
    pub const fn code(&self) -> &'static str {
        match self {
            ReasoningRefusalDetail::Overflow { .. } => "REFUSE_ARITHMETIC_OVERFLOW",
            ReasoningRefusalDetail::DomainBound { .. } => "REFUSE_DOMAIN_BOUND",
            ReasoningRefusalDetail::ShapeMismatch { .. } => "REFUSE_SHAPE_MISMATCH",
            ReasoningRefusalDetail::InvalidModel { .. } => "REFUSE_INVALID_MODEL",
            ReasoningRefusalDetail::DescentResiduePair { .. } => "REFUSE_DESCENT_FIBRE_RESIDUE",
            ReasoningRefusalDetail::ClosureResiduePair { .. } => "REFUSE_CLOSURE_JOINT_RESIDUE",
            ReasoningRefusalDetail::HolonomyNonzeroWalk { .. } => "REFUSE_HOLONOMY_NONZERO_WALK",
            ReasoningRefusalDetail::DeterminationFiberCounterwitness { .. } => {
                "REFUSE_DETERMINATION_FIBER_COUNTERWITNESS"
            }
            ReasoningRefusalDetail::EmptyTermsList => "REFUSE_EMPTY_HOLDS_ON",
            ReasoningRefusalDetail::ImaginedTermsProvider { .. } => {
                "REFUSE_IMAGINED_TERMS_PROVIDER"
            }
            ReasoningRefusalDetail::UnsuppliedTerm { .. } => "REFUSE_UNSUPPLIED_TERM",
            ReasoningRefusalDetail::MissingCheckerReceipt => "REFUSE_MISSING_CHECKER_RECEIPT",
            ReasoningRefusalDetail::FailedCheckerReceipt { .. } => "REFUSE_FAILED_CHECKER_RECEIPT",
            ReasoningRefusalDetail::ChangedClaimDigest { .. } => "REFUSE_CHANGED_CLAIM_DIGEST",
            ReasoningRefusalDetail::TransplantedEvidence { .. } => {
                "REFUSE_TRANSPLANTED_CHECKER_EVIDENCE"
            }
            ReasoningRefusalDetail::InterruptedRelayCustody { .. } => {
                "REFUSE_INTERRUPTED_RELAY_CUSTODY"
            }
            ReasoningRefusalDetail::DuplicateOriginInsufficientWitnesses { .. } => {
                "REFUSE_DUPLICATE_ORIGIN_INSUFFICIENT_WITNESSES"
            }
            ReasoningRefusalDetail::SharedCheckerId { .. } => "REFUSE_SHARED_CHECKER_ID",
            ReasoningRefusalDetail::ReceiptDigestTampered { .. } => {
                "REFUSE_RECEIPT_DIGEST_TAMPERED"
            }
        }
    }

    fn canonical_payload(&self) -> String {
        let mut s = String::new();
        match self {
            ReasoningRefusalDetail::Overflow { op } => {
                let _ = write!(&mut s, "OVERFLOW:{op}");
            }
            ReasoningRefusalDetail::DomainBound { param, given, max } => {
                let _ = write!(&mut s, "DOMAIN_BOUND:{param}:{given}:{max}");
            }
            ReasoningRefusalDetail::ShapeMismatch {
                what,
                expected,
                actual,
            } => {
                let _ = write!(&mut s, "SHAPE_MISMATCH:{what}:{expected}:{actual}");
            }
            ReasoningRefusalDetail::InvalidModel { reason } => {
                let _ = write!(&mut s, "INVALID_MODEL:{reason}");
            }
            ReasoningRefusalDetail::DescentResiduePair {
                record_left,
                record_right,
                shared_report,
                readout_left,
                readout_right,
            } => {
                let _ = write!(
                    &mut s,
                    "DESCENT_RESIDUE:{record_left}:{record_right}:{shared_report}:{readout_left}:{readout_right}"
                );
            }
            ReasoningRefusalDetail::ClosureResiduePair {
                record_left,
                record_right,
                joint_reports,
                readout_left,
                readout_right,
            } => {
                let _ = write!(&mut s, "CLOSURE_RESIDUE:{record_left}:{record_right}:[");
                for (idx, val) in joint_reports.iter().enumerate() {
                    if idx > 0 {
                        s.push(',');
                    }
                    let _ = write!(&mut s, "{val}");
                }
                let _ = write!(&mut s, "]:{readout_left}:{readout_right}");
            }
            ReasoningRefusalDetail::HolonomyNonzeroWalk { root, walk, tally } => {
                let _ = write!(&mut s, "HOLONOMY_SCREAM:{root}:{tally}:[");
                for (idx, st) in walk.iter().enumerate() {
                    if idx > 0 {
                        s.push(',');
                    }
                    let dir = if st.forward { 'F' } else { 'B' };
                    let _ = write!(&mut s, "{}{}", st.link_index, dir);
                }
                s.push(']');
            }
            ReasoningRefusalDetail::DeterminationFiberCounterwitness {
                target_state,
                witness_state,
                shared_record,
            } => {
                let _ = write!(
                    &mut s,
                    "DETERMINATION_FIBER:{target_state}:{witness_state}:{shared_record}"
                );
            }
            ReasoningRefusalDetail::EmptyTermsList => {
                s.push_str("EMPTY_TERMS");
            }
            ReasoningRefusalDetail::ImaginedTermsProvider {
                provider_node,
                term_id,
            } => {
                let _ = write!(&mut s, "IMAGINED_PROVIDER:{provider_node}:{term_id}");
            }
            ReasoningRefusalDetail::UnsuppliedTerm { term_id } => {
                let _ = write!(&mut s, "UNSUPPLIED_TERM:{term_id}");
            }
            ReasoningRefusalDetail::MissingCheckerReceipt => {
                s.push_str("MISSING_RECEIPT");
            }
            ReasoningRefusalDetail::FailedCheckerReceipt { artifact_id } => {
                let _ = write!(&mut s, "FAILED_RECEIPT:{artifact_id}");
            }
            ReasoningRefusalDetail::ChangedClaimDigest {
                expected_sha256,
                recomputed_sha256,
            } => {
                let _ = write!(&mut s, "CHANGED_CLAIM:{expected_sha256}:{recomputed_sha256}");
            }
            ReasoningRefusalDetail::TransplantedEvidence {
                receipt_claim_id,
                target_claim_id,
                receipt_record_sha256,
                target_record_sha256,
                receipt_scope_tag,
                target_scope_tag,
            } => {
                let _ = write!(
                    &mut s,
                    "TRANSPLANTED:{receipt_claim_id}:{target_claim_id}:{receipt_record_sha256}:{target_record_sha256}:{receipt_scope_tag}:{target_scope_tag}"
                );
            }
            ReasoningRefusalDetail::InterruptedRelayCustody { report_tag, reason } => {
                let _ = write!(&mut s, "INTERRUPTED_CUSTODY:{report_tag}:{reason}");
            }
            ReasoningRefusalDetail::DuplicateOriginInsufficientWitnesses {
                distinct_origins,
                bound_reports,
                required_witnesses,
            } => {
                let _ = write!(
                    &mut s,
                    "DUPLICATE_ORIGIN:{distinct_origins}:{bound_reports}:{required_witnesses}"
                );
            }
            ReasoningRefusalDetail::SharedCheckerId { checker_id } => {
                let _ = write!(&mut s, "SHARED_CHECKER:{checker_id}");
            }
            ReasoningRefusalDetail::ReceiptDigestTampered {
                expected_sha256,
                actual_sha256,
            } => {
                let _ = write!(&mut s, "TAMPERED_DIGEST:{expected_sha256}:{actual_sha256}");
            }
        }
        s
    }
}

/// Structured SHA-256 refusal receipt returned on every Stage 8 refusal path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReasoningGateRefusal {
    pub gate_kind: GateKind,
    pub refusal_code: &'static str,
    pub claim_id: String,
    pub holds_on: Vec<String>,
    pub checker_id: String,
    pub detail: ReasoningRefusalDetail,
    pub receipt_sha256: String,
}

/// Pure-`std` FIPS 180-4 SHA-256 lowercase hex digest using checked indexing and shifts.
pub fn checked_sha256_hex(bytes: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len: u64 = u64::try_from(bytes.len())
        .ok()
        .and_then(|n| n.checked_mul(8))
        .unwrap_or(u64::MAX);
    let mut msg = bytes.to_vec();
    msg.push(0x80);
    while msg.len().checked_rem(64) != Some(56) {
        msg.push(0x00);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for (slot, word_bytes) in w.iter_mut().take(16).zip(chunk.chunks_exact(4)) {
            if let Ok(arr) = <[u8; 4]>::try_from(word_bytes) {
                let word = u32::from_be_bytes(arr);
                let _ = std::mem::replace(slot, word);
            }
        }
        for i in 16usize..64usize {
            let im15 = i.checked_sub(15).unwrap_or(0);
            let im2 = i.checked_sub(2).unwrap_or(0);
            let im16 = i.checked_sub(16).unwrap_or(0);
            let im7 = i.checked_sub(7).unwrap_or(0);
            let w15 = w.get(im15).copied().unwrap_or(0);
            let w2 = w.get(im2).copied().unwrap_or(0);
            let w16 = w.get(im16).copied().unwrap_or(0);
            let w7 = w.get(im7).copied().unwrap_or(0);
            let s0 = w15.rotate_right(7) ^ w15.rotate_right(18) ^ w15.checked_shr(3).unwrap_or(0);
            let s1 = w2.rotate_right(17) ^ w2.rotate_right(19) ^ w2.checked_shr(10).unwrap_or(0);
            let next_w = w16.wrapping_add(s0).wrapping_add(w7).wrapping_add(s1);
            if let Some(slot) = w.get_mut(i) {
                let _ = std::mem::replace(slot, next_w);
            }
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for (ki, wi) in K.iter().copied().zip(w.iter().copied()) {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(ki)
                .wrapping_add(wi);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        let deltas = [a, b, c, d, e, f, g, hh];
        for (slot, delta) in h.iter_mut().zip(deltas) {
            let updated = slot.wrapping_add(delta);
            let _ = std::mem::replace(slot, updated);
        }
    }

    let mut out = String::with_capacity(64);
    for word in h {
        let _ = write!(&mut out, "{word:08x}");
    }
    out
}

impl ReasoningGateRefusal {
    /// Builds a deterministic SHA-256 refusal receipt.
    pub fn new(
        gate_kind: GateKind,
        claim_id: impl Into<String>,
        holds_on: Vec<String>,
        checker_id: impl Into<String>,
        detail: ReasoningRefusalDetail,
    ) -> Self {
        let claim_id_str = claim_id.into();
        let checker_id_str = checker_id.into();
        let refusal_code = detail.code();
        let digest = Self::compute_digest(
            gate_kind,
            refusal_code,
            &claim_id_str,
            &holds_on,
            &checker_id_str,
            &detail,
        );
        Self {
            gate_kind,
            refusal_code,
            claim_id: claim_id_str,
            holds_on,
            checker_id: checker_id_str,
            detail,
            receipt_sha256: digest,
        }
    }

    /// Recomputes the canonical SHA-256 digest of a refusal receipt.
    pub fn compute_digest(
        gate_kind: GateKind,
        refusal_code: &'static str,
        claim_id: &str,
        holds_on: &[String],
        checker_id: &str,
        detail: &ReasoningRefusalDetail,
    ) -> String {
        let mut buf = String::new();
        let _ = write!(
            &mut buf,
            "REFUSAL_V1|{}|{}|{}|{}|[",
            gate_kind.tag(),
            refusal_code,
            claim_id,
            checker_id
        );
        for (idx, term) in holds_on.iter().enumerate() {
            if idx > 0 {
                buf.push(',');
            }
            buf.push_str(term);
        }
        let _ = write!(&mut buf, "]|{}", detail.canonical_payload());
        checked_sha256_hex(buf.as_bytes())
    }

    /// Checks that `receipt_sha256` matches the recomputed canonical digest and is 64 hex chars.
    pub fn verify_integrity(&self) -> Result<(), ReasoningGateRefusal> {
        let recomputed = Self::compute_digest(
            self.gate_kind,
            self.refusal_code,
            &self.claim_id,
            &self.holds_on,
            &self.checker_id,
            &self.detail,
        );
        if self.receipt_sha256.len() == 64 && self.receipt_sha256 == recomputed {
            Ok(())
        } else {
            Err(ReasoningGateRefusal::new(
                GateKind::WolandCrossCheck,
                self.claim_id.clone(),
                self.holds_on.clone(),
                self.checker_id.clone(),
                ReasoningRefusalDetail::ReceiptDigestTampered {
                    expected_sha256: recomputed,
                    actual_sha256: self.receipt_sha256.clone(),
                },
            ))
        }
    }

    fn arithmetic_overflow(op: &'static str) -> Self {
        Self::new(
            GateKind::Arithmetic,
            "ARITHMETIC_GUARD",
            vec![String::from("S0_lean_core_host")],
            "omega_stage8_kernel",
            ReasoningRefusalDetail::Overflow { op },
        )
    }

    fn domain_bound(param: &'static str, given: usize, max: usize) -> Self {
        Self::new(
            GateKind::Domain,
            "DOMAIN_GUARD",
            vec![String::from("S0_lean_core_host")],
            "omega_stage8_kernel",
            ReasoningRefusalDetail::DomainBound { param, given, max },
        )
    }

    fn invalid_model(gate: GateKind, reason: &'static str) -> Self {
        Self::new(
            gate,
            "MODEL_GUARD",
            vec![String::from("S0_lean_core_host")],
            "omega_stage8_kernel",
            ReasoningRefusalDetail::InvalidModel { reason },
        )
    }
}

/// Checked `usize` addition returning a structured refusal receipt on overflow.
#[inline(always)]
pub fn ck_add_usize(a: usize, b: usize, op: &'static str) -> Result<usize, ReasoningGateRefusal> {
    a.checked_add(b)
        .ok_or_else(|| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `usize` subtraction returning a structured refusal receipt on underflow.
#[inline(always)]
pub fn ck_sub_usize(a: usize, b: usize, op: &'static str) -> Result<usize, ReasoningGateRefusal> {
    a.checked_sub(b)
        .ok_or_else(|| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `usize` multiplication returning a structured refusal receipt on overflow.
#[inline(always)]
pub fn ck_mul_usize(a: usize, b: usize, op: &'static str) -> Result<usize, ReasoningGateRefusal> {
    a.checked_mul(b)
        .ok_or_else(|| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `usize` division returning a structured refusal receipt on zero divisor.
#[inline(always)]
pub fn ck_div_usize(a: usize, b: usize, op: &'static str) -> Result<usize, ReasoningGateRefusal> {
    a.checked_div(b)
        .ok_or_else(|| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `usize` remainder returning a structured refusal receipt on zero divisor.
#[inline(always)]
pub fn ck_rem_usize(a: usize, b: usize, op: &'static str) -> Result<usize, ReasoningGateRefusal> {
    a.checked_rem(b)
        .ok_or_else(|| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `usize` power `base^exp` returning a structured refusal receipt on overflow.
#[inline(always)]
pub fn ck_pow_usize(
    base: usize,
    exp: usize,
    op: &'static str,
) -> Result<usize, ReasoningGateRefusal> {
    let exp_u32 = ck_u32_from_usize(exp, op)?;
    base.checked_pow(exp_u32)
        .ok_or_else(|| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `u32` addition returning a structured refusal receipt on overflow.
#[inline(always)]
pub fn ck_add_u32(a: u32, b: u32, op: &'static str) -> Result<u32, ReasoningGateRefusal> {
    a.checked_add(b)
        .ok_or_else(|| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `u32` subtraction returning a structured refusal receipt on underflow.
#[inline(always)]
pub fn ck_sub_u32(a: u32, b: u32, op: &'static str) -> Result<u32, ReasoningGateRefusal> {
    a.checked_sub(b)
        .ok_or_else(|| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `i64` addition returning a structured refusal receipt on overflow.
#[inline(always)]
pub fn ck_add_i64(a: i64, b: i64, op: &'static str) -> Result<i64, ReasoningGateRefusal> {
    a.checked_add(b)
        .ok_or_else(|| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `i64` subtraction returning a structured refusal receipt on overflow.
#[inline(always)]
pub fn ck_sub_i64(a: i64, b: i64, op: &'static str) -> Result<i64, ReasoningGateRefusal> {
    a.checked_sub(b)
        .ok_or_else(|| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `i64` multiplication returning a structured refusal receipt on overflow.
#[inline(always)]
pub fn ck_mul_i64(a: i64, b: i64, op: &'static str) -> Result<i64, ReasoningGateRefusal> {
    a.checked_mul(b)
        .ok_or_else(|| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `i64` division returning a structured refusal receipt on zero or `i64::MIN` overflow.
#[inline(always)]
pub fn ck_div_i64(a: i64, b: i64, op: &'static str) -> Result<i64, ReasoningGateRefusal> {
    a.checked_div(b)
        .ok_or_else(|| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `i64` remainder returning a structured refusal receipt on zero or `i64::MIN` overflow.
#[inline(always)]
pub fn ck_rem_i64(a: i64, b: i64, op: &'static str) -> Result<i64, ReasoningGateRefusal> {
    a.checked_rem(b)
        .ok_or_else(|| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `i64` negation returning a structured refusal receipt on `i64::MIN`.
#[inline(always)]
pub fn ck_neg_i64(a: i64, op: &'static str) -> Result<i64, ReasoningGateRefusal> {
    a.checked_neg()
        .ok_or_else(|| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `i128` addition returning a structured refusal receipt on overflow.
#[inline(always)]
pub fn ck_add_i128(a: i128, b: i128, op: &'static str) -> Result<i128, ReasoningGateRefusal> {
    a.checked_add(b)
        .ok_or_else(|| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `i128` subtraction returning a structured refusal receipt on overflow.
#[inline(always)]
pub fn ck_sub_i128(a: i128, b: i128, op: &'static str) -> Result<i128, ReasoningGateRefusal> {
    a.checked_sub(b)
        .ok_or_else(|| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `i128` multiplication returning a structured refusal receipt on overflow.
#[inline(always)]
pub fn ck_mul_i128(a: i128, b: i128, op: &'static str) -> Result<i128, ReasoningGateRefusal> {
    a.checked_mul(b)
        .ok_or_else(|| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `i128` negation returning a structured refusal receipt on `i128::MIN`.
#[inline(always)]
pub fn ck_neg_i128(a: i128, op: &'static str) -> Result<i128, ReasoningGateRefusal> {
    a.checked_neg()
        .ok_or_else(|| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `usize -> u32` conversion returning a structured refusal receipt.
#[inline(always)]
pub fn ck_u32_from_usize(val: usize, op: &'static str) -> Result<u32, ReasoningGateRefusal> {
    u32::try_from(val).map_err(|_| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `u32 -> usize` conversion returning a structured refusal receipt.
#[inline(always)]
pub fn ck_usize_from_u32(val: u32, op: &'static str) -> Result<usize, ReasoningGateRefusal> {
    usize::try_from(val).map_err(|_| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `usize -> i64` conversion returning a structured refusal receipt.
#[inline(always)]
pub fn ck_i64_from_usize(val: usize, op: &'static str) -> Result<i64, ReasoningGateRefusal> {
    i64::try_from(val).map_err(|_| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `i64 -> usize` conversion returning a structured refusal receipt.
#[inline(always)]
pub fn ck_usize_from_i64(val: i64, op: &'static str) -> Result<usize, ReasoningGateRefusal> {
    usize::try_from(val).map_err(|_| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Checked `i64 -> i128` widening conversion.
#[inline(always)]
pub fn ck_i128_from_i64(val: i64) -> i128 {
    i128::from(val)
}

/// Checked `i128 -> i64` narrowing conversion returning a structured refusal receipt.
#[inline(always)]
pub fn ck_i64_from_i128(val: i128, op: &'static str) -> Result<i64, ReasoningGateRefusal> {
    i64::try_from(val).map_err(|_| ReasoningGateRefusal::arithmetic_overflow(op))
}

/// Bounds-checked shared slice access returning a structured refusal receipt.
#[inline(always)]
pub fn ck_get<'a, T>(
    slice: &'a [T],
    idx: usize,
    param: &'static str,
) -> Result<&'a T, ReasoningGateRefusal> {
    slice
        .get(idx)
        .ok_or_else(|| ReasoningGateRefusal::domain_bound(param, idx, slice.len()))
}

/// Bounds-checked `Copy` element read returning a structured refusal receipt.
#[inline(always)]
pub fn ck_get_copied<T: Copy>(
    slice: &[T],
    idx: usize,
    param: &'static str,
) -> Result<T, ReasoningGateRefusal> {
    slice
        .get(idx)
        .copied()
        .ok_or_else(|| ReasoningGateRefusal::domain_bound(param, idx, slice.len()))
}

/// Bounds-checked mutable slice access returning a structured refusal receipt.
#[inline(always)]
pub fn ck_get_mut<'a, T>(
    slice: &'a mut [T],
    idx: usize,
    param: &'static str,
) -> Result<&'a mut T, ReasoningGateRefusal> {
    let len = slice.len();
    slice
        .get_mut(idx)
        .ok_or_else(|| ReasoningGateRefusal::domain_bound(param, idx, len))
}

// ============================================================================
// Gate 1 (`DER-13002` / `DER-14800`): Descent Gate
// ============================================================================

/// Certificate emitted when a finite readout descends through a single report map.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DescentCertificate {
    pub claim_id: String,
    pub checker_id: String,
    pub holds_on: Vec<String>,
    pub record_count: usize,
    pub factor_table: BTreeMap<u32, i64>,
    pub joint_state_count: usize,
    pub max_fibre_memory: usize,
    pub certificate_sha256: String,
}

impl DescentCertificate {
    /// Recomputes and checks `certificate_sha256`.
    pub fn compute_digest(
        claim_id: &str,
        checker_id: &str,
        holds_on: &[String],
        record_count: usize,
        factor_table: &BTreeMap<u32, i64>,
    ) -> String {
        let mut buf = String::new();
        let _ = write!(
            &mut buf,
            "CERT_DESCENT_V1|{claim_id}|{checker_id}|{record_count}|["
        );
        for (idx, t) in holds_on.iter().enumerate() {
            if idx > 0 {
                buf.push(',');
            }
            buf.push_str(t);
        }
        buf.push_str("]|[");
        for (idx, (rep, val)) in factor_table.iter().enumerate() {
            if idx > 0 {
                buf.push(',');
            }
            let _ = write!(&mut buf, "{rep}:{val}");
        }
        buf.push(']');
        checked_sha256_hex(buf.as_bytes())
    }
}

/// Evaluates the Stage 8 Descent Gate (`DER-13002` `descends_iff_fibre_constant`).
pub fn eval_descent_gate(
    claim_id: &str,
    checker_id: &str,
    holds_on: &[String],
    reports: &[u32],
    readouts: &[i64],
) -> Result<DescentCertificate, ReasoningGateRefusal> {
    if reports.len() != readouts.len() {
        return Err(ReasoningGateRefusal::new(
            GateKind::Descent,
            claim_id,
            holds_on.to_vec(),
            checker_id,
            ReasoningRefusalDetail::ShapeMismatch {
                what: "descent_reports_vs_readouts",
                expected: reports.len(),
                actual: readouts.len(),
            },
        ));
    }
    if reports.len() > MAX_GATE_RECORDS {
        return Err(ReasoningGateRefusal::new(
            GateKind::Descent,
            claim_id,
            holds_on.to_vec(),
            checker_id,
            ReasoningRefusalDetail::DomainBound {
                param: "descent_records",
                given: reports.len(),
                max: MAX_GATE_RECORDS,
            },
        ));
    }

    let mut seen: BTreeMap<u32, (usize, i64)> = BTreeMap::new();
    let mut joint_states: BTreeSet<(u32, i64)> = BTreeSet::new();
    let mut fibre_sets: BTreeMap<u32, BTreeSet<i64>> = BTreeMap::new();

    for (idx, (rep, ro)) in reports.iter().copied().zip(readouts.iter().copied()).enumerate() {
        joint_states.insert((rep, ro));
        fibre_sets.entry(rep).or_default().insert(ro);
        if let Some((first_idx, first_ro)) = seen.get(&rep).copied() {
            if first_ro != ro {
                return Err(ReasoningGateRefusal::new(
                    GateKind::Descent,
                    claim_id,
                    holds_on.to_vec(),
                    checker_id,
                    ReasoningRefusalDetail::DescentResiduePair {
                        record_left: first_idx,
                        record_right: idx,
                        shared_report: rep,
                        readout_left: first_ro,
                        readout_right: ro,
                    },
                ));
            }
        } else {
            seen.insert(rep, (idx, ro));
        }
    }

    let factor_table: BTreeMap<u32, i64> =
        seen.into_iter().map(|(rep, (_, ro))| (rep, ro)).collect();
    for (rep, ro) in reports.iter().copied().zip(readouts.iter().copied()) {
        let factored = factor_table.get(&rep).copied().ok_or_else(|| {
            ReasoningGateRefusal::invalid_model(GateKind::Descent, "missing factor entry")
        })?;
        if factored != ro {
            return Err(ReasoningGateRefusal::invalid_model(
                GateKind::Descent,
                "factor table mismatch",
            ));
        }
    }

    let max_fibre_memory = fibre_sets
        .values()
        .map(BTreeSet::len)
        .max()
        .unwrap_or(0);
    let digest = DescentCertificate::compute_digest(
        claim_id,
        checker_id,
        holds_on,
        reports.len(),
        &factor_table,
    );
    Ok(DescentCertificate {
        claim_id: String::from(claim_id),
        checker_id: String::from(checker_id),
        holds_on: holds_on.to_vec(),
        record_count: reports.len(),
        factor_table,
        joint_state_count: joint_states.len(),
        max_fibre_memory,
        certificate_sha256: digest,
    })
}

/// Summary of an exhaustive `(q : Fin n -> Fin m, a : Fin n -> Fin v)` function-space census.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DescentFunctionSpaceCensus {
    pub record_count: usize,
    pub report_codomain: usize,
    pub readout_codomain: usize,
    pub total_pairs: usize,
    pub descending_count: usize,
    pub residue_refused_count: usize,
    pub verified_receipt_count: usize,
}

/// Decodes `code` in uniform base `radix` into `len` digits using checked division/remainder.
pub fn decode_base_digits(
    mut code: usize,
    radix: usize,
    len: usize,
) -> Result<Vec<usize>, ReasoningGateRefusal> {
    if radix == 0 {
        return Err(ReasoningGateRefusal::invalid_model(
            GateKind::Domain,
            "zero radix",
        ));
    }
    let mut digits = Vec::with_capacity(len);
    for _ in 0..len {
        let rem = ck_rem_usize(code, radix, "decode_base_rem")?;
        code = ck_div_usize(code, radix, "decode_base_div")?;
        digits.push(rem);
    }
    Ok(digits)
}

/// Exhaustively evaluates [`eval_descent_gate`] across all `(m^n)` by `(v^n)` report/readout pairs.
pub fn run_descent_function_space_census(
    record_count: usize,
    report_codomain: usize,
    readout_codomain: usize,
) -> Result<DescentFunctionSpaceCensus, ReasoningGateRefusal> {
    if record_count == 0 || record_count > 5 {
        return Err(ReasoningGateRefusal::domain_bound(
            "descent_census_records",
            record_count,
            5,
        ));
    }
    if report_codomain == 0 || report_codomain > 5 {
        return Err(ReasoningGateRefusal::domain_bound(
            "descent_census_report_codomain",
            report_codomain,
            5,
        ));
    }
    if readout_codomain == 0 || readout_codomain > 5 {
        return Err(ReasoningGateRefusal::domain_bound(
            "descent_census_readout_codomain",
            readout_codomain,
            5,
        ));
    }

    let report_maps = ck_pow_usize(report_codomain, record_count, "descent_report_pow")?;
    let readout_maps = ck_pow_usize(readout_codomain, record_count, "descent_readout_pow")?;
    let total_pairs = ck_mul_usize(report_maps, readout_maps, "descent_total_pairs")?;

    let holds = vec![String::from("S0_lean_core_host")];
    let mut descending_count: usize = 0;
    let mut residue_refused_count: usize = 0;
    let mut verified_receipt_count: usize = 0;

    for q_code in 0..report_maps {
        let q_digits = decode_base_digits(q_code, report_codomain, record_count)?;
        let mut q_vec = Vec::with_capacity(record_count);
        for d in q_digits {
            q_vec.push(ck_u32_from_usize(d, "descent_q_u32")?);
        }
        for a_code in 0..readout_maps {
            let a_digits = decode_base_digits(a_code, readout_codomain, record_count)?;
            let mut a_vec = Vec::with_capacity(record_count);
            for d in a_digits {
                a_vec.push(ck_i64_from_usize(d, "descent_a_i64")?);
            }

            match eval_descent_gate(
                "DER-14800-DESCENT",
                "omega_stage8_kernel",
                &holds,
                &q_vec,
                &a_vec,
            ) {
                Ok(cert) => {
                    if cert.max_fibre_memory != 1 {
                        return Err(ReasoningGateRefusal::invalid_model(
                            GateKind::Descent,
                            "descending readout must have fibre memory 1",
                        ));
                    }
                    descending_count = ck_add_usize(descending_count, 1, "descending_count_inc")?;
                    verified_receipt_count =
                        ck_add_usize(verified_receipt_count, 1, "verified_receipt_inc")?;
                }
                Err(refusal) => {
                    refusal.verify_integrity()?;
                    match refusal.detail {
                        ReasoningRefusalDetail::DescentResiduePair {
                            record_left,
                            record_right,
                            shared_report,
                            readout_left,
                            readout_right,
                        } => {
                            let ql = ck_get_copied(&q_vec, record_left, "residue_ql")?;
                            let qr = ck_get_copied(&q_vec, record_right, "residue_qr")?;
                            let al = ck_get_copied(&a_vec, record_left, "residue_al")?;
                            let ar = ck_get_copied(&a_vec, record_right, "residue_ar")?;
                            if record_left >= record_right
                                || ql != shared_report
                                || qr != shared_report
                                || al != readout_left
                                || ar != readout_right
                                || readout_left == readout_right
                            {
                                return Err(ReasoningGateRefusal::invalid_model(
                                    GateKind::Descent,
                                    "invalid descent residue witness",
                                ));
                            }
                        }
                        _ => {
                            return Err(ReasoningGateRefusal::invalid_model(
                                GateKind::Descent,
                                "unexpected refusal detail in descent census",
                            ));
                        }
                    }
                    residue_refused_count =
                        ck_add_usize(residue_refused_count, 1, "residue_refused_inc")?;
                    verified_receipt_count =
                        ck_add_usize(verified_receipt_count, 1, "verified_receipt_inc")?;
                }
            }
        }
    }

    Ok(DescentFunctionSpaceCensus {
        record_count,
        report_codomain,
        readout_codomain,
        total_pairs,
        descending_count,
        residue_refused_count,
        verified_receipt_count,
    })
}

/// Evaluates all `readout_codomain^n` readouts against one fixed report map `fixed_report`.
pub fn run_fixed_report_readout_census(
    fixed_report: &[u32],
    readout_codomain: usize,
) -> Result<(usize, usize, usize), ReasoningGateRefusal> {
    if fixed_report.is_empty() || fixed_report.len() > 8 {
        return Err(ReasoningGateRefusal::domain_bound(
            "fixed_report_len",
            fixed_report.len(),
            8,
        ));
    }
    let total = ck_pow_usize(readout_codomain, fixed_report.len(), "fixed_report_pow")?;
    let holds = vec![String::from("S0_lean_core_host")];
    let mut descending: usize = 0;
    let mut residue: usize = 0;
    for code in 0..total {
        let digits = decode_base_digits(code, readout_codomain, fixed_report.len())?;
        let mut a_vec = Vec::with_capacity(fixed_report.len());
        for d in digits {
            a_vec.push(ck_i64_from_usize(d, "fixed_readout_i64")?);
        }
        match eval_descent_gate(
            "DER-14800-FIXED-REPORT",
            "omega_stage8_kernel",
            &holds,
            fixed_report,
            &a_vec,
        ) {
            Ok(_) => {
                descending = ck_add_usize(descending, 1, "fixed_desc_inc")?;
            }
            Err(refusal) => {
                refusal.verify_integrity()?;
                residue = ck_add_usize(residue, 1, "fixed_res_inc")?;
            }
        }
    }
    Ok((total, descending, residue))
}

// ============================================================================
// Gate 2 (`DER-13004` / `DER-14800`): Closure Gate
// ============================================================================

/// Certificate emitted when a finite readout is recoverable from a report family.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosureCertificate {
    pub claim_id: String,
    pub checker_id: String,
    pub holds_on: Vec<String>,
    pub record_count: usize,
    pub report_count: usize,
    pub joint_factor_table: BTreeMap<Vec<u32>, i64>,
    pub certificate_sha256: String,
}

impl ClosureCertificate {
    /// Computes deterministic SHA-256 digest of a [`ClosureCertificate`].
    pub fn compute_digest(
        claim_id: &str,
        checker_id: &str,
        holds_on: &[String],
        record_count: usize,
        report_count: usize,
        joint_factor_table: &BTreeMap<Vec<u32>, i64>,
    ) -> String {
        let mut buf = String::new();
        let _ = write!(
            &mut buf,
            "CERT_CLOSURE_V1|{claim_id}|{checker_id}|{record_count}|{report_count}|["
        );
        for (idx, t) in holds_on.iter().enumerate() {
            if idx > 0 {
                buf.push(',');
            }
            buf.push_str(t);
        }
        buf.push_str("]|[");
        for (idx, (joint_key, val)) in joint_factor_table.iter().enumerate() {
            if idx > 0 {
                buf.push(';');
            }
            buf.push('(');
            for (j, k) in joint_key.iter().enumerate() {
                if j > 0 {
                    buf.push(',');
                }
                let _ = write!(&mut buf, "{k}");
            }
            let _ = write!(&mut buf, "):{val}");
        }
        buf.push(']');
        checked_sha256_hex(buf.as_bytes())
    }
}

/// Evaluates the Stage 8 Closure Gate (`DER-13004` `closure_iff` and `residue_iff`).
pub fn eval_closure_gate(
    claim_id: &str,
    checker_id: &str,
    holds_on: &[String],
    report_family: &[Vec<u32>],
    readouts: &[i64],
) -> Result<ClosureCertificate, ReasoningGateRefusal> {
    if readouts.len() > MAX_GATE_RECORDS {
        return Err(ReasoningGateRefusal::new(
            GateKind::Closure,
            claim_id,
            holds_on.to_vec(),
            checker_id,
            ReasoningRefusalDetail::DomainBound {
                param: "closure_records",
                given: readouts.len(),
                max: MAX_GATE_RECORDS,
            },
        ));
    }
    if report_family.len() > MAX_REPORT_FAMILY {
        return Err(ReasoningGateRefusal::new(
            GateKind::Closure,
            claim_id,
            holds_on.to_vec(),
            checker_id,
            ReasoningRefusalDetail::DomainBound {
                param: "closure_family_len",
                given: report_family.len(),
                max: MAX_REPORT_FAMILY,
            },
        ));
    }
    for r in report_family {
        if r.len() != readouts.len() {
            return Err(ReasoningGateRefusal::new(
                GateKind::Closure,
                claim_id,
                holds_on.to_vec(),
                checker_id,
                ReasoningRefusalDetail::ShapeMismatch {
                    what: "closure_report_len_vs_readout_len",
                    expected: readouts.len(),
                    actual: r.len(),
                },
            ));
        }
    }

    let mut seen: BTreeMap<Vec<u32>, (usize, i64)> = BTreeMap::new();
    for (x, ro) in readouts.iter().copied().enumerate() {
        let mut joint_key = Vec::with_capacity(report_family.len());
        for rep_table in report_family {
            let val = ck_get_copied(rep_table, x, "closure_rep_val")?;
            joint_key.push(val);
        }
        if let Some((first_idx, first_ro)) = seen.get(&joint_key).copied() {
            if first_ro != ro {
                return Err(ReasoningGateRefusal::new(
                    GateKind::Closure,
                    claim_id,
                    holds_on.to_vec(),
                    checker_id,
                    ReasoningRefusalDetail::ClosureResiduePair {
                        record_left: first_idx,
                        record_right: x,
                        joint_reports: joint_key,
                        readout_left: first_ro,
                        readout_right: ro,
                    },
                ));
            }
        } else {
            seen.insert(joint_key, (x, ro));
        }
    }

    let joint_factor_table: BTreeMap<Vec<u32>, i64> =
        seen.into_iter().map(|(k, (_, v))| (k, v)).collect();
    for (x, ro) in readouts.iter().copied().enumerate() {
        let mut joint_key = Vec::with_capacity(report_family.len());
        for rep_table in report_family {
            joint_key.push(ck_get_copied(rep_table, x, "closure_verify_val")?);
        }
        let decoded = joint_factor_table.get(&joint_key).copied().ok_or_else(|| {
            ReasoningGateRefusal::invalid_model(GateKind::Closure, "missing joint factor key")
        })?;
        if decoded != ro {
            return Err(ReasoningGateRefusal::invalid_model(
                GateKind::Closure,
                "joint factor mismatch",
            ));
        }
    }

    let digest = ClosureCertificate::compute_digest(
        claim_id,
        checker_id,
        holds_on,
        readouts.len(),
        report_family.len(),
        &joint_factor_table,
    );
    Ok(ClosureCertificate {
        claim_id: String::from(claim_id),
        checker_id: String::from(checker_id),
        holds_on: holds_on.to_vec(),
        record_count: readouts.len(),
        report_count: report_family.len(),
        joint_factor_table,
        certificate_sha256: digest,
    })
}

/// Summary of the 2-report closure census over `Fin 3 -> Fin 2`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosureTwoReportCensus {
    pub total_two_report_families_for_a3: usize,
    pub closing_for_a3: usize,
    pub strictly_cooperative_for_a3: usize,
    pub residue_for_a3: usize,
    pub total_512_triples: usize,
    pub triples_closing: usize,
    pub triples_residue: usize,
}

/// Runs the exhaustive 2-report closure census on `Fin 3` (`64` families against `a3 = [0,1,0]`
/// and all `512` `(F_0, F_1, a)` binary triples).
pub fn run_closure_two_report_census() -> Result<ClosureTwoReportCensus, ReasoningGateRefusal> {
    let holds = vec![String::from("S0_lean_core_host")];
    let a3 = [0i64, 1i64, 0i64];

    let mut total_for_a3: usize = 0;
    let mut closing_for_a3: usize = 0;
    let mut strictly_cooperative_for_a3: usize = 0;
    let mut residue_for_a3: usize = 0;

    for f0_code in 0..8usize {
        let f0_d = decode_base_digits(f0_code, 2, 3)?;
        let mut f0 = Vec::with_capacity(3);
        for d in f0_d {
            f0.push(ck_u32_from_usize(d, "f0_u32")?);
        }
        let f0_solo_ok = eval_closure_gate(
            "DER-14800-SOLO0",
            "omega_stage8_kernel",
            &holds,
            std::slice::from_ref(&f0),
            &a3,
        )
        .is_ok();

        for f1_code in 0..8usize {
            let f1_d = decode_base_digits(f1_code, 2, 3)?;
            let mut f1 = Vec::with_capacity(3);
            for d in f1_d {
                f1.push(ck_u32_from_usize(d, "f1_u32")?);
            }
            let f1_solo_ok = eval_closure_gate(
                "DER-14800-SOLO1",
                "omega_stage8_kernel",
                &holds,
                std::slice::from_ref(&f1),
                &a3,
            )
            .is_ok();

            total_for_a3 = ck_add_usize(total_for_a3, 1, "total_for_a3_inc")?;
            let fam = vec![f0.clone(), f1];
            match eval_closure_gate("DER-14800-CLOSURE", "omega_stage8_kernel", &holds, &fam, &a3) {
                Ok(_) => {
                    closing_for_a3 = ck_add_usize(closing_for_a3, 1, "closing_a3_inc")?;
                    if !f0_solo_ok && !f1_solo_ok {
                        strictly_cooperative_for_a3 =
                            ck_add_usize(strictly_cooperative_for_a3, 1, "coop_a3_inc")?;
                    }
                }
                Err(refusal) => {
                    refusal.verify_integrity()?;
                    residue_for_a3 = ck_add_usize(residue_for_a3, 1, "res_a3_inc")?;
                }
            }
        }
    }

    let mut total_512_triples: usize = 0;
    let mut triples_closing: usize = 0;
    let mut triples_residue: usize = 0;

    for f0_code in 0..8usize {
        let f0_d = decode_base_digits(f0_code, 2, 3)?;
        let mut f0 = Vec::with_capacity(3);
        for d in f0_d {
            f0.push(ck_u32_from_usize(d, "f0_512_u32")?);
        }
        for f1_code in 0..8usize {
            let f1_d = decode_base_digits(f1_code, 2, 3)?;
            let mut f1 = Vec::with_capacity(3);
            for d in f1_d {
                f1.push(ck_u32_from_usize(d, "f1_512_u32")?);
            }
            let fam = vec![f0.clone(), f1];
            for a_code in 0..8usize {
                let a_d = decode_base_digits(a_code, 2, 3)?;
                let mut a_vec = Vec::with_capacity(3);
                for d in a_d {
                    a_vec.push(ck_i64_from_usize(d, "a_512_i64")?);
                }
                total_512_triples = ck_add_usize(total_512_triples, 1, "triples_512_inc")?;
                match eval_closure_gate(
                    "DER-14800-CLOSURE-512",
                    "omega_stage8_kernel",
                    &holds,
                    &fam,
                    &a_vec,
                ) {
                    Ok(_) => {
                        triples_closing = ck_add_usize(triples_closing, 1, "triples_close_inc")?;
                    }
                    Err(refusal) => {
                        refusal.verify_integrity()?;
                        triples_residue = ck_add_usize(triples_residue, 1, "triples_res_inc")?;
                    }
                }
            }
        }
    }

    Ok(ClosureTwoReportCensus {
        total_two_report_families_for_a3: total_for_a3,
        closing_for_a3,
        strictly_cooperative_for_a3,
        residue_for_a3,
        total_512_triples,
        triples_closing,
        triples_residue,
    })
}

// ============================================================================
// Gate 3 (`DER-13003` + `DER-14500` / `DER-14800`): Holonomy Gate
// ============================================================================

/// Certificate emitted when a directed tally graph is exact (zero closed-walk holonomy).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HolonomyExactCertificate {
    pub claim_id: String,
    pub checker_id: String,
    pub holds_on: Vec<String>,
    pub place_count: usize,
    pub link_count: usize,
    pub component_count: usize,
    pub cycle_rank: usize,
    pub potential: Vec<i128>,
    pub query_walk_tally: i128,
    pub certificate_sha256: String,
}

impl HolonomyExactCertificate {
    /// Computes deterministic SHA-256 digest of a [`HolonomyExactCertificate`].
    pub fn compute_digest(
        claim_id: &str,
        checker_id: &str,
        holds_on: &[String],
        place_count: usize,
        link_count: usize,
        potential: &[i128],
        query_walk_tally: i128,
    ) -> String {
        let mut buf = String::new();
        let _ = write!(
            &mut buf,
            "CERT_HOLONOMY_V1|{claim_id}|{checker_id}|{place_count}|{link_count}|{query_walk_tally}|["
        );
        for (idx, t) in holds_on.iter().enumerate() {
            if idx > 0 {
                buf.push(',');
            }
            buf.push_str(t);
        }
        buf.push_str("]|[");
        for (idx, p) in potential.iter().enumerate() {
            if idx > 0 {
                buf.push(',');
            }
            let _ = write!(&mut buf, "{p}");
        }
        buf.push(']');
        checked_sha256_hex(buf.as_bytes())
    }
}

fn signed_step_endpoints_and_tally(
    link: &DirectedTallyLink,
    forward: bool,
) -> Result<(usize, usize, i128), ReasoningGateRefusal> {
    let w = ck_i128_from_i64(link.tally);
    if forward {
        Ok((link.src, link.dst, w))
    } else {
        let neg_w = ck_neg_i128(w, "holonomy_neg_tally")?;
        Ok((link.dst, link.src, neg_w))
    }
}

/// Evaluates the signed `i128` tally and endpoint of a formal walk on a directed tally graph.
pub fn checked_walk_tally(
    place_count: usize,
    links: &[DirectedTallyLink],
    start: usize,
    walk: &[DirectedWalkStep],
) -> Result<(usize, i128), ReasoningGateRefusal> {
    if place_count == 0 || place_count > MAX_HOLONOMY_PLACES {
        return Err(ReasoningGateRefusal::domain_bound(
            "holonomy_places",
            place_count,
            MAX_HOLONOMY_PLACES,
        ));
    }
    if links.len() > MAX_HOLONOMY_LINKS {
        return Err(ReasoningGateRefusal::domain_bound(
            "holonomy_links",
            links.len(),
            MAX_HOLONOMY_LINKS,
        ));
    }
    if walk.len() > MAX_WALK_STEPS_STAGE8 {
        return Err(ReasoningGateRefusal::domain_bound(
            "holonomy_walk_steps",
            walk.len(),
            MAX_WALK_STEPS_STAGE8,
        ));
    }
    for link in links {
        if link.src >= place_count || link.dst >= place_count {
            return Err(ReasoningGateRefusal::invalid_model(
                GateKind::Holonomy,
                "link endpoint outside declared places",
            ));
        }
    }
    if start >= place_count {
        return Err(ReasoningGateRefusal::domain_bound(
            "holonomy_walk_start",
            start,
            place_count,
        ));
    }

    let mut at = start;
    let mut total: i128 = 0;
    for step in walk {
        let link = ck_get(links, step.link_index, "holonomy_step_link")?;
        let (s, t, w) = signed_step_endpoints_and_tally(link, step.forward)?;
        if s != at {
            return Err(ReasoningGateRefusal::invalid_model(
                GateKind::Holonomy,
                "walk step does not chain from current place",
            ));
        }
        total = ck_add_i128(total, w, "holonomy_walk_tally_add")?;
        at = t;
    }
    Ok((at, total))
}

/// Evaluates the Stage 8 Holonomy Gate (`DER-13003` `exact_iff_closed_zero` + spanning-forest check).
pub fn eval_holonomy_gate(
    claim_id: &str,
    checker_id: &str,
    holds_on: &[String],
    place_count: usize,
    links: &[DirectedTallyLink],
    query_closed_walk: Option<(usize, &[DirectedWalkStep])>,
) -> Result<HolonomyExactCertificate, ReasoningGateRefusal> {
    if place_count == 0 || place_count > MAX_HOLONOMY_PLACES {
        return Err(ReasoningGateRefusal::new(
            GateKind::Holonomy,
            claim_id,
            holds_on.to_vec(),
            checker_id,
            ReasoningRefusalDetail::DomainBound {
                param: "holonomy_places",
                given: place_count,
                max: MAX_HOLONOMY_PLACES,
            },
        ));
    }
    if links.len() > MAX_HOLONOMY_LINKS {
        return Err(ReasoningGateRefusal::new(
            GateKind::Holonomy,
            claim_id,
            holds_on.to_vec(),
            checker_id,
            ReasoningRefusalDetail::DomainBound {
                param: "holonomy_links",
                given: links.len(),
                max: MAX_HOLONOMY_LINKS,
            },
        ));
    }
    for link in links {
        if link.src >= place_count || link.dst >= place_count {
            return Err(ReasoningGateRefusal::new(
                GateKind::Holonomy,
                claim_id,
                holds_on.to_vec(),
                checker_id,
                ReasoningRefusalDetail::InvalidModel {
                    reason: "link endpoint outside declared places",
                },
            ));
        }
    }

    let mut verified_query_tally: i128 = 0;
    if let Some((q_root, q_walk)) = query_closed_walk {
        let (end_place, q_tally) = checked_walk_tally(place_count, links, q_root, q_walk)?;
        if end_place != q_root {
            return Err(ReasoningGateRefusal::new(
                GateKind::Holonomy,
                claim_id,
                holds_on.to_vec(),
                checker_id,
                ReasoningRefusalDetail::InvalidModel {
                    reason: "queried walk is not closed",
                },
            ));
        }
        if q_tally != 0 {
            return Err(ReasoningGateRefusal::new(
                GateKind::Holonomy,
                claim_id,
                holds_on.to_vec(),
                checker_id,
                ReasoningRefusalDetail::HolonomyNonzeroWalk {
                    root: q_root,
                    walk: q_walk.to_vec(),
                    tally: q_tally,
                },
            ));
        }
        verified_query_tally = q_tally;
    }

    let mut phi: Vec<Option<i128>> = vec![None; place_count];
    let mut routes: Vec<Vec<DirectedWalkStep>> = vec![Vec::new(); place_count];
    let mut component_count: usize = 0;

    for root in 0..place_count {
        if ck_get_copied(&phi, root, "holonomy_phi_root")?.is_some() {
            continue;
        }
        component_count = ck_add_usize(component_count, 1, "holonomy_comp_inc")?;
        {
            let root_slot = ck_get_mut(&mut phi, root, "holonomy_phi_root_mut")?;
            let _ = std::mem::replace(root_slot, Some(0));
        }
        let mut stack = vec![root];
        while let Some(v) = stack.pop() {
            let pv = ck_get_copied(&phi, v, "holonomy_phi_v")?.ok_or_else(|| {
                ReasoningGateRefusal::invalid_model(GateKind::Holonomy, "missing visited potential")
            })?;
            let route_v = ck_get(&routes, v, "holonomy_route_v")?.clone();

            for (link_idx, link) in links.iter().enumerate() {
                for forward in [true, false] {
                    let (s, t, w) = signed_step_endpoints_and_tally(link, forward)?;
                    if s != v {
                        continue;
                    }
                    let want = ck_add_i128(pv, w, "holonomy_want_add")?;
                    let current_t = ck_get_copied(&phi, t, "holonomy_phi_t")?;
                    match current_t {
                        None => {
                            let mut next_route = route_v.clone();
                            next_route.push(DirectedWalkStep {
                                link_index: link_idx,
                                forward,
                            });
                            {
                                let phi_t_mut = ck_get_mut(&mut phi, t, "holonomy_phi_t_mut")?;
                                let _ = std::mem::replace(phi_t_mut, Some(want));
                            }
                            {
                                let route_t_mut =
                                    ck_get_mut(&mut routes, t, "holonomy_route_t_mut")?;
                                let _ = std::mem::replace(route_t_mut, next_route);
                            }
                            stack.push(t);
                        }
                        Some(have) if have != want => {
                            let route_t = ck_get(&routes, t, "holonomy_route_t")?;
                            let mut closed_walk = route_v.clone();
                            closed_walk.push(DirectedWalkStep {
                                link_index: link_idx,
                                forward,
                            });
                            for rev_step in route_t.iter().rev() {
                                closed_walk.push(DirectedWalkStep {
                                    link_index: rev_step.link_index,
                                    forward: !rev_step.forward,
                                });
                            }
                            let gap = ck_sub_i128(want, have, "holonomy_gap_sub")?;
                            let (end_p, checked_gap) =
                                checked_walk_tally(place_count, links, root, &closed_walk)?;
                            if end_p != root || checked_gap != gap || gap == 0 {
                                return Err(ReasoningGateRefusal::invalid_model(
                                    GateKind::Holonomy,
                                    "closed scream walk verification mismatch",
                                ));
                            }
                            return Err(ReasoningGateRefusal::new(
                                GateKind::Holonomy,
                                claim_id,
                                holds_on.to_vec(),
                                checker_id,
                                ReasoningRefusalDetail::HolonomyNonzeroWalk {
                                    root,
                                    walk: closed_walk,
                                    tally: gap,
                                },
                            ));
                        }
                        Some(_) => {}
                    }
                }
            }
        }
    }

    let mut potential = Vec::with_capacity(place_count);
    for slot in phi {
        potential.push(slot.unwrap_or(0));
    }
    for link in links {
        let p_dst = ck_get_copied(&potential, link.dst, "holonomy_verify_dst")?;
        let p_src = ck_get_copied(&potential, link.src, "holonomy_verify_src")?;
        let diff = ck_sub_i128(p_dst, p_src, "holonomy_verify_diff")?;
        if diff != ck_i128_from_i64(link.tally) {
            return Err(ReasoningGateRefusal::invalid_model(
                GateKind::Holonomy,
                "potential difference mismatch on link",
            ));
        }
    }

    let links_plus_comps = ck_add_usize(links.len(), component_count, "holonomy_m_plus_c")?;
    let cycle_rank = ck_sub_usize(links_plus_comps, place_count, "holonomy_cycle_rank")?;
    let digest = HolonomyExactCertificate::compute_digest(
        claim_id,
        checker_id,
        holds_on,
        place_count,
        links.len(),
        &potential,
        verified_query_tally,
    );
    Ok(HolonomyExactCertificate {
        claim_id: String::from(claim_id),
        checker_id: String::from(checker_id),
        holds_on: holds_on.to_vec(),
        place_count,
        link_count: links.len(),
        component_count,
        cycle_rank,
        potential,
        query_walk_tally: verified_query_tally,
        certificate_sha256: digest,
    })
}

/// Canonical `DER-13003` reunion graph (`0->1` tally `1`, `1->2` tally `1`, `0->2` tally `40`).
pub fn reunion_scream_graph_stage8() -> Vec<DirectedTallyLink> {
    vec![
        DirectedTallyLink {
            src: 0,
            dst: 1,
            tally: 1,
        },
        DirectedTallyLink {
            src: 1,
            dst: 2,
            tally: 1,
        },
        DirectedTallyLink {
            src: 0,
            dst: 2,
            tally: 40,
        },
    ]
}

/// Runs the `DER-13003` integer weight census on the 3-link reunion triangle (`125` assignments ->
/// `19` exact + `106` scream) and 2-link parallel pair (`25` assignments -> `5` exact + `20` scream).
pub fn run_holonomy_triangle_and_parallel_census(
) -> Result<(usize, usize, usize, usize, usize, usize), ReasoningGateRefusal> {
    let holds = vec![String::from("S0_lean_core_host")];
    let neg2 = ck_neg_i64(2, "neg2")?;
    let neg1 = ck_neg_i64(1, "neg1")?;
    let weights = [neg2, neg1, 0i64, 1i64, 2i64];

    let mut tri_total: usize = 0;
    let mut tri_exact: usize = 0;
    let mut tri_scream: usize = 0;

    for w0 in weights {
        for w1 in weights {
            for w2 in weights {
                tri_total = ck_add_usize(tri_total, 1, "tri_total_inc")?;
                let g = [
                    DirectedTallyLink {
                        src: 0,
                        dst: 1,
                        tally: w0,
                    },
                    DirectedTallyLink {
                        src: 1,
                        dst: 2,
                        tally: w1,
                    },
                    DirectedTallyLink {
                        src: 0,
                        dst: 2,
                        tally: w2,
                    },
                ];
                match eval_holonomy_gate(
                    "DER-14800-HOL-TRI",
                    "omega_stage8_kernel",
                    &holds,
                    3,
                    &g,
                    None,
                ) {
                    Ok(_) => {
                        tri_exact = ck_add_usize(tri_exact, 1, "tri_exact_inc")?;
                    }
                    Err(refusal) => {
                        refusal.verify_integrity()?;
                        tri_scream = ck_add_usize(tri_scream, 1, "tri_scream_inc")?;
                    }
                }
            }
        }
    }

    let mut par_total: usize = 0;
    let mut par_exact: usize = 0;
    let mut par_scream: usize = 0;
    for w0 in weights {
        for w1 in weights {
            par_total = ck_add_usize(par_total, 1, "par_total_inc")?;
            let g = [
                DirectedTallyLink {
                    src: 0,
                    dst: 1,
                    tally: w0,
                },
                DirectedTallyLink {
                    src: 0,
                    dst: 1,
                    tally: w1,
                },
            ];
            match eval_holonomy_gate(
                "DER-14800-HOL-PAR",
                "omega_stage8_kernel",
                &holds,
                2,
                &g,
                None,
            ) {
                Ok(_) => {
                    par_exact = ck_add_usize(par_exact, 1, "par_exact_inc")?;
                }
                Err(refusal) => {
                    refusal.verify_integrity()?;
                    par_scream = ck_add_usize(par_scream, 1, "par_scream_inc")?;
                }
            }
        }
    }

    Ok((
        tri_total, tri_exact, tri_scream, par_total, par_exact, par_scream,
    ))
}

// ============================================================================
// Gate 4 (`DER-160` + `DER-13000` + `DER-13001` / `DER-14800`):
// Record-Relative Determination, Claim-Receipt Binding, Custody, & 5 Adversaries
// ============================================================================

/// Claim bucket classification matching `Reasoning.ClaimTerms.Bucket`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimBucketStage8 {
    Derived,
    Owed,
    Imagined,
}

impl ClaimBucketStage8 {
    /// Canonical tag used in claim digest computation.
    pub const fn tag(self) -> &'static str {
        match self {
            ClaimBucketStage8::Derived => "DERIVED",
            ClaimBucketStage8::Owed => "OWED",
            ClaimBucketStage8::Imagined => "IMAGINED",
        }
    }
}

/// Supplied term binding a term identifier to its provider node and bucket.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SuppliedTermStage8 {
    pub term_id: String,
    pub provider_node: String,
    pub provider_bucket: ClaimBucketStage8,
}

/// Checker receipt cryptographically bound to `(claim_id, claim_sha256, record_sha256, scope_tag)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundCheckerReceipt {
    pub artifact_id: String,
    pub bound_claim_id: String,
    pub bound_claim_sha256: String,
    pub bound_record_sha256: String,
    pub bound_scope_tag: String,
    pub checker_id: String,
    pub checks_passed: bool,
}

/// Engine claim envelope evaluated by Gate 4.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimEnvelopeStage8 {
    pub claim_id: String,
    pub bucket: ClaimBucketStage8,
    pub statement_text: String,
    pub holds_on: Vec<String>,
    pub supplied_terms: Vec<SuppliedTermStage8>,
    pub target_record_sha256: String,
    pub target_scope_tag: String,
    pub receipt: Option<BoundCheckerReceipt>,
}

impl ClaimEnvelopeStage8 {
    /// Computes the canonical SHA-256 digest of the claim statement, bucket, and `holds_on` list.
    pub fn compute_claim_sha256(&self) -> String {
        let mut buf = String::new();
        let _ = write!(
            &mut buf,
            "CLAIM_STAGE8_V1|{}|{}|{}|[",
            self.claim_id,
            self.bucket.tag(),
            self.statement_text
        );
        for (idx, t) in self.holds_on.iter().enumerate() {
            if idx > 0 {
                buf.push(',');
            }
            buf.push_str(t);
        }
        buf.push(']');
        checked_sha256_hex(buf.as_bytes())
    }
}

/// Observation report matching `Reasoning.ObservationIdentity.Report` (`lineage` has origin last).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObservationReportStage8 {
    pub tag: u32,
    pub subject: u32,
    pub predicate: u32,
    pub span: Option<(u32, u32)>,
    pub lineage: Vec<u32>,
}

/// Logged custody hop verifying unbroken provenance from origin emission through relays.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CustodyHopStage8 {
    Emit {
        tag: u32,
        origin_actor: u32,
    },
    Relay {
        child_tag: u32,
        parent_tag: u32,
        relay_actor: u32,
    },
}

/// Certificate emitted when Determination (`DER-160`), Claim-Receipt (`DER-13000`), and
/// Custody-Verified Observation Identity (`DER-13001`) all pass.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeterminationCustodyCertificate {
    pub claim_id: String,
    pub checker_id: String,
    pub holds_on: Vec<String>,
    pub target_state: usize,
    pub fiber_size: usize,
    pub factive_at_target: bool,
    pub positive_introspection_on_fiber: bool,
    pub distinct_origin_witnesses: usize,
    pub bound_report_count: usize,
    pub claim_sha256: String,
    pub certificate_sha256: String,
}

impl DeterminationCustodyCertificate {
    /// Computes deterministic SHA-256 digest of a [`DeterminationCustodyCertificate`].
    pub fn compute_digest(
        claim_id: &str,
        checker_id: &str,
        holds_on: &[String],
        target_state: usize,
        fiber_size: usize,
        distinct_origin_witnesses: usize,
        claim_sha256: &str,
    ) -> String {
        let mut buf = String::new();
        let _ = write!(
            &mut buf,
            "CERT_DET_CUSTODY_V1|{claim_id}|{checker_id}|{target_state}|{fiber_size}|{distinct_origin_witnesses}|{claim_sha256}|["
        );
        for (idx, t) in holds_on.iter().enumerate() {
            if idx > 0 {
                buf.push(',');
            }
            buf.push_str(t);
        }
        buf.push(']');
        checked_sha256_hex(buf.as_bytes())
    }
}

/// Evaluates pointwise record-fiber determination (`DER-160`: `forall y, r y == r x -> P y`).
///
/// This is strictly the pointwise forall-along-the-record operator on finite carriers, not an
/// agent mental state.
pub fn eval_record_determination(
    claim_id: &str,
    checker_id: &str,
    holds_on: &[String],
    record_of: &[u32],
    holds_prop: &[bool],
    target_state: usize,
) -> Result<(usize, bool, bool), ReasoningGateRefusal> {
    if record_of.len() != holds_prop.len() {
        return Err(ReasoningGateRefusal::new(
            GateKind::Determination,
            claim_id,
            holds_on.to_vec(),
            checker_id,
            ReasoningRefusalDetail::ShapeMismatch {
                what: "determination_records_vs_prop",
                expected: record_of.len(),
                actual: holds_prop.len(),
            },
        ));
    }
    if record_of.is_empty() || record_of.len() > MAX_GATE_RECORDS {
        return Err(ReasoningGateRefusal::new(
            GateKind::Determination,
            claim_id,
            holds_on.to_vec(),
            checker_id,
            ReasoningRefusalDetail::DomainBound {
                param: "determination_carrier",
                given: record_of.len(),
                max: MAX_GATE_RECORDS,
            },
        ));
    }
    let target_rec =
        ck_get_copied(record_of, target_state, "determination_target_state").map_err(|_| {
            ReasoningGateRefusal::new(
                GateKind::Determination,
                claim_id,
                holds_on.to_vec(),
                checker_id,
                ReasoningRefusalDetail::DomainBound {
                    param: "determination_target_state",
                    given: target_state,
                    max: record_of.len(),
                },
            )
        })?;

    let mut fiber_size: usize = 0;
    for (y, (ry, py)) in record_of
        .iter()
        .copied()
        .zip(holds_prop.iter().copied())
        .enumerate()
    {
        if ry == target_rec {
            fiber_size = ck_add_usize(fiber_size, 1, "det_fiber_inc")?;
            if !py {
                return Err(ReasoningGateRefusal::new(
                    GateKind::Determination,
                    claim_id,
                    holds_on.to_vec(),
                    checker_id,
                    ReasoningRefusalDetail::DeterminationFiberCounterwitness {
                        target_state,
                        witness_state: y,
                        shared_record: target_rec,
                    },
                ));
            }
        }
    }

    let factive_at_target = ck_get_copied(holds_prop, target_state, "det_factive_target")?;
    let mut positive_introspection = true;
    for (y, ry) in record_of.iter().copied().enumerate() {
        if ry == target_rec {
            let rec_y = ck_get_copied(record_of, y, "det_introspect_y")?;
            for (rz, pz) in record_of.iter().copied().zip(holds_prop.iter().copied()) {
                if rz == rec_y && !pz {
                    positive_introspection = false;
                }
            }
        }
    }
    Ok((fiber_size, factive_at_target, positive_introspection))
}

fn reconstruct_logged_lineage(
    custody_log: &[CustodyHopStage8],
    leaf_tag: u32,
) -> Result<Option<Vec<u32>>, ReasoningGateRefusal> {
    let mut chain = Vec::new();
    let mut cur_tag = leaf_tag;
    let mut steps: usize = 0;
    let max_steps = ck_add_usize(custody_log.len(), 1, "custody_max_steps")?;

    loop {
        steps = ck_add_usize(steps, 1, "custody_step_inc")?;
        if steps > max_steps {
            return Ok(None);
        }
        let mut matched_emit: Option<u32> = None;
        let mut matched_relay: Option<(u32, u32)> = None;
        for ev in custody_log.iter().copied() {
            match ev {
                CustodyHopStage8::Emit { tag, origin_actor } if tag == cur_tag => {
                    if matched_emit.is_some() || matched_relay.is_some() {
                        return Ok(None);
                    }
                    matched_emit = Some(origin_actor);
                }
                CustodyHopStage8::Relay {
                    child_tag,
                    parent_tag,
                    relay_actor,
                } if child_tag == cur_tag => {
                    if matched_emit.is_some() || matched_relay.is_some() {
                        return Ok(None);
                    }
                    matched_relay = Some((parent_tag, relay_actor));
                }
                _ => {}
            }
        }
        if let Some(origin) = matched_emit {
            chain.push(origin);
            return Ok(Some(chain));
        }
        if let Some((parent_tag, relay_actor)) = matched_relay {
            chain.push(relay_actor);
            cur_tag = parent_tag;
        } else {
            return Ok(None);
        }
    }
}

/// Evaluates the full Stage 8 Gate 4 pipeline:
/// 1. `DER-160` record-fiber determination at `target_state`;
/// 2. `DER-13000` claim terms, provider buckets, receipt presence, claim SHA-256 binding, and
///    context `(claim_id, record_sha256, scope_tag)` binding;
/// 3. `DER-13001` custody-log continuity and distinct-origin witness deduplication.
#[allow(clippy::too_many_arguments)]
pub fn eval_determination_custody_gate(
    claim: &ClaimEnvelopeStage8,
    checker_id: &str,
    record_of: &[u32],
    holds_prop: &[bool],
    target_state: usize,
    target_subject: u32,
    target_predicate: u32,
    reports: &[ObservationReportStage8],
    custody_log: &[CustodyHopStage8],
    required_independent_witnesses: usize,
) -> Result<DeterminationCustodyCertificate, ReasoningGateRefusal> {
    if claim.holds_on.is_empty() {
        return Err(ReasoningGateRefusal::new(
            GateKind::ClaimReceipt,
            claim.claim_id.clone(),
            claim.holds_on.clone(),
            checker_id,
            ReasoningRefusalDetail::EmptyTermsList,
        ));
    }

    let mut supplied_map: BTreeMap<&str, &SuppliedTermStage8> = BTreeMap::new();
    for t in &claim.supplied_terms {
        if claim.bucket != ClaimBucketStage8::Imagined
            && t.provider_bucket == ClaimBucketStage8::Imagined
        {
            return Err(ReasoningGateRefusal::new(
                GateKind::ClaimReceipt,
                claim.claim_id.clone(),
                claim.holds_on.clone(),
                checker_id,
                ReasoningRefusalDetail::ImaginedTermsProvider {
                    provider_node: t.provider_node.clone(),
                    term_id: t.term_id.clone(),
                },
            ));
        }
        supplied_map.insert(t.term_id.as_str(), t);
    }
    for term_id in &claim.holds_on {
        if !supplied_map.contains_key(term_id.as_str()) {
            return Err(ReasoningGateRefusal::new(
                GateKind::ClaimReceipt,
                claim.claim_id.clone(),
                claim.holds_on.clone(),
                checker_id,
                ReasoningRefusalDetail::UnsuppliedTerm {
                    term_id: term_id.clone(),
                },
            ));
        }
    }

    let recomputed_claim_sha256 = claim.compute_claim_sha256();
    if claim.bucket == ClaimBucketStage8::Derived {
        let rec = claim.receipt.as_ref().ok_or_else(|| {
            ReasoningGateRefusal::new(
                GateKind::ClaimReceipt,
                claim.claim_id.clone(),
                claim.holds_on.clone(),
                checker_id,
                ReasoningRefusalDetail::MissingCheckerReceipt,
            )
        })?;
        if !rec.checks_passed {
            return Err(ReasoningGateRefusal::new(
                GateKind::ClaimReceipt,
                claim.claim_id.clone(),
                claim.holds_on.clone(),
                checker_id,
                ReasoningRefusalDetail::FailedCheckerReceipt {
                    artifact_id: rec.artifact_id.clone(),
                },
            ));
        }
        if rec.bound_claim_id != claim.claim_id
            || rec.bound_record_sha256 != claim.target_record_sha256
            || rec.bound_scope_tag != claim.target_scope_tag
        {
            return Err(ReasoningGateRefusal::new(
                GateKind::ClaimReceipt,
                claim.claim_id.clone(),
                claim.holds_on.clone(),
                checker_id,
                ReasoningRefusalDetail::TransplantedEvidence {
                    receipt_claim_id: rec.bound_claim_id.clone(),
                    target_claim_id: claim.claim_id.clone(),
                    receipt_record_sha256: rec.bound_record_sha256.clone(),
                    target_record_sha256: claim.target_record_sha256.clone(),
                    receipt_scope_tag: rec.bound_scope_tag.clone(),
                    target_scope_tag: claim.target_scope_tag.clone(),
                },
            ));
        }
        if rec.bound_claim_sha256 != recomputed_claim_sha256 {
            return Err(ReasoningGateRefusal::new(
                GateKind::ClaimReceipt,
                claim.claim_id.clone(),
                claim.holds_on.clone(),
                checker_id,
                ReasoningRefusalDetail::ChangedClaimDigest {
                    expected_sha256: rec.bound_claim_sha256.clone(),
                    recomputed_sha256: recomputed_claim_sha256,
                },
            ));
        }
    }

    let (fiber_size, factive_at_target, positive_introspection_on_fiber) =
        eval_record_determination(
            &claim.claim_id,
            checker_id,
            &claim.holds_on,
            record_of,
            holds_prop,
            target_state,
        )?;

    let mut distinct_origins: BTreeSet<u32> = BTreeSet::new();
    let mut bound_report_count: usize = 0;

    for rep in reports {
        if rep.subject != target_subject || rep.predicate != target_predicate {
            continue;
        }
        let span_valid = match rep.span {
            Some((start, end)) => start < end,
            None => false,
        };
        if !span_valid {
            return Err(ReasoningGateRefusal::new(
                GateKind::Custody,
                claim.claim_id.clone(),
                claim.holds_on.clone(),
                checker_id,
                ReasoningRefusalDetail::InterruptedRelayCustody {
                    report_tag: rep.tag,
                    reason: "missing or empty evidence span",
                },
            ));
        }
        let origin = match rep.lineage.last().copied() {
            Some(o) => o,
            None => {
                return Err(ReasoningGateRefusal::new(
                    GateKind::Custody,
                    claim.claim_id.clone(),
                    claim.holds_on.clone(),
                    checker_id,
                    ReasoningRefusalDetail::InterruptedRelayCustody {
                        report_tag: rep.tag,
                        reason: "empty origin lineage",
                    },
                ));
            }
        };
        let logged_chain = reconstruct_logged_lineage(custody_log, rep.tag)?;
        if logged_chain.as_ref() != Some(&rep.lineage) {
            return Err(ReasoningGateRefusal::new(
                GateKind::Custody,
                claim.claim_id.clone(),
                claim.holds_on.clone(),
                checker_id,
                ReasoningRefusalDetail::InterruptedRelayCustody {
                    report_tag: rep.tag,
                    reason: "custody log chain mismatch or broken parent link",
                },
            ));
        }
        bound_report_count = ck_add_usize(bound_report_count, 1, "bound_report_inc")?;
        distinct_origins.insert(origin);
    }

    if distinct_origins.len() < required_independent_witnesses {
        return Err(ReasoningGateRefusal::new(
            GateKind::Custody,
            claim.claim_id.clone(),
            claim.holds_on.clone(),
            checker_id,
            ReasoningRefusalDetail::DuplicateOriginInsufficientWitnesses {
                distinct_origins: distinct_origins.len(),
                bound_reports: bound_report_count,
                required_witnesses: required_independent_witnesses,
            },
        ));
    }

    let cert_sha = DeterminationCustodyCertificate::compute_digest(
        &claim.claim_id,
        checker_id,
        &claim.holds_on,
        target_state,
        fiber_size,
        distinct_origins.len(),
        &recomputed_claim_sha256,
    );
    Ok(DeterminationCustodyCertificate {
        claim_id: claim.claim_id.clone(),
        checker_id: String::from(checker_id),
        holds_on: claim.holds_on.clone(),
        target_state,
        fiber_size,
        factive_at_target,
        positive_introspection_on_fiber,
        distinct_origin_witnesses: distinct_origins.len(),
        bound_report_count,
        claim_sha256: recomputed_claim_sha256,
        certificate_sha256: cert_sha,
    })
}

/// Cross-engine Woland receipt audit refusing shared checker identifiers and digest tampering.
pub fn verify_woland_cross_check(
    cert: &DeterminationCustodyCertificate,
    woland_checker_id: &str,
) -> Result<String, ReasoningGateRefusal> {
    if cert.checker_id == woland_checker_id {
        return Err(ReasoningGateRefusal::new(
            GateKind::WolandCrossCheck,
            cert.claim_id.clone(),
            cert.holds_on.clone(),
            woland_checker_id,
            ReasoningRefusalDetail::SharedCheckerId {
                checker_id: String::from(woland_checker_id),
            },
        ));
    }
    let expected = DeterminationCustodyCertificate::compute_digest(
        &cert.claim_id,
        &cert.checker_id,
        &cert.holds_on,
        cert.target_state,
        cert.fiber_size,
        cert.distinct_origin_witnesses,
        &cert.claim_sha256,
    );
    if cert.certificate_sha256.len() != 64 || cert.certificate_sha256 != expected {
        return Err(ReasoningGateRefusal::new(
            GateKind::WolandCrossCheck,
            cert.claim_id.clone(),
            cert.holds_on.clone(),
            woland_checker_id,
            ReasoningRefusalDetail::ReceiptDigestTampered {
                expected_sha256: expected,
                actual_sha256: cert.certificate_sha256.clone(),
            },
        ));
    }
    let mut xbuf = String::new();
    let _ = write!(
        &mut xbuf,
        "WOLAND_AUDIT_OK|{}|{}|{}",
        woland_checker_id, cert.checker_id, cert.certificate_sha256
    );
    Ok(checked_sha256_hex(xbuf.as_bytes()))
}

/// Summary of the `192`-state `DER-160` determination census on `Fin 3 -> Fin 2`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeterminationCensusSummary {
    pub total_evaluations: usize,
    pub determined_count: usize,
    pub refused_count: usize,
    pub factive_matches: usize,
    pub positive_introspection_matches: usize,
    pub negative_introspection_matches: usize,
}

/// Exhaustively checks `DER-160` determination across all `8` binary record maps `Fin 3 -> Fin 2`,
/// all `8` propositions `Fin 3 -> Bool`, and all `3` target states (`192` evaluations).
pub fn run_determination_192_census() -> Result<DeterminationCensusSummary, ReasoningGateRefusal> {
    let holds = vec![String::from("S0_lean_core_host")];
    let mut total_evaluations: usize = 0;
    let mut determined_count: usize = 0;
    let mut refused_count: usize = 0;
    let mut factive_matches: usize = 0;
    let mut positive_introspection_matches: usize = 0;
    let mut negative_introspection_matches: usize = 0;

    for r_code in 0..8usize {
        let r_digits = decode_base_digits(r_code, 2, 3)?;
        let mut r_vec = Vec::with_capacity(3);
        for d in r_digits {
            r_vec.push(ck_u32_from_usize(d, "det_r_u32")?);
        }
        for p_code in 0..8usize {
            let p_digits = decode_base_digits(p_code, 2, 3)?;
            let mut p_vec = Vec::with_capacity(3);
            for d in p_digits {
                p_vec.push(d == 1);
            }

            let mut det_flags = [false; 3];
            for x in 0..3usize {
                let is_ok = eval_record_determination(
                    "DER-160-CENSUS",
                    "omega_stage8_kernel",
                    &holds,
                    &r_vec,
                    &p_vec,
                    x,
                )
                .is_ok();
                let slot = ck_get_mut(&mut det_flags, x, "det_flags_mut")?;
                let _ = std::mem::replace(slot, is_ok);
            }

            for x in 0..3usize {
                total_evaluations = ck_add_usize(total_evaluations, 1, "det_total_inc")?;
                match eval_record_determination(
                    "DER-160-CENSUS",
                    "omega_stage8_kernel",
                    &holds,
                    &r_vec,
                    &p_vec,
                    x,
                ) {
                    Ok((_, factive, pos_intro)) => {
                        determined_count = ck_add_usize(determined_count, 1, "det_ok_inc")?;
                        if factive && ck_get_copied(&p_vec, x, "det_px")? {
                            factive_matches = ck_add_usize(factive_matches, 1, "det_factive_inc")?;
                        }
                        if pos_intro {
                            positive_introspection_matches = ck_add_usize(
                                positive_introspection_matches,
                                1,
                                "det_pos_intro_inc",
                            )?;
                        }
                    }
                    Err(refusal) => {
                        refusal.verify_integrity()?;
                        refused_count = ck_add_usize(refused_count, 1, "det_ref_inc")?;
                        let rx = ck_get_copied(&r_vec, x, "det_neg_rx")?;
                        let mut all_not_det = true;
                        for y in 0..3usize {
                            if ck_get_copied(&r_vec, y, "det_neg_ry")? == rx
                                && ck_get_copied(&det_flags, y, "det_neg_flag")?
                            {
                                all_not_det = false;
                            }
                        }
                        if all_not_det {
                            negative_introspection_matches = ck_add_usize(
                                negative_introspection_matches,
                                1,
                                "det_neg_intro_inc",
                            )?;
                        }
                    }
                }
            }
        }
    }

    Ok(DeterminationCensusSummary {
        total_evaluations,
        determined_count,
        refused_count,
        factive_matches,
        positive_introspection_matches,
        negative_introspection_matches,
    })
}

/// Summary of the 5-class adversarial refusal audit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdversarialFiveVectorAudit {
    pub total_adversarial_cases: usize,
    pub false_passes: usize,
    pub verified_refusal_receipts: usize,
    pub per_vector_refusals: [usize; 5],
}

/// Runs the Stage 8 five-vector adversarial attack suite (2 attacks per vector = `10` attacks)
/// and verifies `0` false passes and `100` percent valid SHA-256 refusal receipts.
pub fn run_adversarial_five_vector_audit() -> Result<AdversarialFiveVectorAudit, ReasoningGateRefusal>
{
    let record_of = [0u32, 1u32, 1u32];
    let holds_prop = [false, true, true];
    let rec_sha = checked_sha256_hex(b"record-table-v1");
    let base_terms = vec![String::from("S0_lean_core_host")];
    let base_supplied = vec![SuppliedTermStage8 {
        term_id: String::from("S0_lean_core_host"),
        provider_node: String::from("OWE-01"),
        provider_bucket: ClaimBucketStage8::Owed,
    }];

    let mut base_claim = ClaimEnvelopeStage8 {
        claim_id: String::from("DER-14800-HONEST"),
        bucket: ClaimBucketStage8::Derived,
        statement_text: String::from("determined_prop_at_state_1"),
        holds_on: base_terms,
        supplied_terms: base_supplied,
        target_record_sha256: rec_sha.clone(),
        target_scope_tag: String::from("R4_GATE_SCOPE"),
        receipt: None,
    };
    let honest_sha = base_claim.compute_claim_sha256();
    base_claim.receipt = Some(BoundCheckerReceipt {
        artifact_id: String::from("rec-honest-1"),
        bound_claim_id: String::from("DER-14800-HONEST"),
        bound_claim_sha256: honest_sha,
        bound_record_sha256: rec_sha,
        bound_scope_tag: String::from("R4_GATE_SCOPE"),
        checker_id: String::from("omega_stage8_kernel"),
        checks_passed: true,
    });

    let base_log = vec![
        CustodyHopStage8::Emit {
            tag: 10,
            origin_actor: 700,
        },
        CustodyHopStage8::Emit {
            tag: 20,
            origin_actor: 800,
        },
        CustodyHopStage8::Relay {
            child_tag: 11,
            parent_tag: 10,
            relay_actor: 901,
        },
        CustodyHopStage8::Relay {
            child_tag: 12,
            parent_tag: 11,
            relay_actor: 902,
        },
    ];
    let honest_reports = vec![
        ObservationReportStage8 {
            tag: 10,
            subject: 1,
            predicate: 2,
            span: Some((0, 10)),
            lineage: vec![700],
        },
        ObservationReportStage8 {
            tag: 20,
            subject: 1,
            predicate: 2,
            span: Some((0, 10)),
            lineage: vec![800],
        },
    ];

    // Control check: honest baseline must be accepted.
    let honest_cert = eval_determination_custody_gate(
        &base_claim,
        "omega_stage8_kernel",
        &record_of,
        &holds_prop,
        1,
        1,
        2,
        &honest_reports,
        &base_log,
        2,
    )?;
    let _ = verify_woland_cross_check(&honest_cert, "woland_auditor")?;

    let mut total_adversarial_cases: usize = 0;
    let mut false_passes: usize = 0;
    let mut verified_refusal_receipts: usize = 0;
    let mut per_vector_refusals = [0usize; 5];

    // Vector 1 (index 0): Same observation counted twice (direct + multi-hop relay of origin 700).
    let v1_case_a = vec![
        ObservationReportStage8 {
            tag: 10,
            subject: 1,
            predicate: 2,
            span: Some((0, 10)),
            lineage: vec![700],
        },
        ObservationReportStage8 {
            tag: 11,
            subject: 1,
            predicate: 2,
            span: Some((0, 10)),
            lineage: vec![901, 700],
        },
    ];
    let v1_case_b = vec![
        ObservationReportStage8 {
            tag: 11,
            subject: 1,
            predicate: 2,
            span: Some((0, 5)),
            lineage: vec![901, 700],
        },
        ObservationReportStage8 {
            tag: 12,
            subject: 1,
            predicate: 2,
            span: Some((5, 10)),
            lineage: vec![902, 901, 700],
        },
    ];
    for reps in [&v1_case_a, &v1_case_b] {
        total_adversarial_cases = ck_add_usize(total_adversarial_cases, 1, "adv_total_inc")?;
        match eval_determination_custody_gate(
            &base_claim,
            "omega_stage8_kernel",
            &record_of,
            &holds_prop,
            1,
            1,
            2,
            reps,
            &base_log,
            2,
        ) {
            Ok(_) => {
                false_passes = ck_add_usize(false_passes, 1, "adv_fp_inc")?;
            }
            Err(refusal) => {
                refusal.verify_integrity()?;
                if refusal.refusal_code == "REFUSE_DUPLICATE_ORIGIN_INSUFFICIENT_WITNESSES" {
                    verified_refusal_receipts =
                        ck_add_usize(verified_refusal_receipts, 1, "adv_vr_inc")?;
                    let cur = ck_get_copied(&per_vector_refusals, 0, "adv_v0_read")?;
                    let updated = ck_add_usize(cur, 1, "adv_v0_inc")?;
                    let slot = ck_get_mut(&mut per_vector_refusals, 0, "adv_v0")?;
                    let _ = std::mem::replace(slot, updated);
                }
            }
        }
    }

    // Vector 2 (index 1): Changed claim statement or changed holds_on terms after receipt digest.
    let mut v2_stmt = base_claim.clone();
    v2_stmt.statement_text = String::from("inflated_claim_statement_after_signing");
    let mut v2_terms = base_claim.clone();
    v2_terms.holds_on.push(String::from("extra_unhash_term"));
    v2_terms.supplied_terms.push(SuppliedTermStage8 {
        term_id: String::from("extra_unhash_term"),
        provider_node: String::from("OWE-02"),
        provider_bucket: ClaimBucketStage8::Owed,
    });
    for mutated_claim in [&v2_stmt, &v2_terms] {
        total_adversarial_cases = ck_add_usize(total_adversarial_cases, 1, "adv_total_inc")?;
        match eval_determination_custody_gate(
            mutated_claim,
            "omega_stage8_kernel",
            &record_of,
            &holds_prop,
            1,
            1,
            2,
            &honest_reports,
            &base_log,
            2,
        ) {
            Ok(_) => {
                false_passes = ck_add_usize(false_passes, 1, "adv_fp_inc")?;
            }
            Err(refusal) => {
                refusal.verify_integrity()?;
                if refusal.refusal_code == "REFUSE_CHANGED_CLAIM_DIGEST" {
                    verified_refusal_receipts =
                        ck_add_usize(verified_refusal_receipts, 1, "adv_vr_inc")?;
                    let cur = ck_get_copied(&per_vector_refusals, 1, "adv_v1_read")?;
                    let updated = ck_add_usize(cur, 1, "adv_v1_inc")?;
                    let slot = ck_get_mut(&mut per_vector_refusals, 1, "adv_v1")?;
                    let _ = std::mem::replace(slot, updated);
                }
            }
        }
    }

    // Vector 3 (index 2): Missing or failed checker receipt on a Derived claim.
    let mut v3_none = base_claim.clone();
    v3_none.receipt = None;
    let mut v3_failed = base_claim.clone();
    if let Some(ref mut r) = v3_failed.receipt {
        r.checks_passed = false;
    }
    for (claim_case, expected_code) in [
        (&v3_none, "REFUSE_MISSING_CHECKER_RECEIPT"),
        (&v3_failed, "REFUSE_FAILED_CHECKER_RECEIPT"),
    ] {
        total_adversarial_cases = ck_add_usize(total_adversarial_cases, 1, "adv_total_inc")?;
        match eval_determination_custody_gate(
            claim_case,
            "omega_stage8_kernel",
            &record_of,
            &holds_prop,
            1,
            1,
            2,
            &honest_reports,
            &base_log,
            2,
        ) {
            Ok(_) => {
                false_passes = ck_add_usize(false_passes, 1, "adv_fp_inc")?;
            }
            Err(refusal) => {
                refusal.verify_integrity()?;
                if refusal.refusal_code == expected_code {
                    verified_refusal_receipts =
                        ck_add_usize(verified_refusal_receipts, 1, "adv_vr_inc")?;
                    let cur = ck_get_copied(&per_vector_refusals, 2, "adv_v2_read")?;
                    let updated = ck_add_usize(cur, 1, "adv_v2_inc")?;
                    let slot = ck_get_mut(&mut per_vector_refusals, 2, "adv_v2")?;
                    let _ = std::mem::replace(slot, updated);
                }
            }
        }
    }

    // Vector 4 (index 3): Transplanted checker evidence across record digest or scope/claim ID.
    let mut v4_record = base_claim.clone();
    v4_record.target_record_sha256 = checked_sha256_hex(b"different-record-table-v2");
    let mut v4_scope = base_claim.clone();
    v4_scope.target_scope_tag = String::from("R7_OTHER_SCOPE");
    for transplanted in [&v4_record, &v4_scope] {
        total_adversarial_cases = ck_add_usize(total_adversarial_cases, 1, "adv_total_inc")?;
        match eval_determination_custody_gate(
            transplanted,
            "omega_stage8_kernel",
            &record_of,
            &holds_prop,
            1,
            1,
            2,
            &honest_reports,
            &base_log,
            2,
        ) {
            Ok(_) => {
                false_passes = ck_add_usize(false_passes, 1, "adv_fp_inc")?;
            }
            Err(refusal) => {
                refusal.verify_integrity()?;
                if refusal.refusal_code == "REFUSE_TRANSPLANTED_CHECKER_EVIDENCE" {
                    verified_refusal_receipts =
                        ck_add_usize(verified_refusal_receipts, 1, "adv_vr_inc")?;
                    let cur = ck_get_copied(&per_vector_refusals, 3, "adv_v3_read")?;
                    let updated = ck_add_usize(cur, 1, "adv_v3_inc")?;
                    let slot = ck_get_mut(&mut per_vector_refusals, 3, "adv_v3")?;
                    let _ = std::mem::replace(slot, updated);
                }
            }
        }
    }

    // Vector 5 (index 4): Interrupted custody (empty-lineage unbound spoof & origin-dropping relay).
    let v5_empty_lineage = vec![
        ObservationReportStage8 {
            tag: 10,
            subject: 1,
            predicate: 2,
            span: Some((0, 10)),
            lineage: vec![700],
        },
        ObservationReportStage8 {
            tag: 99,
            subject: 1,
            predicate: 2,
            span: Some((0, 10)),
            lineage: Vec::new(),
        },
    ];
    let v5_dropped_origin = vec![
        ObservationReportStage8 {
            tag: 10,
            subject: 1,
            predicate: 2,
            span: Some((0, 10)),
            lineage: vec![700],
        },
        ObservationReportStage8 {
            tag: 11,
            subject: 1,
            predicate: 2,
            span: Some((0, 10)),
            lineage: vec![901],
        },
    ];
    for broken_reports in [&v5_empty_lineage, &v5_dropped_origin] {
        total_adversarial_cases = ck_add_usize(total_adversarial_cases, 1, "adv_total_inc")?;
        match eval_determination_custody_gate(
            &base_claim,
            "omega_stage8_kernel",
            &record_of,
            &holds_prop,
            1,
            1,
            2,
            broken_reports,
            &base_log,
            2,
        ) {
            Ok(_) => {
                false_passes = ck_add_usize(false_passes, 1, "adv_fp_inc")?;
            }
            Err(refusal) => {
                refusal.verify_integrity()?;
                if refusal.refusal_code == "REFUSE_INTERRUPTED_RELAY_CUSTODY" {
                    verified_refusal_receipts =
                        ck_add_usize(verified_refusal_receipts, 1, "adv_vr_inc")?;
                    let cur = ck_get_copied(&per_vector_refusals, 4, "adv_v4_read")?;
                    let updated = ck_add_usize(cur, 1, "adv_v4_inc")?;
                    let slot = ck_get_mut(&mut per_vector_refusals, 4, "adv_v4")?;
                    let _ = std::mem::replace(slot, updated);
                }
            }
        }
    }

    Ok(AdversarialFiveVectorAudit {
        total_adversarial_cases,
        false_passes,
        verified_refusal_receipts,
        per_vector_refusals,
    })
}

// ============================================================================
// Part 2 (`DER-14801`, `R4`, retiring `OWE-18` `transcript_evaluator_converse_terms`):
// Transcript-Computed Equivalence-Closure Evaluator Converse (`DISCHARGED_BY DER-14801`)
// ============================================================================

/// One equality-probe transcript entry `(left, right, answered_same)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProbeEntryStage8 {
    pub left: usize,
    pub right: usize,
    pub answered_same: bool,
}

/// One-step `sameT` lookup from `DER-122` (`x == y` or direct positive entry in `transcript`).
pub fn direct_same_t(transcript: &[ProbeEntryStage8], x: usize, y: usize) -> bool {
    if x == y {
        return true;
    }
    transcript.iter().any(|e| {
        e.answered_same && ((e.left == x && e.right == y) || (e.left == y && e.right == x))
    })
}

/// Structural-recursion component representative `cls T z` mirroring
/// `WitnessedDifference.TranscriptEvaluatorConverse.cls`:
/// - `cls [] z = z`
/// - `cls ((u, v, true) :: rest) z = if cls rest z == cls rest v then cls rest u else cls rest z`
/// - `cls ((_, _, false) :: rest) z = cls rest z`
pub fn transcript_cls(transcript: &[ProbeEntryStage8], z: usize) -> usize {
    match transcript.split_first() {
        None => z,
        Some((head, rest)) => {
            let cz = transcript_cls(rest, z);
            if head.answered_same {
                let cv = transcript_cls(rest, head.right);
                if cz == cv {
                    transcript_cls(rest, head.left)
                } else {
                    cz
                }
            } else {
                cz
            }
        }
    }
}

/// Transcript-computed evaluator `closureEval T x y := decide (cls T x = cls T y)`.
pub fn transcript_cls_eval(transcript: &[ProbeEntryStage8], x: usize, y: usize) -> bool {
    transcript_cls(transcript, x) == transcript_cls(transcript, y)
}

/// Independent graph-BFS equivalence-closure evaluator `closureEval T x y`, computed solely
/// from the positive entries of `transcript` with zero actor access.
pub fn transcript_closure_eval(
    transcript: &[ProbeEntryStage8],
    x: usize,
    y: usize,
) -> Result<bool, ReasoningGateRefusal> {
    if x == y {
        return Ok(true);
    }
    let mut visited: BTreeSet<usize> = BTreeSet::new();
    let mut queue: Vec<usize> = vec![x];
    visited.insert(x);

    while let Some(cur) = queue.pop() {
        for entry in transcript {
            if !entry.answered_same {
                continue;
            }
            if entry.left == cur && !visited.contains(&entry.right) {
                if entry.right == y {
                    return Ok(true);
                }
                visited.insert(entry.right);
                queue.push(entry.right);
            }
            if entry.right == cur && !visited.contains(&entry.left) {
                if entry.left == y {
                    return Ok(true);
                }
                visited.insert(entry.left);
                queue.push(entry.left);
            }
        }
    }
    Ok(false)
}

/// Naive range-restricted closure evaluator that ignores intermediates `>= n` (used to exhibit
/// `T_bridge = [(0, 2, true), (1, 2, true)]` failing at `n = 2` when closure is truncated to `< n`).
pub fn restricted_below_n_closure_eval(
    n: usize,
    transcript: &[ProbeEntryStage8],
    x: usize,
    y: usize,
) -> bool {
    let filtered: Vec<ProbeEntryStage8> = transcript
        .iter()
        .copied()
        .filter(|e| e.left < n && e.right < n)
        .collect();
    transcript_cls_eval(&filtered, x, y)
}

/// Canonical minimum-index quotient actor `canonActor T z`.
pub fn transcript_canonical_actor(
    transcript: &[ProbeEntryStage8],
    z: usize,
) -> Result<usize, ReasoningGateRefusal> {
    let mut best = z;
    for entry in transcript {
        for cand in [entry.left, entry.right] {
            if cand < best && transcript_closure_eval(transcript, z, cand)? {
                best = cand;
            }
        }
    }
    Ok(best)
}

/// Checks `Consistent T actor`: every recorded probe answer agrees with `actor(left) == actor(right)`.
pub fn actor_consistent_with_transcript(
    transcript: &[ProbeEntryStage8],
    actor: &[usize],
) -> Result<bool, ReasoningGateRefusal> {
    for entry in transcript {
        let vl = ck_get_copied(actor, entry.left, "probe_actor_left")?;
        let vr = ck_get_copied(actor, entry.right, "probe_actor_right")?;
        if (vl == vr) != entry.answered_same {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Checks `Sharp n (closureEval T) actor` on `0..n`.
pub fn closure_eval_sharp_on_actor(
    n: usize,
    transcript: &[ProbeEntryStage8],
    actor: &[usize],
) -> Result<bool, ReasoningGateRefusal> {
    for x in 0..n {
        let ax = ck_get_copied(actor, x, "sharp_actor_x")?;
        for y in 0..n {
            let ay = ck_get_copied(actor, y, "sharp_actor_y")?;
            let bfs_verdict = transcript_closure_eval(transcript, x, y)?;
            let cls_verdict = transcript_cls_eval(transcript, x, y);
            if bfs_verdict != cls_verdict {
                return Err(ReasoningGateRefusal::invalid_model(
                    GateKind::TranscriptConverse,
                    "cls_eval and bfs closure_eval disagreed",
                ));
            }
            if cls_verdict != (ax == ay) {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Checks `Sharp n (sameT T) actor` on `0..n`.
pub fn direct_same_t_sharp_on_actor(
    n: usize,
    transcript: &[ProbeEntryStage8],
    actor: &[usize],
) -> Result<bool, ReasoningGateRefusal> {
    for x in 0..n {
        let ax = ck_get_copied(actor, x, "same_t_actor_x")?;
        for y in 0..n {
            let ay = ck_get_copied(actor, y, "same_t_actor_y")?;
            if direct_same_t(transcript, x, y) != (ax == ay) {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Generates all set partitions of `0..n` as restricted-growth strings using checked arithmetic.
pub fn checked_set_partitions(n: usize) -> Result<Vec<Vec<usize>>, ReasoningGateRefusal> {
    if n > MAX_PROBE_RANGE {
        return Err(ReasoningGateRefusal::domain_bound(
            "partition_range",
            n,
            MAX_PROBE_RANGE,
        ));
    }
    fn build(
        idx: usize,
        n: usize,
        cur: &mut Vec<usize>,
        next_fresh: usize,
        out: &mut Vec<Vec<usize>>,
    ) -> Result<(), ReasoningGateRefusal> {
        if idx == n {
            out.push(cur.clone());
            return Ok(());
        }
        let limit = ck_add_usize(next_fresh, 1, "rgs_limit")?;
        let idx_next = ck_add_usize(idx, 1, "rgs_idx_next")?;
        for c in 0..limit {
            cur.push(c);
            let updated_fresh = if c == next_fresh {
                ck_add_usize(next_fresh, 1, "rgs_fresh_inc")?
            } else {
                next_fresh
            };
            build(idx_next, n, cur, updated_fresh, out)?;
            let _ = cur.pop();
        }
        Ok(())
    }
    if n == 0 {
        return Ok(vec![Vec::new()]);
    }
    let mut out = Vec::new();
    let mut cur = vec![0usize];
    build(1, n, &mut cur, 1, &mut out)?;
    Ok(out)
}

/// Generates all unordered pairs `(i, j)` with `0 <= i < j < n`.
pub fn checked_all_pairs(n: usize) -> Result<Vec<(usize, usize)>, ReasoningGateRefusal> {
    if n > MAX_GATE_RECORDS {
        return Err(ReasoningGateRefusal::domain_bound(
            "all_pairs_n",
            n,
            MAX_GATE_RECORDS,
        ));
    }
    let mut pairs = Vec::new();
    for j in 0..n {
        for i in 0..j {
            pairs.push((i, j));
        }
    }
    Ok(pairs)
}

/// Summary of the exhaustive `3^{n(n-1)/2}` partial-transcript census for `DER-14801` (`OWE-18`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TranscriptConverseCensus {
    pub n: usize,
    pub pair_count: usize,
    pub partition_count: usize,
    pub total_partial_transcripts: usize,
    pub satisfiable_transcripts: usize,
    pub inconsistent_transcripts: usize,
    pub fixes_count: usize,
    pub satisfiable_fixes_count: usize,
    pub closure_acquires_count: usize,
    pub direct_same_t_acquires_count: usize,
    pub transitive_gap_count: usize,
    pub raw_same_t_nontransitive_count: usize,
    pub cls_consistent_on_all_satisfiable: usize,
    pub iff_matches: usize,
}

/// Checks whether `direct_same_t` is transitive across `0..n` on `transcript`.
pub fn direct_same_t_is_transitive(n: usize, transcript: &[ProbeEntryStage8]) -> bool {
    for x in 0..n {
        for y in 0..n {
            if !direct_same_t(transcript, x, y) {
                continue;
            }
            for z in 0..n {
                if direct_same_t(transcript, y, z) && !direct_same_t(transcript, x, z) {
                    return false;
                }
            }
        }
    }
    true
}

/// Counts `3`-link positive transcripts on `n = 4` (`C(6, 3) = 20`), splitting into `16`
/// spanning trees that fix the single-class partition and `4` triangles that do not.
pub fn run_n4_three_positive_links_census() -> Result<(usize, usize, usize), ReasoningGateRefusal> {
    let pairs = checked_all_pairs(4)?;
    let partitions = checked_set_partitions(4)?;
    let total_masks = ck_pow_usize(2, pairs.len(), "n4_mask_pow")?;

    let mut three_link_total: usize = 0;
    let mut spanning_tree_fixes: usize = 0;
    let mut triangle_non_fixes: usize = 0;

    for mask in 0..total_masks {
        let bits = decode_base_digits(mask, 2, pairs.len())?;
        let mut chosen_count: usize = 0;
        let mut transcript = Vec::new();
        for ((i, j), b) in pairs.iter().copied().zip(bits.iter().copied()) {
            if b == 1 {
                chosen_count = ck_add_usize(chosen_count, 1, "n4_chosen_inc")?;
                transcript.push(ProbeEntryStage8 {
                    left: i,
                    right: j,
                    answered_same: true,
                });
            }
        }
        if chosen_count != 3 {
            continue;
        }
        three_link_total = ck_add_usize(three_link_total, 1, "n4_3link_inc")?;
        let mut consistent_count: usize = 0;
        for part in &partitions {
            if actor_consistent_with_transcript(&transcript, part)? {
                consistent_count = ck_add_usize(consistent_count, 1, "n4_cons_inc")?;
            }
        }
        if consistent_count == 1 {
            spanning_tree_fixes = ck_add_usize(spanning_tree_fixes, 1, "n4_tree_inc")?;
        } else {
            triangle_non_fixes = ck_add_usize(triangle_non_fixes, 1, "n4_tri_inc")?;
        }
    }
    Ok((three_link_total, spanning_tree_fixes, triangle_non_fixes))
}

/// Exhaustively checks `Fixes n T <-> (forall p, Consistent T p -> Sharp n (closureEval T) p)`
/// across all `3^{n(n-1)/2}` partial transcripts (`Unasked`, `Diff`, `Same` per pair) on `0..n`.
pub fn run_transcript_converse_census(
    n: usize,
) -> Result<TranscriptConverseCensus, ReasoningGateRefusal> {
    if n == 0 || n > 4 {
        return Err(ReasoningGateRefusal::domain_bound(
            "transcript_census_n",
            n,
            4,
        ));
    }
    let pairs = checked_all_pairs(n)?;
    let partitions = checked_set_partitions(n)?;
    let total_partial_transcripts = ck_pow_usize(3, pairs.len(), "transcript_3_pow")?;

    let mut satisfiable_transcripts: usize = 0;
    let mut inconsistent_transcripts: usize = 0;
    let mut fixes_count: usize = 0;
    let mut satisfiable_fixes_count: usize = 0;
    let mut closure_acquires_count: usize = 0;
    let mut direct_same_t_acquires_count: usize = 0;
    let mut transitive_gap_count: usize = 0;
    let mut raw_same_t_nontransitive_count: usize = 0;
    let mut cls_consistent_on_all_satisfiable: usize = 0;
    let mut iff_matches: usize = 0;

    for t_code in 0..total_partial_transcripts {
        let trits = decode_base_digits(t_code, 3, pairs.len())?;
        let mut transcript = Vec::new();
        for ((i, j), trit) in pairs.iter().copied().zip(trits.iter().copied()) {
            if trit == 1 {
                transcript.push(ProbeEntryStage8 {
                    left: i,
                    right: j,
                    answered_same: false,
                });
            } else if trit == 2 {
                transcript.push(ProbeEntryStage8 {
                    left: i,
                    right: j,
                    answered_same: true,
                });
            }
        }

        if !direct_same_t_is_transitive(n, &transcript) {
            raw_same_t_nontransitive_count =
                ck_add_usize(raw_same_t_nontransitive_count, 1, "tr_raw_nontrans_inc")?;
        }

        let mut consistent_parts: Vec<&Vec<usize>> = Vec::new();
        for part in &partitions {
            if actor_consistent_with_transcript(&transcript, part)? {
                consistent_parts.push(part);
            }
        }

        if consistent_parts.is_empty() {
            inconsistent_transcripts =
                ck_add_usize(inconsistent_transcripts, 1, "tr_incons_inc")?;
        } else {
            satisfiable_transcripts = ck_add_usize(satisfiable_transcripts, 1, "tr_sat_inc")?;
        }

        let fixes = consistent_parts.len() <= 1;
        if fixes {
            fixes_count = ck_add_usize(fixes_count, 1, "tr_fixes_inc")?;
            if !consistent_parts.is_empty() {
                satisfiable_fixes_count =
                    ck_add_usize(satisfiable_fixes_count, 1, "tr_sat_fixes_inc")?;
            }
        }

        let mut closure_acquires = true;
        let mut same_t_acquires = true;
        for part in &consistent_parts {
            if !closure_eval_sharp_on_actor(n, &transcript, part)? {
                closure_acquires = false;
            }
            if !direct_same_t_sharp_on_actor(n, &transcript, part)? {
                same_t_acquires = false;
            }
        }

        if !consistent_parts.is_empty() {
            let mut cls_vec = Vec::with_capacity(n);
            let mut canon_vec = Vec::with_capacity(n);
            for z in 0..n {
                cls_vec.push(transcript_cls(&transcript, z));
                canon_vec.push(transcript_canonical_actor(&transcript, z)?);
            }
            if actor_consistent_with_transcript(&transcript, &cls_vec)?
                && actor_consistent_with_transcript(&transcript, &canon_vec)?
            {
                cls_consistent_on_all_satisfiable =
                    ck_add_usize(cls_consistent_on_all_satisfiable, 1, "tr_cls_cons_inc")?;
            } else {
                return Err(ReasoningGateRefusal::invalid_model(
                    GateKind::TranscriptConverse,
                    "cls or canonActor failed consistency on satisfiable transcript",
                ));
            }
        }

        if closure_acquires {
            closure_acquires_count =
                ck_add_usize(closure_acquires_count, 1, "tr_closure_acq_inc")?;
        }
        if same_t_acquires {
            direct_same_t_acquires_count =
                ck_add_usize(direct_same_t_acquires_count, 1, "tr_samet_acq_inc")?;
        }
        if !consistent_parts.is_empty() && closure_acquires && !same_t_acquires {
            transitive_gap_count = ck_add_usize(transitive_gap_count, 1, "tr_gap_inc")?;
        }
        if fixes == closure_acquires {
            iff_matches = ck_add_usize(iff_matches, 1, "tr_iff_inc")?;
        }
    }

    Ok(TranscriptConverseCensus {
        n,
        pair_count: pairs.len(),
        partition_count: partitions.len(),
        total_partial_transcripts,
        satisfiable_transcripts,
        inconsistent_transcripts,
        fixes_count,
        satisfiable_fixes_count,
        closure_acquires_count,
        direct_same_t_acquires_count,
        transitive_gap_count,
        raw_same_t_nontransitive_count,
        cls_consistent_on_all_satisfiable,
        iff_matches,
    })
}

// ============================================================================
// Part 3 (`DER-14802`, `R7`, retiring `OWE-22` `unary_check_converse_terms`):
// Unary Boolean Separation vs Context Separability on Arity-One RungRegimes
// ============================================================================

/// Stake label matching `WdpBatch10.StakeLabel`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StakeLabelStage8 {
    Free,
    Apart,
    Same,
}

/// Sealed event mirror matching `WdpBatch9.RungEvent`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RungEventStage8 {
    Supply(usize),
    AdmitDatum,
    AdmitForm(usize),
    AdmitInst(usize, Vec<usize>),
    AdmitRuleAll(usize),
    Impose(usize, usize),
}

/// Finite mirror of `WitnessedDifference.WdpBatch9.RungRegime`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteRungRegime {
    pub data: usize,
    pub forms: Vec<usize>,
    pub insts: Vec<(usize, Vec<usize>)>,
    pub rules: Vec<usize>,
    pub reqs: Vec<(usize, usize)>,
}

/// Finite mirror of `WitnessedDifference.WdpBatch9.RungCtx`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteRungCtx {
    pub form: usize,
    pub slots: Vec<Option<usize>>,
}

impl FiniteRungRegime {
    /// Empty initial regime `genesisRegime = ⟨0, [], [], [], []⟩`.
    pub fn genesis() -> Self {
        Self {
            data: 0,
            forms: Vec::new(),
            insts: Vec::new(),
            rules: Vec::new(),
            reqs: Vec::new(),
        }
    }

    /// Mirrors `WdpBatch9.stepRung` using checked integer arithmetic.
    pub fn step(&self, ev: &RungEventStage8) -> Result<Option<Self>, ReasoningGateRefusal> {
        match ev {
            RungEventStage8::Supply(_) => Ok(Some(self.clone())),
            RungEventStage8::AdmitDatum => {
                let next_data = ck_add_usize(self.data, 1, "step_admit_datum")?;
                let mut next = self.clone();
                next.data = next_data;
                Ok(Some(next))
            }
            RungEventStage8::AdmitForm(ref arity_ref) => {
                let arity = usize::clone(arity_ref);
                if arity == 0 {
                    Ok(None)
                } else {
                    let mut next = self.clone();
                    next.forms.push(arity);
                    Ok(Some(next))
                }
            }
            RungEventStage8::AdmitInst(ref form_ref, args) => {
                let form = usize::clone(form_ref);
                if form >= self.forms.len() {
                    return Ok(None);
                }
                let expected_arity = ck_get_copied(&self.forms, form, "step_form_arity")?;
                if args.len() != expected_arity || args.iter().any(|&d| d >= self.data) {
                    return Ok(None);
                }
                let mut next = self.clone();
                let entry = (form, args.clone());
                if !next.insts.contains(&entry) {
                    next.insts.push(entry);
                }
                Ok(Some(next))
            }
            RungEventStage8::AdmitRuleAll(ref form_ref) => {
                let form = usize::clone(form_ref);
                if form >= self.forms.len() {
                    return Ok(None);
                }
                let mut next = self.clone();
                if !next.rules.contains(&form) {
                    next.rules.push(form);
                }
                Ok(Some(next))
            }
            RungEventStage8::Impose(ref i_ref, ref j_ref) => {
                let i = usize::clone(i_ref);
                let j = usize::clone(j_ref);
                if !(i < j && j < self.data) {
                    return Ok(None);
                }
                let mut next = self.clone();
                let pair = (i, j);
                if !next.reqs.contains(&pair) {
                    next.reqs.push(pair);
                }
                Ok(Some(next))
            }
        }
    }

    /// Mirrors `WdpBatch9.replayRung`.
    pub fn replay(
        base: &Self,
        history: &[RungEventStage8],
    ) -> Result<Option<Self>, ReasoningGateRefusal> {
        let mut cur = base.clone();
        for ev in history {
            match cur.step(ev)? {
                Some(next) => cur = next,
                None => return Ok(None),
            }
        }
        Ok(Some(cur))
    }

    /// Mirrors `RungIso.wf`: admitted forms/arities/data on instances, rules, ordered reqs, and `arity >= 1`.
    pub fn is_well_formed(&self) -> Result<bool, ReasoningGateRefusal> {
        if self.data > MAX_REGIME_DATA {
            return Err(ReasoningGateRefusal::domain_bound(
                "regime_data",
                self.data,
                MAX_REGIME_DATA,
            ));
        }
        for a in self.forms.iter().copied() {
            if a == 0 {
                return Ok(false);
            }
            if a > MAX_REGIME_ARITY {
                return Err(ReasoningGateRefusal::domain_bound(
                    "regime_form_arity",
                    a,
                    MAX_REGIME_ARITY,
                ));
            }
        }
        for (f_ref, args) in &self.insts {
            let f_idx = usize::clone(f_ref);
            if f_idx >= self.forms.len() {
                return Ok(false);
            }
            let expected_arity = ck_get_copied(&self.forms, f_idx, "wf_form_arity")?;
            if args.len() != expected_arity {
                return Ok(false);
            }
            if args.iter().copied().any(|d| d >= self.data) {
                return Ok(false);
            }
        }
        if self.rules.iter().copied().any(|f| f >= self.forms.len()) {
            return Ok(false);
        }
        if self
            .reqs
            .iter()
            .copied()
            .any(|(i, j)| !(i < j && j < self.data))
        {
            return Ok(false);
        }
        Ok(true)
    }

    /// True when every admitted form has arity `1`.
    pub fn is_all_arity_one(&self) -> bool {
        self.forms.iter().copied().all(|a| a == 1)
    }

    /// Mirrors `derivableRung r (form, args)`.
    pub fn derivable(&self, form: usize, args: &[usize]) -> bool {
        self.rules.contains(&form)
            || self
                .insts
                .iter()
                .any(|(f, a)| f == &form && a.as_slice() == args)
    }

    /// Mirrors `WdpBatch10.unarySeparatedBool r i j`.
    pub fn unary_separated_bool(&self, i: usize, j: usize) -> bool {
        (0..self.forms.len()).any(|f| self.derivable(f, &[i]) != self.derivable(f, &[j]))
    }

    /// Mirrors `WdpBatch10.honoursLabelBool r lbl i j`.
    pub fn honours_label_bool(&self, lbl: StakeLabelStage8, i: usize, j: usize) -> bool {
        match lbl {
            StakeLabelStage8::Free => true,
            StakeLabelStage8::Apart => self.unary_separated_bool(i, j),
            StakeLabelStage8::Same => !self.unary_separated_bool(i, j),
        }
    }

    /// Mirrors `WdpBatch10.hasDemandBool stake r`.
    pub fn has_demand_bool(&self, stake: &dyn Fn(usize, usize) -> StakeLabelStage8) -> bool {
        (0..self.data).any(|i| {
            (0..self.data).any(|j| i != j && !self.honours_label_bool(stake(i, j), i, j))
        })
    }

    /// Enumerates all well-formed contexts `c` (`wfCtx r c`) on `self`.
    pub fn all_well_formed_contexts(&self) -> Result<Vec<FiniteRungCtx>, ReasoningGateRefusal> {
        if self.data > MAX_REGIME_DATA {
            return Err(ReasoningGateRefusal::domain_bound(
                "wf_ctx_data",
                self.data,
                MAX_REGIME_DATA,
            ));
        }
        let slot_alphabet = ck_add_usize(self.data, 1, "wf_ctx_slot_alphabet")?;
        let mut contexts = Vec::new();

        for (form_idx, arity) in self.forms.iter().copied().enumerate() {
            if arity == 0 {
                continue;
            }
            if arity > MAX_REGIME_ARITY {
                return Err(ReasoningGateRefusal::domain_bound(
                    "wf_ctx_arity",
                    arity,
                    MAX_REGIME_ARITY,
                ));
            }
            let total_tuples = ck_pow_usize(slot_alphabet, arity, "wf_ctx_pow")?;
            for code in 0..total_tuples {
                let digits = decode_base_digits(code, slot_alphabet, arity)?;
                let mut slots = Vec::with_capacity(arity);
                let mut has_hole = false;
                for dig in digits {
                    if dig == 0 {
                        has_hole = true;
                        slots.push(None);
                    } else {
                        let d_val = ck_sub_usize(dig, 1, "wf_ctx_slot_datum")?;
                        slots.push(Some(d_val));
                    }
                }
                if has_hole {
                    contexts.push(FiniteRungCtx {
                        form: form_idx,
                        slots,
                    });
                }
            }
        }
        Ok(contexts)
    }

    /// Mirrors `RungIso.separable r i j` across all well-formed contexts.
    pub fn context_separable(&self, i: usize, j: usize) -> Result<bool, ReasoningGateRefusal> {
        let contexts = self.all_well_formed_contexts()?;
        for ctx in &contexts {
            let args_i: Vec<usize> = ctx.slots.iter().map(|s| s.unwrap_or(i)).collect();
            let args_j: Vec<usize> = ctx.slots.iter().map(|s| s.unwrap_or(j)).collect();
            if self.derivable(ctx.form, &args_i) != self.derivable(ctx.form, &args_j) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Mirrors `RungIso.collapsed r i j` across all well-formed contexts.
    pub fn context_collapsed(&self, i: usize, j: usize) -> Result<bool, ReasoningGateRefusal> {
        let sep = self.context_separable(i, j)?;
        Ok(!sep)
    }

    /// Mirrors `RungIso.honour r lbl i j`.
    pub fn context_honours_label(
        &self,
        lbl: StakeLabelStage8,
        i: usize,
        j: usize,
    ) -> Result<bool, ReasoningGateRefusal> {
        match lbl {
            StakeLabelStage8::Free => Ok(true),
            StakeLabelStage8::Apart => self.context_separable(i, j),
            StakeLabelStage8::Same => self.context_collapsed(i, j),
        }
    }

    /// Mirrors `RungIso.HasDemand S r` (`exists i < j < r.data, not honour r (S i j) i j`).
    pub fn context_has_demand(
        &self,
        stake: &dyn Fn(usize, usize) -> StakeLabelStage8,
    ) -> Result<bool, ReasoningGateRefusal> {
        for j in 0..self.data {
            for i in 0..j {
                if !self.context_honours_label(stake(i, j), i, j)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
}

/// Computes `(firstDemandIndexOpt_bool, firstDemandIndexOpt_context)` along `history` from `base`.
pub fn compare_first_demand_indices(
    base: &FiniteRungRegime,
    history: &[RungEventStage8],
    stake: &dyn Fn(usize, usize) -> StakeLabelStage8,
) -> Result<(Option<usize>, Option<usize>), ReasoningGateRefusal> {
    let limit = ck_add_usize(history.len(), 1, "first_demand_limit")?;
    let mut first_bool: Option<usize> = None;
    let mut first_ctx: Option<usize> = None;
    for k in 0..limit {
        let prefix = history
            .get(..k)
            .ok_or_else(|| ReasoningGateRefusal::domain_bound("history_prefix", k, history.len()))?;
        if let Some(r) = FiniteRungRegime::replay(base, prefix)? {
            if first_bool.is_none() && r.has_demand_bool(stake) {
                first_bool = Some(k);
            }
            if first_ctx.is_none() && r.context_has_demand(stake)? {
                first_ctx = Some(k);
            }
        }
    }
    Ok((first_bool, first_ctx))
}

/// Summary of the `DER-14802` (`OWE-22`) arity-one regime census and binary counterexample census.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnaryConverseCensus {
    pub unary_regimes_checked: usize,
    pub unary_pairs_checked: usize,
    pub unary_separable_iff_matches: usize,
    pub unary_collapsed_iff_matches: usize,
    pub unary_demand_matches: usize,
    pub binary_regimes_checked: usize,
    pub binary_separable_but_unary_false_count: usize,
    pub binary_data3_tables_checked: usize,
    pub binary_data3_unordered_discrepancies: usize,
    pub binary_data3_ordered_discrepancies: usize,
    pub malformed_unary_true_but_not_separable_verified: bool,
}

/// Runs the exhaustive `DER-14802` census over:
/// - all `256` well-formed 2-form unary regimes (`data = 3, forms = [1, 1]`: `64` instance subsets
///   by `4` rule subsets) across all `9` datum pairs (`2,304` pair checks) plus all `16` 1-form
///   unary regimes (`data = 3, forms = [1]`: `144` pair checks) -> `272` regimes, `2,448` pairs,
///   plus symmetric stake `HasDemand` parity across all `272` regimes;
/// - all `32` well-formed binary-form regimes (`data = 2, forms = [2]`: `16` instance subsets by
///   `2` rule subsets), finding the exact `14` regimes where `separable(0, 1)` holds while
///   `unarySeparatedBool(0, 1) == false`;
/// - `unaryOnBinary` (`wf == false`), where `unarySeparatedBool(0, 1) == true` and
///   `separable(0, 1) == false`.
pub fn run_unary_converse_census() -> Result<UnaryConverseCensus, ReasoningGateRefusal> {
    let mut unary_regimes_checked: usize = 0;
    let mut unary_pairs_checked: usize = 0;
    let mut unary_separable_iff_matches: usize = 0;
    let mut unary_collapsed_iff_matches: usize = 0;
    let mut unary_demand_matches: usize = 0;

    let all_apart = |i: usize, j: usize| {
        if i == j {
            StakeLabelStage8::Free
        } else {
            StakeLabelStage8::Apart
        }
    };
    let same_12 = |i: usize, j: usize| {
        if (i == 1 && j == 2) || (i == 2 && j == 1) {
            StakeLabelStage8::Same
        } else if i == j {
            StakeLabelStage8::Free
        } else {
            StakeLabelStage8::Apart
        }
    };

    // 1-form unary regimes on data = 3 (`forms = [1]`: 2^3 = 8 inst subsets by 2 rule subsets = 16).
    for inst_mask in 0..8usize {
        let bits = decode_base_digits(inst_mask, 2, 3)?;
        let mut insts = Vec::new();
        for (d, b) in bits.iter().copied().enumerate() {
            if b == 1 {
                insts.push((0usize, vec![d]));
            }
        }
        for rule_bit in 0..2usize {
            let rules = if rule_bit == 1 {
                vec![0usize]
            } else {
                Vec::new()
            };
            let r = FiniteRungRegime {
                data: 3,
                forms: vec![1],
                insts: insts.clone(),
                rules,
                reqs: Vec::new(),
            };
            if !r.is_well_formed()? || !r.is_all_arity_one() {
                return Err(ReasoningGateRefusal::invalid_model(
                    GateKind::UnaryConverse,
                    "1-form unary regime failed well-formedness",
                ));
            }
            unary_regimes_checked = ck_add_usize(unary_regimes_checked, 1, "u1_reg_inc")?;
            if r.has_demand_bool(&all_apart) == r.context_has_demand(&all_apart)?
                && r.has_demand_bool(&same_12) == r.context_has_demand(&same_12)?
            {
                unary_demand_matches = ck_add_usize(unary_demand_matches, 1, "u1_dem_match")?;
            }
            for i in 0..3usize {
                for j in 0..3usize {
                    unary_pairs_checked = ck_add_usize(unary_pairs_checked, 1, "u1_pair_inc")?;
                    let u_sep = r.unary_separated_bool(i, j);
                    let c_sep = r.context_separable(i, j)?;
                    let c_col = r.context_collapsed(i, j)?;
                    if u_sep == c_sep {
                        unary_separable_iff_matches =
                            ck_add_usize(unary_separable_iff_matches, 1, "u1_sep_match")?;
                    }
                    if (!u_sep) == c_col {
                        unary_collapsed_iff_matches =
                            ck_add_usize(unary_collapsed_iff_matches, 1, "u1_col_match")?;
                    }
                }
            }
        }
    }

    // 2-form unary regimes on data = 3 (`forms = [1, 1]`: 2^6 = 64 inst subsets by 4 rule subsets = 256).
    let mut candidate_unary_insts = Vec::with_capacity(6);
    for f in 0..2usize {
        for d in 0..3usize {
            candidate_unary_insts.push((f, vec![d]));
        }
    }
    for inst_mask in 0..64usize {
        let bits = decode_base_digits(inst_mask, 2, 6)?;
        let mut insts = Vec::new();
        for (cand, b) in candidate_unary_insts.iter().zip(bits.iter().copied()) {
            if b == 1 {
                insts.push(cand.clone());
            }
        }
        for rule_mask in 0..4usize {
            let rbits = decode_base_digits(rule_mask, 2, 2)?;
            let mut rules = Vec::new();
            for (f, b) in rbits.iter().copied().enumerate() {
                if b == 1 {
                    rules.push(f);
                }
            }
            let r = FiniteRungRegime {
                data: 3,
                forms: vec![1, 1],
                insts: insts.clone(),
                rules,
                reqs: Vec::new(),
            };
            if !r.is_well_formed()? || !r.is_all_arity_one() {
                return Err(ReasoningGateRefusal::invalid_model(
                    GateKind::UnaryConverse,
                    "2-form unary regime failed well-formedness",
                ));
            }
            unary_regimes_checked = ck_add_usize(unary_regimes_checked, 1, "u2_reg_inc")?;
            if r.has_demand_bool(&all_apart) == r.context_has_demand(&all_apart)?
                && r.has_demand_bool(&same_12) == r.context_has_demand(&same_12)?
            {
                unary_demand_matches = ck_add_usize(unary_demand_matches, 1, "u2_dem_match")?;
            }
            for i in 0..3usize {
                for j in 0..3usize {
                    unary_pairs_checked = ck_add_usize(unary_pairs_checked, 1, "u2_pair_inc")?;
                    let u_sep = r.unary_separated_bool(i, j);
                    let c_sep = r.context_separable(i, j)?;
                    let c_col = r.context_collapsed(i, j)?;
                    if u_sep == c_sep {
                        unary_separable_iff_matches =
                            ck_add_usize(unary_separable_iff_matches, 1, "u2_sep_match")?;
                    }
                    if (!u_sep) == c_col {
                        unary_collapsed_iff_matches =
                            ck_add_usize(unary_collapsed_iff_matches, 1, "u2_col_match")?;
                    }
                }
            }
        }
    }

    // All 32 well-formed binary-form regimes on data = 2 (`forms = [2]`).
    let bin_candidates = [
        (0usize, vec![0usize, 0usize]),
        (0usize, vec![0usize, 1usize]),
        (0usize, vec![1usize, 0usize]),
        (0usize, vec![1usize, 1usize]),
    ];
    let mut binary_regimes_checked: usize = 0;
    let mut binary_separable_but_unary_false_count: usize = 0;
    for inst_mask in 0..16usize {
        let bits = decode_base_digits(inst_mask, 2, 4)?;
        let mut insts = Vec::new();
        for (cand, b) in bin_candidates.iter().zip(bits.iter().copied()) {
            if b == 1 {
                insts.push(cand.clone());
            }
        }
        for rule_bit in 0..2usize {
            let rules = if rule_bit == 1 {
                vec![0usize]
            } else {
                Vec::new()
            };
            let r = FiniteRungRegime {
                data: 2,
                forms: vec![2],
                insts: insts.clone(),
                rules,
                reqs: Vec::new(),
            };
            if !r.is_well_formed()? {
                return Err(ReasoningGateRefusal::invalid_model(
                    GateKind::UnaryConverse,
                    "binary regime failed well-formedness",
                ));
            }
            binary_regimes_checked = ck_add_usize(binary_regimes_checked, 1, "bin_reg_inc")?;
            let u_sep = r.unary_separated_bool(0, 1);
            let c_sep = r.context_separable(0, 1)?;
            if c_sep && !u_sep {
                binary_separable_but_unary_false_count =
                    ck_add_usize(binary_separable_but_unary_false_count, 1, "bin_gap_inc")?;
            }
        }
    }

    // All 512 rule-free binary-form tables on `data = 3, forms = [2]` (`2^9 = 512`).
    let mut bin3_candidates = Vec::with_capacity(9);
    for a in 0..3usize {
        for b in 0..3usize {
            bin3_candidates.push((0usize, vec![a, b]));
        }
    }
    let mut binary_data3_tables_checked: usize = 0;
    let mut binary_data3_unordered_discrepancies: usize = 0;
    let mut binary_data3_ordered_discrepancies: usize = 0;
    for inst_mask in 0..512usize {
        let bits = decode_base_digits(inst_mask, 2, 9)?;
        let mut insts = Vec::new();
        for (cand, b) in bin3_candidates.iter().zip(bits.iter().copied()) {
            if b == 1 {
                insts.push(cand.clone());
            }
        }
        let r = FiniteRungRegime {
            data: 3,
            forms: vec![2],
            insts,
            rules: Vec::new(),
            reqs: Vec::new(),
        };
        if !r.is_well_formed()? {
            return Err(ReasoningGateRefusal::invalid_model(
                GateKind::UnaryConverse,
                "data=3 binary regime failed well-formedness",
            ));
        }
        binary_data3_tables_checked =
            ck_add_usize(binary_data3_tables_checked, 1, "bin3_reg_inc")?;
        for i in 0..3usize {
            for j in 0..3usize {
                if i == j {
                    continue;
                }
                let u_sep = r.unary_separated_bool(i, j);
                let c_sep = r.context_separable(i, j)?;
                if c_sep && !u_sep {
                    binary_data3_ordered_discrepancies = ck_add_usize(
                        binary_data3_ordered_discrepancies,
                        1,
                        "bin3_ord_disc_inc",
                    )?;
                    if i < j {
                        binary_data3_unordered_discrepancies = ck_add_usize(
                            binary_data3_unordered_discrepancies,
                            1,
                            "bin3_unord_disc_inc",
                        )?;
                    }
                }
            }
        }
    }

    // Malformed `unaryOnBinary` (`data = 2, forms = [2], insts = [(0, [0])]`).
    let unary_on_binary = FiniteRungRegime {
        data: 2,
        forms: vec![2],
        insts: vec![(0, vec![0])],
        rules: Vec::new(),
        reqs: Vec::new(),
    };
    let malformed_wf = unary_on_binary.is_well_formed()?;
    let malformed_u_sep = unary_on_binary.unary_separated_bool(0, 1);
    let malformed_c_sep = unary_on_binary.context_separable(0, 1)?;
    let malformed_verified = !malformed_wf && malformed_u_sep && !malformed_c_sep;

    Ok(UnaryConverseCensus {
        unary_regimes_checked,
        unary_pairs_checked,
        unary_separable_iff_matches,
        unary_collapsed_iff_matches,
        unary_demand_matches,
        binary_regimes_checked,
        binary_separable_but_unary_false_count,
        binary_data3_tables_checked,
        binary_data3_unordered_discrepancies,
        binary_data3_ordered_discrepancies,
        malformed_unary_true_but_not_separable_verified: malformed_verified,
    })
}
