//! Stage 5: The Gardens (`LeftConsolidate` vs `RightReplace`).
//!
//! Replaces the legacy constant stub `white_barn::garden` (`{ left_open: true,
//! right_open: true }`). Enforces custody-checked state progression:
//! - `LeftConsolidate`: advances `round_id`, preserves prior operons/dead_ends/
//!   antibodies, merges any newly captured antibodies from Stage 6, and checks
//!   `domain::state::validate_consolidation`.
//! - `RightReplace`: advances `round_id`, records sanctuary aging (2-round
//!   protection window for new alien/experimental entries via
//!   `domain::state::apply_antibodies`), and never weakens the crucible target.
//! AuthorityEffect: None.

use std::collections::BTreeSet;
use std::fmt;

use crate::app::sieve::{GardenDoor, SieveVerdict};
use crate::domain::antibody::AntibodyLedger;
use crate::domain::state::{
    apply_antibodies, state_identity, validate_consolidation, AntibodyRule, DomainRefusal,
    RoundState, SanctuaryEntry, SanctuaryStatus,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GardenRefusal {
    ConsolidationRejected(DomainRefusal),
}

impl fmt::Display for GardenRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "GARDEN_REFUSAL: {self:?}")
    }
}

#[derive(Clone, Debug)]
pub struct GardenOutcome {
    pub door: GardenDoor,
    pub next_state: RoundState,
    pub state_out_sha256: String,
    pub sanctuary_protected: Vec<String>,
    pub active_antibodies_for_next: Vec<AntibodyRule>,
    pub authority_effect: Option<()>,
}

/// Pure host state transition for Stage 5. Merges newly active antibodies
/// (capped to `antibody_cap`) without silently dropping or redefining prior
/// state custody records.
pub fn enter_garden(
    prev: &RoundState,
    sieve: &SieveVerdict,
    ledger: &AntibodyLedger,
    antibody_cap: usize,
    new_sanctuary_entry: Option<SanctuaryEntry>,
) -> Result<GardenOutcome, GardenRefusal> {
    let mut next = prev.clone();
    next.round_id = prev.round_id.saturating_add(1);

    let next_round_id = next.round_id;
    let mut existing_ids: Vec<String> = next.antibodies.iter().map(|a| a.id.clone()).collect();
    for rule in ledger.active_capped(antibody_cap) {
        if !existing_ids.contains(&rule.id) && next.antibodies.len() < antibody_cap {
            existing_ids.push(rule.id.clone());
            next.antibodies.push(rule);
        }
    }

    if sieve.route_door == GardenDoor::RightReplace {
        if let Some(entry) = new_sanctuary_entry {
            if !next.sanctuary.iter().any(|s| s.idea_id == entry.idea_id) {
                next.sanctuary.push(entry);
            }
        }
    }

    // Check consolidation custody rules (monotone round_id, no dropped/redefined
    // operons/dead_ends/sanctuary, antibody cap, monotone budget).
    validate_consolidation(prev, &next, antibody_cap)
        .map_err(GardenRefusal::ConsolidationRejected)?;

    // Determine sanctuary protection for the next round using the 2-round rule.
    let active_rules: Vec<AntibodyRule> = next.antibodies.clone();
    let failing: BTreeSet<&str> = BTreeSet::new();
    let verdicts = apply_antibodies(&next.sanctuary, &failing, next_round_id)
        .map_err(GardenRefusal::ConsolidationRejected)?;
    let protected: Vec<String> = verdicts
        .into_iter()
        .filter(|v| v.status == SanctuaryStatus::Protected)
        .map(|v| v.idea_id)
        .collect();

    let state_out_sha256 = state_identity(&next).map_err(GardenRefusal::ConsolidationRejected)?;

    Ok(GardenOutcome {
        door: sieve.route_door,
        next_state: next,
        state_out_sha256,
        sanctuary_protected: protected,
        active_antibodies_for_next: active_rules,
        authority_effect: None,
    })
}

// ---------------------------------------------------------------------------
// Slice 3 gap completion (Neon spec vs landed owners): Atlas ledger card,
// deterministic failure-to-mutagen replacement, stall_k, trace-chain replay
// levels, and Left-Door `discover` crystallization. All pure host functions
// extending this Stage 5 owner; no new module, no duplicate owner.
// AuthorityEffect: None. Hashes are indexes over encodings, not proof.
// ---------------------------------------------------------------------------

use std::collections::BTreeMap;

use crate::domain::gate::Terminal;
use crate::domain::state::Mutagen;
use crate::domain::trace::TraceRecord;
use crate::{discover, ExperimentRefuse, SignedGraph, VerifiedGenerator};

/// One row of a paper claim ledger: `claim_id | statement | status`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LedgerRow {
    pub claim_id: String,
    pub statement: String,
    pub status: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AtlasRefusal {
    LedgerEmpty,
    LedgerDuplicateClaim(String),
    LedgerMalformedLine(String),
    UnknownClaimId(String),
    CardTampered(&'static str),
}

impl fmt::Display for AtlasRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ATLAS_REFUSAL: {self:?}")
    }
}

pub fn parse_claim_ledger(text: &str) -> Result<BTreeMap<String, LedgerRow>, AtlasRefusal> {
    let mut rows = BTreeMap::new();
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut parts = line.splitn(3, '|').map(|p| p.trim());
        let (Some(cid), Some(stmt), Some(status)) = (parts.next(), parts.next(), parts.next())
        else {
            return Err(AtlasRefusal::LedgerMalformedLine(line.to_string()));
        };
        if cid.is_empty() || stmt.is_empty() || status.is_empty() {
            return Err(AtlasRefusal::LedgerMalformedLine(line.to_string()));
        }
        if rows
            .insert(
                cid.to_string(),
                LedgerRow {
                    claim_id: cid.to_string(),
                    statement: stmt.to_string(),
                    status: status.to_string(),
                },
            )
            .is_some()
        {
            return Err(AtlasRefusal::LedgerDuplicateClaim(cid.to_string()));
        }
    }
    if rows.is_empty() {
        return Err(AtlasRefusal::LedgerEmpty);
    }
    Ok(rows)
}

fn ledger_revision(rows: &BTreeMap<String, LedgerRow>) -> String {
    let mut buf = Vec::new();
    for r in rows.values() {
        for s in [&r.claim_id, &r.statement, &r.status] {
            buf.extend_from_slice(&(s.len() as u64).to_be_bytes());
            buf.extend_from_slice(s.as_bytes());
        }
    }
    crate::sha256_hex(&buf)
}

/// Read-only Atlas card binding a trace record to ledger claims. The card is
/// a rendering; verification recomputes every field from the record+ledger,
/// so editing the card text is detected, never trusted.
pub fn atlas_card(
    trace: &TraceRecord,
    ledger_text: &str,
    claim_ids: &[String],
) -> Result<String, AtlasRefusal> {
    let rows = parse_claim_ledger(ledger_text)?;
    let mut out = String::new();
    out.push_str("# Atlas card — omega engine round\n");
    out.push_str(&format!("run_id: {}\n", trace.run_id));
    out.push_str(&format!("round: {}\n", trace.round));
    out.push_str(&format!("trace_sha256: {}\n", trace.trace_sha256()));
    out.push_str(&format!("ledger_revision: {}\n", ledger_revision(&rows)));
    out.push_str(&format!("terminal: {:?}\n", trace.terminal));
    out.push_str(&format!(
        "mathematical_status: {:?}\n",
        trace.mathematical_status
    ));
    out.push_str(&format!("research_status: {:?}\n", trace.research_status));
    for cid in claim_ids {
        let row = rows
            .get(cid)
            .ok_or_else(|| AtlasRefusal::UnknownClaimId(cid.clone()))?;
        out.push_str(&format!(
            "claim: {} | {} | {}\n",
            row.claim_id, row.statement, row.status
        ));
    }
    out.push_str("authority_effect: None\n");
    Ok(out)
}

pub fn verify_atlas_card(
    card: &str,
    trace: &TraceRecord,
    ledger_text: &str,
    claim_ids: &[String],
) -> Result<(), AtlasRefusal> {
    let expected = atlas_card(trace, ledger_text, claim_ids)?;
    if card == expected {
        Ok(())
    } else {
        Err(AtlasRefusal::CardTampered(
            "card does not recompute from trace+ledger",
        ))
    }
}

/// Deterministic failure-to-mutagen replacement (Right Door). Same failure
/// class always yields the same mutagen; no model prose involved.
pub fn mutagen_for_failure(category: &str) -> Mutagen {
    match category {
        "UnboundClaim" | "SyntaxFailure" => Mutagen::SingleRuleCoupling,
        "Definedness" | "DomainViolation" => Mutagen::ParameterShift,
        "CountermodelHit" => Mutagen::Negation,
        "H1Obstruction" => Mutagen::AlienSubstrate,
        "AuthoritySpoof" => Mutagen::Sparsity,
        "NumericError" => Mutagen::SubstrateSwap,
        _ => Mutagen::CompositionSwap,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplacementProposal {
    pub dead_end_id: String,
    pub category: String,
    pub mutagen: Mutagen,
    pub reentry_stage: &'static str,
}

pub fn replacement_proposal(dead_end_id: &str, category: &str) -> ReplacementProposal {
    ReplacementProposal {
        dead_end_id: dead_end_id.to_string(),
        category: category.to_string(),
        mutagen: mutagen_for_failure(category),
        reentry_stage: "barn",
    }
}

/// stall_k: true iff the last `k` rounds share one non-Verified terminal and
/// one unchanged state-out hash. k=0 never stalls; Verified never stalls.
pub fn stall_k(traces: &[TraceRecord], k: usize) -> bool {
    if k == 0 || traces.len() < k {
        return false;
    }
    let tail = &traces[traces.len() - k..];
    let first = &tail[0];
    first.terminal != Terminal::Verified
        && tail
            .iter()
            .all(|t| t.terminal == first.terminal && t.state_out_sha256 == first.state_out_sha256)
}

/// Trace-chain replay levels. Each level is established only by its check;
/// none mints authority and `CheckerReexecuted` requires the caller-supplied
/// host recheck to actually pass for every Verified record.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ReplayLevel {
    Unverified,
    ReceiptConsistent,
    TransitionReplayed,
    CheckerReexecuted,
}

pub fn replay_trace_chain<F: Fn(&TraceRecord) -> bool>(
    traces: &[TraceRecord],
    host_recheck: F,
) -> ReplayLevel {
    if traces.is_empty() {
        return ReplayLevel::Unverified;
    }
    // ReceiptConsistent: parent hash chain + round order.
    for w in traces.windows(2) {
        if w[1].parent_trace_sha256.as_deref() != Some(w[0].trace_sha256().as_str())
            || w[1].round != w[0].round.saturating_add(1)
            || w[1].run_id != w[0].run_id
        {
            return ReplayLevel::Unverified;
        }
    }
    // TransitionReplayed: state-out of each round is state-in of the next.
    for w in traces.windows(2) {
        if w[1].state_in_sha256 != w[0].state_out_sha256 {
            return ReplayLevel::ReceiptConsistent;
        }
    }
    // CheckerReexecuted: host recheck passes wherever Verified was claimed.
    if traces
        .iter()
        .filter(|t| t.terminal == Terminal::Verified)
        .all(|t| host_recheck(t))
    {
        ReplayLevel::CheckerReexecuted
    } else {
        ReplayLevel::TransitionReplayed
    }
}

/// Left-Door crystallization: `discover` over a training set of signed
/// graphs. Repetition alone is refused by `discover` itself.
pub fn crystallize(
    train: &[(&SignedGraph, &[usize])],
) -> Result<VerifiedGenerator, ExperimentRefuse> {
    discover(train)
}
