//! Stage 3: The Forge (`begemot` -> `koroviev` -> `woland`) with host interposition.
//!
//! 1. Begemot (Constructor seat, no literal antibody definitions) proposes
//!    a candidate.
//! 2. Host checker verifies a `VerificationRequest` only as candidate
//!    evidence when the claim is bound to that candidate (R01 chain of
//!    custody: admitted demand -> candidate -> candidate claim -> witness ->
//!    request -> result). An independently supplied true statement that the
//!    candidate does not state is recorded but cannot authorize acceptance
//!    or consolidation of the candidate.
//! 3. >= 2 blind Koroviev seats critique; opposition agreement is advisory
//!    only and establishes no independence (R06). Host replays witnesses
//!    into the 5 `RejectionClass`es; only a valid counter-witness obstructs.
//! 4. Woland computes real `Option<Phi>` via `crate::signed` when a
//!    `SignedGraph` is present and optional advisory `DISPOSITION`
//!    (recorded, never overrides host).
//!
//! Execution seats are checked against the admitted roster preset (R05)
//! and the supplied state against the admitted state identity (R03).
//!
//! Admission vs execution (R24): Barn admission establishes a valid DAG
//! ordering and an admitted roster preset; it does not establish that
//! every admitted stage was executed, in dependency order, or as
//! admitted. Slice 2 executes the fixed begemot/koroviev/woland sequence
//! with seat/state rechecks; general admitted-graph execution is
//! deferred and is not claimed.

use std::collections::BTreeSet;
use std::fmt;

use crate::app::entryway::EntrywayHandoff;
use crate::app::ports::{
    call_with_retry, CallError, ControlledModel, HostCheckerPort, ModelPort, ModelReply, Seat,
};
use crate::domain::budget::BudgetAccountant;
use crate::domain::gate::HarnessVerdict;
use crate::domain::opposition::{
    adjudicate, blind_view, Adjudication, OppositionRefusal, WitnessKind,
};
use crate::domain::state::{state_identity, RoundState};
use crate::domain::verification::{
    norm_stmt, Claim, ClaimScope, ResultProvenance, VerificationRequest, VerificationResult,
};
use crate::{identify, stacked_cycle_repair, Phi, Refuse, SignedGraph, StackedRepair};

pub const FORGE_ORDER: [&str; 3] = ["begemot", "koroviev", "woland"];

#[derive(Clone, Debug)]
pub struct ForgeSeats {
    pub constructor: Seat,
    pub opposers: Vec<Seat>,
    pub adjudicator: Option<Seat>,
}

#[derive(Clone, Copy, Debug)]
pub struct ForgeConfig {
    pub retry_limit: u32,
    pub max_opposer_antibodies: usize,
    pub call_cost_units: u64,
}

impl Default for ForgeConfig {
    fn default() -> Self {
        Self {
            retry_limit: 3,
            max_opposer_antibodies: 5,
            call_cost_units: 0,
        }
    }
}

/// Whether a verification result is bound to this candidate (R01).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CandidateCustody {
    /// No verification request was supplied.
    NoVerification,
    /// Candidate carries an explicit structured `ASSERT` line for the
    /// exact evaluated claim (R21), result binds its request, and the
    /// candidate/envelope hashes are recorded for Stage 4 recheck.
    BoundToCandidate,
    /// Verification ran (or was supplied) but the candidate does not state
    /// the claim: the result is evidence about that statement only, never
    /// about this candidate, and cannot authorize acceptance/consolidation.
    UnboundClaim,
}

#[derive(Clone, Debug)]
pub struct ForgeOutcome {
    pub begemot_reply: ModelReply,
    pub begemot_attempts: u32,
    pub verification: Option<VerificationResult>,
    pub custody: CandidateCustody,
    /// SHA-256 of the exact candidate text the custody binding covers.
    pub candidate_sha256: String,
    /// Envelope fingerprint of the admitted demand this candidate answers.
    pub envelope_sha256: String,
    pub opposer_replies: Vec<ModelReply>,
    /// Distinct opposer model ids actually called (R06): two calls to one
    /// model are one source, however many responses agree.
    pub distinct_opposer_models: usize,
    pub adjudication: Adjudication,
    pub woland_phi: Option<Phi>,
    pub woland_h1_dimension: Option<usize>,
    pub woland_repair: Option<Result<StackedRepair, Refuse>>,
    pub woland_reply: Option<ModelReply>,
    pub called_phi_zero: bool,
    pub removed_phi: bool,
    pub authority_effect: Option<()>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ForgeRefusal {
    AntibodyLeak(String),
    TooFewOpposers(usize),
    UnboundVerificationResult,
    StateSubstituted,
    SeatNotAdmitted { seat: String, model_id: String },
    Call(CallError),
    Opposition(OppositionRefusal),
}

impl fmt::Display for ForgeRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

/// Candidate-claim binding (R01, R21): `Contains(candidate, statement)`
/// does not imply `Asserts(candidate, statement)`. A claim binds only via
/// an explicit structured assertion line in the candidate:
///
/// ```text
/// ASSERT <claim_id> <exact normalized statement>            (identity)
/// ASSERT <claim_id> scope=instance|universal <statement>    (claim)
/// ASSERT <claim_id> digest=<claim digest>                   (non-statement)
/// ```
///
/// Quoting, rejecting, or discussing a statement binds nothing; reusing a
/// claim id with a different payload/scope/assumptions binds nothing
/// (payload must match exactly); with multiple assertions only the
/// evaluated claim's line binds, and verification status attaches to that
/// claim only, never to the candidate's other assertions.
fn claim_binds_candidate(req: &VerificationRequest, candidate_text: &str) -> bool {
    let expected_payload = match &req.claim {
        Claim::RationalIdentity { statement } => norm_stmt(statement),
        Claim::RationalClaim { statement, scope } => format!(
            "scope={} {}",
            match scope {
                ClaimScope::Instance => "instance",
                ClaimScope::Universal => "universal",
            },
            norm_stmt(statement)
        ),
        _ => format!("digest={}", req.claim.digest()),
    };
    if expected_payload.is_empty() || req.claim_id.trim().is_empty() {
        return false;
    }
    candidate_text.lines().any(|line| {
        let line = norm_stmt(line);
        let Some(rest) = line.strip_prefix("ASSERT ") else {
            return false;
        };
        let Some((id, payload)) = rest.split_once(' ') else {
            return false;
        };
        id == req.claim_id && payload == expected_payload
    })
}
fn check_seat_admitted(
    handoff: &EntrywayHandoff,
    role: &str,
    seat: &Seat,
) -> Result<(), ForgeRefusal> {
    let admitted = handoff.slip().admitted_seats();
    // Accept an exact per-seat admission (`koroviev_a`, `koroviev_b`, ...)
    // or a shared role admission (`opposer`, `constructor`, `adjudicator`).
    if let Some(model_key) = admitted.get(&seat.name).or_else(|| admitted.get(role)) {
        if model_key == &seat.model_id {
            return Ok(());
        }
    }
    Err(ForgeRefusal::SeatNotAdmitted {
        seat: seat.name.clone(),
        model_id: seat.model_id.clone(),
    })
}

#[allow(clippy::too_many_arguments)]
pub fn run_forge<M, C, F>(
    handoff: &EntrywayHandoff,
    state: &RoundState,
    seats: &ForgeSeats,
    config: ForgeConfig,
    model: &mut ControlledModel<M>,
    checker: &C,
    accountant: &mut BudgetAccountant,
    verification_request: Option<&VerificationRequest>,
    signed_graph: Option<(&SignedGraph, &[usize])>,
    opposer_base_prompt: &str,
    woland_base_prompt: &str,
    external_witness_replay: Option<&F>,
) -> Result<ForgeOutcome, ForgeRefusal>
where
    M: ModelPort,
    C: HostCheckerPort,
    F: Fn(WitnessKind, &str) -> Result<HarnessVerdict, ()>,
{
    if seats.opposers.len() < 2 {
        return Err(ForgeRefusal::TooFewOpposers(seats.opposers.len()));
    }
    // R03: state supplied to Stage 3 must be the admitted state.
    match state_identity(state) {
        Ok(id) if id == handoff.slip().state_identity() => {}
        _ => return Err(ForgeRefusal::StateSubstituted),
    }
    // R05: execution seats must conform to the admitted roster preset.
    check_seat_admitted(handoff, "constructor", &seats.constructor)?;
    for opp in &seats.opposers {
        check_seat_admitted(handoff, "opposer", opp)?;
    }
    if let Some(adj) = &seats.adjudicator {
        check_seat_admitted(handoff, "adjudicator", adj)?;
    }
    // Defense-in-depth literal anti-leak check before Begemot call (R07:
    // substring absence only, not semantic information-flow proof).
    for ab in &state.antibodies {
        if !ab.definition.is_empty()
            && handoff
                .constructor_prompt()
                .contains(ab.definition.as_str())
        {
            return Err(ForgeRefusal::AntibodyLeak(ab.id.clone()));
        }
    }

    // 1. Begemot (Constructor)
    let (begemot_reply, begemot_attempts) = call_with_retry(
        model,
        &seats.constructor,
        handoff.constructor_prompt(),
        config.retry_limit,
        accountant,
        config.call_cost_units,
    )
    .map_err(ForgeRefusal::Call)?;
    let candidate_sha256 = crate::sha256_hex(begemot_reply.text.as_bytes());

    // 2. Host verification, bound to this candidate or downgraded (R01).
    let (verification, custody) = if let Some(req) = verification_request {
        let res = checker.check_request(req);
        if !res.binds(req) {
            return Err(ForgeRefusal::UnboundVerificationResult);
        }
        let custody = if claim_binds_candidate(req, &begemot_reply.text) {
            CandidateCustody::BoundToCandidate
        } else {
            CandidateCustody::UnboundClaim
        };
        (Some(res), custody)
    } else {
        (None, CandidateCustody::NoVerification)
    };

    // Only a candidate-bound, non-synthetic checker verdict may act as the
    // harness verdict for this candidate. Unbound or synthetic-asserted
    // results are inconclusive as candidate evidence (R01, R04).
    let harness_verdict = match (&verification, custody) {
        (Some(res), CandidateCustody::BoundToCandidate)
            if !res.synthetic && res.provenance() == ResultProvenance::HostChecked =>
        {
            res.verdict
        }
        (Some(_), _) => HarnessVerdict::Inconclusive,
        (None, _) => HarnessVerdict::None,
    };
    let harness_summary = match &verification {
        Some(res) => format!(
            "checker={}@{} verdict={:?} outcome={:?} synthetic={} custody={:?} detail={}",
            res.checker_name,
            res.checker_version,
            res.verdict,
            res.status.reported_outcome(),
            res.synthetic,
            custody,
            res.detail
        ),
        None => "no host verification request".to_string(),
    };

    // 3. Koroviev (>= 2 blind opposers; constructor model_id forbidden in view)
    let forbidden = [seats.constructor.model_id.as_str()];
    let view = blind_view(
        &begemot_reply.text,
        &harness_summary,
        &state.antibodies,
        config.max_opposer_antibodies,
        &forbidden,
    )
    .map_err(ForgeRefusal::Opposition)?;

    let opp_prompt = if opposer_base_prompt.trim().is_empty() {
        view
    } else {
        format!("{}\n\n{view}", opposer_base_prompt.trim_end())
    };

    let mut opposer_replies = Vec::with_capacity(seats.opposers.len());
    for opp_seat in &seats.opposers {
        let (reply, _) = call_with_retry(
            model,
            opp_seat,
            &opp_prompt,
            config.retry_limit,
            accountant,
            config.call_cost_units,
        )
        .map_err(ForgeRefusal::Call)?;
        opposer_replies.push(reply);
    }
    let distinct_opposer_models = seats
        .opposers
        .iter()
        .map(|s| s.model_id.as_str())
        .collect::<BTreeSet<_>>()
        .len();

    // 4. Woland: real SignedGraph Phi measurement (if supplied) + optional advisory model seat
    let (woland_phi, woland_h1_dimension, woland_repair) = match signed_graph {
        Some((graph, protected)) => {
            let id = identify(graph, protected).ok();
            let phi = id.as_ref().map(|x| x.phi);
            let h1 = id.as_ref().map(|x| x.h1_dimension);
            let repair = Some(stacked_cycle_repair(graph, protected));
            (phi, h1, repair)
        }
        None => (None, None, None),
    };

    let woland_reply = if let Some(adj_seat) = &seats.adjudicator {
        let mut w_prompt = String::new();
        if !woland_base_prompt.trim().is_empty() {
            w_prompt.push_str(woland_base_prompt.trim_end());
            w_prompt.push_str("\n\n");
        }
        w_prompt.push_str(&format!(
            "## Harness\n{harness_summary}\n## Phi\n{woland_phi:?}\n## Opposers\n"
        ));
        for (idx, r) in opposer_replies.iter().enumerate() {
            w_prompt.push_str(&format!("### Opposer {}\n{}\n", idx + 1, r.text));
        }
        let (reply, _) = call_with_retry(
            model,
            adj_seat,
            &w_prompt,
            config.retry_limit,
            accountant,
            config.call_cost_units,
        )
        .map_err(ForgeRefusal::Call)?;
        Some(reply)
    } else {
        None
    };

    let opp_texts: Vec<&str> = opposer_replies.iter().map(|r| r.text.as_str()).collect();
    let intended_claim_id = verification_request.map(|r| r.claim_id.as_str());
    let intended_statement = verification_request.and_then(|r| r.claim.statement_text());
    let adjudication = adjudicate(
        &opp_texts,
        harness_verdict,
        intended_claim_id,
        intended_statement,
        woland_reply.as_ref().map(|r| r.text.as_str()),
        external_witness_replay,
    )
    .map_err(ForgeRefusal::Opposition)?;

    Ok(ForgeOutcome {
        begemot_reply,
        begemot_attempts,
        verification,
        custody,
        candidate_sha256,
        envelope_sha256: handoff.slip().envelope_sha256().to_string(),
        opposer_replies,
        distinct_opposer_models,
        adjudication,
        woland_phi,
        woland_h1_dimension,
        woland_repair,
        woland_reply,
        called_phi_zero: false,
        removed_phi: false,
        authority_effect: None,
    })
}
