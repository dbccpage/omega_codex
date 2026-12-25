//! The Forge: Begemot constructs, Koroviev opposes, Woland adjudicates.
//!
//! Forge law (Jeremy, 2026-12-25). Hella has already received the prompt
//! first (controller intake) and decided the house works on it. Then:
//! 1. Begemot, the constructor, generates exactly three similar candidate
//!    ideas (three turns, same demand, deliberate variation).
//! 2. Koroviev, Begemot's opposition, opposes each candidate in great
//!    detail in one turn with a `CANDIDATE n` section per candidate, and
//!    by opposing helps Begemot improve. He is one employee, not two
//!    blind seats; his sections are host-parsed for witness replay, and
//!    only a host-replayed valid counter-witness obstructs. His prose
//!    agreement/disagreement is advisory and establishes no independence.
//! 3. Woland, the adjudicator, keeps the peace: he selects a candidate
//!    and routes it (`WOLAND_ROUTE: CONTINUE|REVISE|MASTER_REVIEW|STOP`).
//!    Only his `MASTER_REVIEW` route sends a result to the Master and the
//!    others for review (Lean, Python, etc.). His route is a routing
//!    decision, never verification authority: the host checker, witness
//!    replay, and Sieve gate keep their custody roles (R01/R04/R06).
//!
//! Every turn is returned as a `ConversationTurn` so the run's
//! `narrative.md` contains the actual conversation, with the provider/
//! model that actually answered each turn. Execution seats are checked
//! against the admitted roster preset (R05) and the supplied state
//! against the admitted state identity (R03). AuthorityEffect: None.

use std::fmt;

use crate::app::entryway::EntrywayHandoff;
use crate::app::ports::{
    call_employee, CallError, ControlledModel, EmployeeCall, HostCheckerPort, ModelPort,
    ModelReply, Seat,
};
use crate::domain::budget::BudgetAccountant;
use crate::domain::gate::HarnessVerdict;
use crate::domain::opposition::{
    adjudicate, blind_view, Adjudication, OppositionRefusal, WitnessKind,
};
use crate::domain::retinue::employee;
use crate::domain::state::{state_identity, RoundState};
use crate::domain::status::ExecutionOrigin;
use crate::domain::trace::ConversationTurn;
use crate::domain::verification::{
    norm_stmt, Claim, ClaimScope, ResultProvenance, VerificationRequest, VerificationResult,
};
use crate::{identify, stacked_cycle_repair, Phi, Refuse, SignedGraph, StackedRepair};

pub const BEGEMOT_CANDIDATES: usize = 3;

/// The three Forge employees' seats for this run. Seat names are employee
/// ids; a generic seat name ("constructor", "opposer_a") is refused by
/// admission because it is not who is speaking.
#[derive(Clone, Debug)]
pub struct ForgeSeats {
    pub begemot: Seat,
    pub koroviev: Seat,
    pub woland: Seat,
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

/// Woland's routing decision for the selected candidate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WolandRoute {
    /// Keep working in the Forge.
    Continue,
    /// Send back to Begemot/Koroviev for revision.
    Revise,
    /// Move to the Master and the others for review (Lean, Python, etc.).
    MasterReview,
    /// Stop; this result goes no further.
    Stop,
}

impl WolandRoute {
    pub fn as_str(self) -> &'static str {
        match self {
            WolandRoute::Continue => "continue",
            WolandRoute::Revise => "revise",
            WolandRoute::MasterReview => "master_review",
            WolandRoute::Stop => "stop",
        }
    }
}

/// Whether a verification result is bound to the selected candidate (R01).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CandidateCustody {
    NoVerification,
    BoundToCandidate,
    UnboundClaim,
}

#[derive(Clone, Debug)]
pub struct ForgeOutcome {
    /// Begemot's three candidate turns, in order.
    pub begemot_candidates: Vec<ModelReply>,
    /// The candidate Woland selected (also `begemot_candidates[selected-1]`).
    pub begemot_reply: ModelReply,
    pub selected_candidate: usize,
    pub begemot_attempts: u32,
    pub verification: Option<VerificationResult>,
    pub custody: CandidateCustody,
    pub candidate_sha256: String,
    pub candidate_sha256s: Vec<String>,
    pub envelope_sha256: String,
    /// Koroviev's one opposition turn.
    pub koroviev_reply: ModelReply,
    /// His per-candidate sections, host-parsed (1 section per candidate).
    pub koroviev_sections: Vec<String>,
    /// One employee, one model source, however detailed the opposition.
    pub distinct_opposer_models: usize,
    pub adjudication: Adjudication,
    pub woland_phi: Option<Phi>,
    pub woland_h1_dimension: Option<usize>,
    pub woland_repair: Option<Result<StackedRepair, Refuse>>,
    pub woland_reply: ModelReply,
    pub woland_route: WolandRoute,
    /// Who Woland routed the result to; non-empty only on MasterReview.
    pub review_routing: Vec<String>,
    /// The Forge conversation turns (Begemot x3, Koroviev, Woland), seq
    /// unassigned (0) until the controller places Hella's turn first.
    pub conversation: Vec<ConversationTurn>,
    pub called_phi_zero: bool,
    pub removed_phi: bool,
    pub authority_effect: Option<()>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ForgeRefusal {
    AntibodyLeak(String),
    /// Koroviev's turn did not carry one section per candidate.
    OppositionSections {
        expected: usize,
        found: usize,
    },
    /// Woland's turn carried no parseable route/selection. Fail closed:
    /// no route is invented for him.
    WolandRouteParse(String),
    UnboundVerificationResult,
    StateSubstituted,
    SeatNotAdmitted {
        seat: String,
        model_id: String,
    },
    Call(CallError),
    Opposition(OppositionRefusal),
}

impl fmt::Display for ForgeRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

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

fn check_seat_admitted(handoff: &EntrywayHandoff, seat: &Seat) -> Result<(), ForgeRefusal> {
    let admitted = handoff.slip().admitted_seats();
    // The admitted preset names employees. The primary route and every
    // explicit alternative must be admitted for this employee: an
    // alternative the preset did not admit is not a fallback, it is a
    // substitution.
    let mut routes = vec![seat.model_id.clone()];
    routes.extend(seat.alternative_model_ids.iter().cloned());
    for route in &routes {
        let admitted_for_employee = admitted.get(&seat.name) == Some(route)
            || admitted.get(&format!("{}_alt", seat.name)) == Some(route);
        if !admitted_for_employee {
            return Err(ForgeRefusal::SeatNotAdmitted {
                seat: seat.name.clone(),
                model_id: route.clone(),
            });
        }
    }
    Ok(())
}

fn turn(
    seat: &Seat,
    call: &EmployeeCall,
    origin: ExecutionOrigin,
    stage: &str,
    scene: &str,
    prompt: &str,
    candidate_refs: Vec<usize>,
) -> ConversationTurn {
    let emp = employee(&seat.name);
    ConversationTurn {
        seq: 0,
        speaker_id: seat.name.clone(),
        speaker_name: emp
            .map(|e| e.name.to_string())
            .unwrap_or_else(|| seat.name.clone()),
        duty: emp
            .map(|e| e.duty.as_str().to_string())
            .unwrap_or_else(|| "house".to_string()),
        stage: stage.to_string(),
        scene: scene.to_string(),
        configured_model_key: seat.model_id.clone(),
        actual_model_key: call.reply.model_id.clone(),
        actual_provider: call.reply.provider.clone(),
        actual_model_slug: call.reply.model_slug.clone(),
        origin,
        template_sha256: String::new(),
        prompt_sha256: crate::sha256_hex(prompt.as_bytes()),
        token_units: call.reply.token_units,
        finish_reason: call.reply.finish_reason.clone(),
        fallback_used: call.fallback_used,
        candidate_refs,
        text: call.reply.text.clone(),
    }
}

/// Split Koroviev's opposition into one section per candidate. Sections
/// are headed `CANDIDATE n` (markdown hashes allowed). Anything else —
/// a missing, duplicated, or out-of-order section — is a refusal, so a
/// critique that never addressed a candidate cannot pass as opposition
/// to it.
pub fn split_koroviev_sections(text: &str, expected: usize) -> Result<Vec<String>, ForgeRefusal> {
    let mut sections: Vec<String> = Vec::new();
    let mut current: Option<String> = None;
    for line in text.lines() {
        let trimmed = line.trim().trim_start_matches('#').trim();
        let heading = trimmed
            .strip_prefix("CANDIDATE ")
            .and_then(|rest| rest.trim().trim_end_matches(':').parse::<usize>().ok());
        if let Some(n) = heading {
            let expected_next = sections.len() + usize::from(current.is_some()) + 1;
            if n != expected_next {
                return Err(ForgeRefusal::OppositionSections {
                    expected,
                    found: sections.len(),
                });
            }
            if let Some(done) = current.take() {
                sections.push(done);
            }
            current = Some(String::new());
        } else if let Some(buf) = current.as_mut() {
            buf.push_str(line);
            buf.push('\n');
        }
    }
    if let Some(done) = current.take() {
        sections.push(done);
    }
    if sections.len() != expected || sections.iter().any(|s| s.trim().is_empty()) {
        return Err(ForgeRefusal::OppositionSections {
            expected,
            found: sections.len(),
        });
    }
    Ok(sections)
}

/// Parse Woland's route and selection. Both lines are mandatory; a
/// missing or out-of-range value refuses rather than defaulting, because
/// routing a result to the Master is Woland's decision to make in words.
pub fn parse_woland_route(
    text: &str,
    candidates: usize,
) -> Result<(WolandRoute, usize), ForgeRefusal> {
    let mut route = None;
    let mut selected = None;
    for line in text.lines() {
        let t = line.trim().trim_start_matches('*').trim();
        if let Some(rest) = t.strip_prefix("WOLAND_ROUTE:") {
            route = Some(match rest.trim().to_uppercase().as_str() {
                "CONTINUE" => WolandRoute::Continue,
                "REVISE" => WolandRoute::Revise,
                "MASTER_REVIEW" => WolandRoute::MasterReview,
                "STOP" => WolandRoute::Stop,
                other => {
                    return Err(ForgeRefusal::WolandRouteParse(format!(
                        "unknown WOLAND_ROUTE {other:?}"
                    )))
                }
            });
        }
        if let Some(rest) = t.strip_prefix("SELECTED_CANDIDATE:") {
            selected = rest.trim().parse::<usize>().ok();
        }
    }
    match (route, selected) {
        (Some(r), Some(n)) if (1..=candidates).contains(&n) => Ok((r, n)),
        (Some(_), Some(n)) => Err(ForgeRefusal::WolandRouteParse(format!(
            "SELECTED_CANDIDATE {n} out of range 1..={candidates}"
        ))),
        _ => Err(ForgeRefusal::WolandRouteParse(
            "Woland turn must carry WOLAND_ROUTE and SELECTED_CANDIDATE lines".to_string(),
        )),
    }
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
    match state_identity(state) {
        Ok(id) if id == handoff.slip().state_identity() => {}
        _ => return Err(ForgeRefusal::StateSubstituted),
    }
    check_seat_admitted(handoff, &seats.begemot)?;
    check_seat_admitted(handoff, &seats.koroviev)?;
    check_seat_admitted(handoff, &seats.woland)?;
    for ab in &state.antibodies {
        if !ab.definition.is_empty()
            && handoff
                .constructor_prompt()
                .contains(ab.definition.as_str())
        {
            return Err(ForgeRefusal::AntibodyLeak(ab.id.clone()));
        }
    }

    let origin = model.execution_origin();
    let mut conversation = Vec::new();

    // 1. Begemot constructs exactly three similar candidate ideas.
    let mut begemot_candidates = Vec::with_capacity(BEGEMOT_CANDIDATES);
    let mut begemot_attempts = 0u32;
    for n in 1..=BEGEMOT_CANDIDATES {
        let prompt = format!(
            "{}\n\n## Forge instruction\nYou are Begemot, the constructor. This is candidate {n} of {BEGEMOT_CANDIDATES}: three similar candidate ideas for the same demand, each a real attempt, varied in approach. Koroviev will oppose each one in detail and Woland will adjudicate. Give this candidate only.\n",
            handoff.constructor_prompt().trim_end()
        );
        let call = call_employee(
            model,
            &seats.begemot,
            &prompt,
            config.retry_limit,
            accountant,
            config.call_cost_units,
        )
        .map_err(ForgeRefusal::Call)?;
        begemot_attempts += call.attempts;
        conversation.push(turn(
            &seats.begemot,
            &call,
            origin,
            "forge",
            "Begemot constructs",
            &prompt,
            vec![n],
        ));
        begemot_candidates.push(call.reply);
    }
    let candidate_sha256s: Vec<String> = begemot_candidates
        .iter()
        .map(|r| crate::sha256_hex(r.text.as_bytes()))
        .collect();

    // Host verification of the demanded claim, bound per candidate (R01):
    // the checker result is evidence about a candidate only where that
    // candidate states the claim in a structured ASSERT line.
    let (verification, custody_per_candidate) = if let Some(req) = verification_request {
        let res = checker.check_request(req);
        if !res.binds(req) {
            return Err(ForgeRefusal::UnboundVerificationResult);
        }
        let custody = begemot_candidates
            .iter()
            .map(|r| {
                if claim_binds_candidate(req, &r.text) {
                    CandidateCustody::BoundToCandidate
                } else {
                    CandidateCustody::UnboundClaim
                }
            })
            .collect::<Vec<_>>();
        (Some(res), custody)
    } else {
        (
            None,
            vec![CandidateCustody::NoVerification; BEGEMOT_CANDIDATES],
        )
    };
    let harness_summary = match &verification {
        Some(res) => format!(
            "checker={}@{} verdict={:?} outcome={:?} synthetic={} custody_per_candidate={:?} detail={}",
            res.checker_name,
            res.checker_version,
            res.verdict,
            res.status.reported_outcome(),
            res.synthetic,
            custody_per_candidate,
            res.detail
        ),
        None => "no host verification request".to_string(),
    };

    // 2. Koroviev opposes each candidate in great detail. He sees the
    // candidates and the harness receipt, not which model produced them.
    let mut candidates_text = String::new();
    for (i, r) in begemot_candidates.iter().enumerate() {
        candidates_text.push_str(&format!("### Candidate {}\n{}\n\n", i + 1, r.text));
    }
    let forbidden = [seats.begemot.model_id.as_str()];
    let view = blind_view(
        &candidates_text,
        &harness_summary,
        &state.antibodies,
        config.max_opposer_antibodies,
        &forbidden,
    )
    .map_err(ForgeRefusal::Opposition)?;
    let koroviev_prompt = format!(
        "{}\n\n{view}\n\n## Forge instruction\nYou are Koroviev, Begemot's opposition. Oppose each of the {BEGEMOT_CANDIDATES} candidates in great detail and help Begemot improve: one section per candidate headed exactly `CANDIDATE n`, each with numbered judgments (`1. Keep.` / `1. Reject.`) and, where you have one, at most one `WITNESS: rational: <expr>` line per section. End with any lessons as `ANTIPATTERN:`, `ANTIRULE:`, `ANTISKILL:`, `RULE:`, `SKILL:`, or `HELPFUL_PATTERN:` lines.\n",
        opposer_base_prompt.trim_end()
    );
    let koroviev_call = call_employee(
        model,
        &seats.koroviev,
        &koroviev_prompt,
        config.retry_limit,
        accountant,
        config.call_cost_units,
    )
    .map_err(ForgeRefusal::Call)?;
    let koroviev_sections = split_koroviev_sections(&koroviev_call.reply.text, BEGEMOT_CANDIDATES)?;
    conversation.push(turn(
        &seats.koroviev,
        &koroviev_call,
        origin,
        "forge",
        "Koroviev opposes",
        &koroviev_prompt,
        (1..=BEGEMOT_CANDIDATES).collect(),
    ));

    // 3. Woland adjudicates: peace, selection, and routing.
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
    let mut woland_prompt = String::new();
    if !woland_base_prompt.trim().is_empty() {
        woland_prompt.push_str(woland_base_prompt.trim_end());
        woland_prompt.push_str("\n\n");
    }
    woland_prompt.push_str(&format!(
        "## Harness\n{harness_summary}\n## Phi\n{woland_phi:?}\n## Begemot's candidates\n{candidates_text}## Koroviev's opposition\n{}\n\n## Forge instruction\nYou are Woland, the adjudicator. Keep the peace between Begemot and Koroviev, say what survives, select one candidate, and decide where it goes. End with exactly these lines:\nSELECTED_CANDIDATE: <1..={BEGEMOT_CANDIDATES}>\nWOLAND_ROUTE: CONTINUE|REVISE|MASTER_REVIEW|STOP\nDISPOSITION: ACCEPT|REJECT\nMASTER_REVIEW moves the result to the Master and the others for review in Lean, Python, etc.\n",
        koroviev_call.reply.text
    ));
    let woland_call = call_employee(
        model,
        &seats.woland,
        &woland_prompt,
        config.retry_limit,
        accountant,
        config.call_cost_units,
    )
    .map_err(ForgeRefusal::Call)?;
    let (woland_route, selected_candidate) =
        parse_woland_route(&woland_call.reply.text, BEGEMOT_CANDIDATES)?;
    conversation.push(turn(
        &seats.woland,
        &woland_call,
        origin,
        "forge",
        "Woland adjudicates",
        &woland_prompt,
        vec![selected_candidate],
    ));

    // Host adjudication of Koroviev's sections against the selected
    // candidate's custody. Woland's DISPOSITION is recorded, never
    // authoritative; only a host-replayed valid counter-witness obstructs.
    let custody = custody_per_candidate[selected_candidate - 1];
    let harness_verdict = match (&verification, custody) {
        (Some(res), CandidateCustody::BoundToCandidate)
            if !res.synthetic && res.provenance() == ResultProvenance::HostChecked =>
        {
            res.verdict
        }
        (Some(_), _) => HarnessVerdict::Inconclusive,
        (None, _) => HarnessVerdict::None,
    };
    let section_texts: Vec<&str> = koroviev_sections.iter().map(|s| s.as_str()).collect();
    let adjudication = adjudicate(
        &section_texts,
        harness_verdict,
        verification_request.map(|r| r.claim_id.as_str()),
        verification_request.and_then(|r| r.claim.statement_text()),
        Some(woland_call.reply.text.as_str()),
        external_witness_replay,
    )
    .map_err(ForgeRefusal::Opposition)?;

    let review_routing = if woland_route == WolandRoute::MasterReview {
        vec![
            "the_master:lean_python_review".to_string(),
            "retinue:review".to_string(),
        ]
    } else {
        Vec::new()
    };

    Ok(ForgeOutcome {
        begemot_reply: begemot_candidates[selected_candidate - 1].clone(),
        begemot_candidates,
        selected_candidate,
        begemot_attempts,
        verification,
        custody,
        candidate_sha256: candidate_sha256s[selected_candidate - 1].clone(),
        candidate_sha256s,
        envelope_sha256: handoff.slip().envelope_sha256().to_string(),
        koroviev_reply: koroviev_call.reply,
        koroviev_sections,
        distinct_opposer_models: 1,
        adjudication,
        woland_phi,
        woland_h1_dimension,
        woland_repair,
        woland_reply: woland_call.reply,
        woland_route,
        review_routing,
        conversation,
        called_phi_zero: false,
        removed_phi: false,
        authority_effect: None,
    })
}
