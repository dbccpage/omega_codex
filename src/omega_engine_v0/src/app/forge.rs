//! Stage 3: The Forge (`begemot` -> `koroviev` -> `woland`) with host interposition.
//!
//! 1. Begemot (Constructor seat, zero antibody definitions) proposes candidate.
//! 2. Host checker verifies any bound `VerificationRequest`.
//! 3. >= 2 blind Koroviev seats critique with <= `max_opposer_antibodies` full
//!    definitions; host replays witnesses into the 5 `RejectionClass`es.
//! 4. Woland computes real `Option<Phi>` via `crate::signed` when a `SignedGraph`
//!    is present (otherwise `None`, never faking zero) and optional advisory
//!    `DISPOSITION` (recorded, never overrides host).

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
use crate::domain::state::RoundState;
use crate::domain::verification::{VerificationRequest, VerificationResult};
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

#[derive(Clone, Debug)]
pub struct ForgeOutcome {
    pub begemot_reply: ModelReply,
    pub begemot_attempts: u32,
    pub verification: Option<VerificationResult>,
    pub opposer_replies: Vec<ModelReply>,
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
    Call(CallError),
    Opposition(OppositionRefusal),
}

impl fmt::Display for ForgeRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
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
    if seats.opposers.len() < 2 {
        return Err(ForgeRefusal::TooFewOpposers(seats.opposers.len()));
    }
    // Defense-in-depth anti-leak check before Begemot call.
    for ab in &state.antibodies {
        if !ab.definition.is_empty() && handoff.constructor_prompt.contains(ab.definition.as_str())
        {
            return Err(ForgeRefusal::AntibodyLeak(ab.id.clone()));
        }
    }

    // 1. Begemot (Constructor)
    let (begemot_reply, begemot_attempts) = call_with_retry(
        model,
        &seats.constructor,
        &handoff.constructor_prompt,
        config.retry_limit,
        accountant,
        config.call_cost_units,
    )
    .map_err(ForgeRefusal::Call)?;

    // 2. Host bound verification
    let verification = if let Some(req) = verification_request {
        let res = checker.check_request(req);
        if !res.binds(req) {
            return Err(ForgeRefusal::UnboundVerificationResult);
        }
        Some(res)
    } else {
        None
    };

    let harness_verdict = match &verification {
        Some(res) if res.synthetic => HarnessVerdict::Inconclusive,
        Some(res) => res.verdict,
        None => HarnessVerdict::None,
    };
    let harness_summary = match &verification {
        Some(res) => format!(
            "checker={}@{} verdict={:?} outcome={:?} synthetic={} detail={}",
            res.checker_name,
            res.checker_version,
            res.verdict,
            res.status.outcome,
            res.synthetic,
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
        opposer_replies,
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
