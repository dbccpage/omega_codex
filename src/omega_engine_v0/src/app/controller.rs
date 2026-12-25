//! Full 6-stage single-round orchestrator (`barn -> entryway -> forge -> sieve
//! -> gardens -> immune/trace -> narrative`).
//!
//! Connects Stages 1–6 inside zero-dependency pure Rust using `ModelPort` and
//! `HostCheckerPort`. Multi-round callers chain `next_state` and
//! `parent_trace_sha256` across calls.
//! AuthorityEffect: None.

use std::fmt;

use crate::app::barn::{admit_envelope, BarnEnvelope, BarnRefusal};
use crate::app::entryway::{receive_slip, EntrywayRefusal};
use crate::app::forge::{run_forge, ForgeConfig, ForgeOutcome, ForgeRefusal, ForgeSeats};
use crate::app::gardens::{enter_garden, GardenOutcome, GardenRefusal};
use crate::app::immune::mine_antibodies;
use crate::app::narrative::render_narrative;
use crate::app::ports::{ControlledModel, HostCheckerPort, ModelPort};
use crate::app::sieve::{run_sieve, SieveVerdict};
use crate::domain::antibody::AntibodyLedger;
use crate::domain::budget::BudgetAccountant;
use crate::domain::status::RejectionClass;
use crate::domain::trace::{TraceCallEntry, TraceMetricEntry, TraceRecord};
use crate::domain::verification::{ResultProvenance, VerificationRequest};
use crate::symbol_wire::{AntibodyRegistry, Demand};
use crate::SignedGraph;

#[derive(Clone, Debug)]
pub enum RoundRefusal {
    Barn(BarnRefusal),
    Entryway(EntrywayRefusal),
    Forge(ForgeRefusal),
    Garden(GardenRefusal),
}

impl fmt::Display for RoundRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ROUND_REFUSAL: {self:?}")
    }
}

pub struct RoundInput<'a> {
    pub run_id: &'a str,
    pub parent_trace_sha256: Option<String>,
    pub envelope: BarnEnvelope,
    pub demand: Option<&'a Demand>,
    pub wire_antibodies: &'a AntibodyRegistry,
    pub constructor_base_prompt: &'a str,
    pub constructor_template_sha256: &'a str,
    pub opposer_base_prompt: &'a str,
    pub opposer_template_sha256: &'a str,
    pub woland_base_prompt: &'a str,
    pub woland_template_sha256: &'a str,
    pub requested_layer: u8,
    pub seats: &'a ForgeSeats,
    pub forge_config: ForgeConfig,
    pub verification_request: Option<&'a VerificationRequest>,
    pub signed_graph: Option<(&'a SignedGraph, &'a [usize])>,
    pub antibody_cap: usize,
    pub stalled: bool,
}

pub struct RoundOutput {
    pub forge: ForgeOutcome,
    pub sieve: SieveVerdict,
    pub garden: GardenOutcome,
    pub trace: TraceRecord,
    pub narrative: String,
}

pub fn run_round<M, C>(
    input: RoundInput<'_>,
    model: &mut ControlledModel<M>,
    checker: &C,
    accountant: &mut BudgetAccountant,
    ledger: &mut AntibodyLedger,
) -> Result<RoundOutput, RoundRefusal>
where
    M: ModelPort,
    C: HostCheckerPort,
{
    let state_in = input.envelope.state.clone();
    let round_no = state_in.round_id;
    let slip = admit_envelope(&input.envelope).map_err(RoundRefusal::Barn)?;
    let state_in_sha256 = slip.state_identity().to_string();

    let handoff = receive_slip(
        slip,
        &state_in,
        input.demand,
        input.wire_antibodies,
        input.constructor_base_prompt,
        input.requested_layer,
    )
    .map_err(RoundRefusal::Entryway)?;

    let no_ext: Option<&fn(crate::domain::opposition::WitnessKind, &str) -> Result<crate::domain::gate::HarnessVerdict, ()>> = None;
    let forge = run_forge(
        &handoff,
        &state_in,
        input.seats,
        input.forge_config,
        model,
        checker,
        accountant,
        input.verification_request,
        input.signed_graph,
        input.opposer_base_prompt,
        input.woland_base_prompt,
        no_ext,
    )
    .map_err(RoundRefusal::Forge)?;

    let sieve = run_sieve(
        &handoff,
        &forge,
        input.demand,
        input.wire_antibodies,
        true,
        accountant.exhausted(),
        input.stalled,
    );

    let seed_trace_hash = crate::sha256_hex(
        format!(
            "{}:{}:{}",
            input.run_id, forge.envelope_sha256, forge.candidate_sha256
        )
        .as_bytes(),
    );
    let captured = mine_antibodies(&handoff, &forge, &sieve, &seed_trace_hash, ledger);

    let garden = enter_garden(&state_in, &sieve, ledger, input.antibody_cap, None)
        .map_err(RoundRefusal::Garden)?;

    let mut calls = Vec::new();
    calls.push(TraceCallEntry {
        seat_name: input.seats.constructor.name.clone(),
        model_id: forge.begemot_reply.model_id.clone(),
        origin: model.execution_origin(),
        template_sha256: input.constructor_template_sha256.to_string(),
        token_units: forge.begemot_reply.token_units,
        finish_reason: forge.begemot_reply.finish_reason.clone(),
    });
    for (seat, reply) in input.seats.opposers.iter().zip(forge.opposer_replies.iter()) {
        calls.push(TraceCallEntry {
            seat_name: seat.name.clone(),
            model_id: reply.model_id.clone(),
            origin: model.execution_origin(),
            template_sha256: input.opposer_template_sha256.to_string(),
            token_units: reply.token_units,
            finish_reason: reply.finish_reason.clone(),
        });
    }
    if let (Some(seat), Some(reply)) = (&input.seats.adjudicator, &forge.woland_reply) {
        calls.push(TraceCallEntry {
            seat_name: seat.name.clone(),
            model_id: reply.model_id.clone(),
            origin: model.execution_origin(),
            template_sha256: input.woland_template_sha256.to_string(),
            token_units: reply.token_units,
            finish_reason: reply.finish_reason.clone(),
        });
    }

    let metrics = vec![
        TraceMetricEntry {
            name: "sbe_prompt_purity".to_string(),
            provenance: "heuristic".to_string(),
            value: format!("{:.6}", sieve.prompt_sbe.purity),
        },
        TraceMetricEntry {
            name: "sbe_candidate_purity".to_string(),
            provenance: "heuristic".to_string(),
            value: format!("{:.6}", sieve.candidate_sbe.purity),
        },
        TraceMetricEntry {
            name: "purity_is_not_correctness".to_string(),
            provenance: "measured".to_string(),
            value: sieve.purity_is_not_correctness.to_string(),
        },
    ];

    let (checker_name, claim_digest, result_provenance) = match &forge.verification {
        Some(res) => (
            Some(res.checker_name.clone()),
            input.verification_request.map(|r| r.claim.digest()),
            match res.provenance() {
                ResultProvenance::HostChecked => "host_checked",
                ResultProvenance::SyntheticReported => "synthetic_reported",
            }
            .to_string(),
        ),
        None => (None, None, "none".to_string()),
    };

    let valid_counterexamples = forge
        .adjudication
        .rejection_classes
        .iter()
        .filter(|c| **c == Some(RejectionClass::ValidCounterexample))
        .count();

    let trace = TraceRecord {
        run_id: input.run_id.to_string(),
        round: round_no as u32,
        parent_trace_sha256: input.parent_trace_sha256,
        envelope_sha256: forge.envelope_sha256.clone(),
        state_in_sha256,
        state_out_sha256: garden.state_out_sha256.clone(),
        candidate_sha256: forge.candidate_sha256.clone(),
        candidate_origin: sieve.candidate_origin,
        evidence_origin: sieve.evidence_origin,
        checker_name,
        claim_digest,
        result_provenance,
        custody: format!("{:?}", forge.custody),
        calls,
        metrics,
        opposition_calls: forge.opposer_replies.len(),
        distinct_opposer_models: forge.distinct_opposer_models,
        valid_counterexamples,
        harness_verdict: sieve.gate.harness_verdict,
        terminal: sieve.gate.terminal,
        disposition: sieve.gate.host_disposition,
        mathematical_status: sieve.status.mathematical_status(),
        research_status: sieve.status.research_status(),
        garden_door: format!("{:?}", garden.door),
        antibodies_captured: captured,
        budget: accountant.snapshot(),
        authority_effect: None,
    };
    let narrative = render_narrative(&trace);

    Ok(RoundOutput {
        forge,
        sieve,
        garden,
        trace,
        narrative,
    })
}
