//! One Omega Engine round, in house order.
//!
//! Hella receives the prompt before anyone else: host Barn admission
//! (machinery, not a person) hands her the slip, she reads the initial
//! Prompt Geometry and decides whether the house works on it or ignores
//! it. Only on her `WORK` does the Forge convene — Begemot constructs
//! three candidates, Koroviev opposes them in detail, Woland adjudicates
//! and routes — followed by Sieve, immune capture, and Gardens.
//!
//! The run's conversation (Hella, Begemot x3, Koroviev, Woland) is
//! custody-bound into the trace; `narrative.md` and `Novella.md` render
//! from those same turns. If Hella ignores the prompt, the Forge never
//! convenes and the narrative says so in her own words.
//! AuthorityEffect: None.

use std::fmt;

use crate::app::barn::{admit_envelope, BarnEnvelope, BarnRefusal};
use crate::app::entryway::{receive_slip, EntrywayRefusal};
use crate::app::forge::{run_forge, ForgeConfig, ForgeOutcome, ForgeRefusal, ForgeSeats};
use crate::app::gardens::{enter_garden, GardenOutcome, GardenRefusal};
use crate::app::immune::{mine_antibodies, mine_learning_candidates};
use crate::app::narrative::{render_narrative, render_novella};
use crate::app::ports::{
    call_employee, CallError, ControlledModel, HostCheckerPort, ModelPort, ModelReply, Seat,
};
use crate::app::sieve::{run_sieve, SieveVerdict};
use crate::domain::antibody::AntibodyLedger;
use crate::domain::budget::BudgetAccountant;
use crate::domain::gate::{Disposition, HarnessVerdict, Terminal};
use crate::domain::retinue::employee;
use crate::domain::status::{MathematicalStatus, RejectionClass, ResearchStatus};
use crate::domain::trace::{
    ConversationTurn, LearningCandidate, TraceCallEntry, TraceMetricEntry, TraceRecord,
};
use crate::domain::verification::{ResultProvenance, VerificationRequest};
use crate::symbol_wire::{AntibodyRegistry, Demand};
use crate::SignedGraph;

#[derive(Clone, Debug)]
pub enum RoundRefusal {
    Barn(BarnRefusal),
    Entryway(EntrywayRefusal),
    /// Hella's seat was not admitted, her call failed, or her decision
    /// did not parse. Fail closed: nobody else receives the prompt.
    Hella(String),
    Forge(ForgeRefusal),
    Garden(GardenRefusal),
}

impl fmt::Display for RoundRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ROUND_REFUSAL: {self:?}")
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HellaDecision {
    Work,
    Ignore,
}

impl HellaDecision {
    pub fn as_str(self) -> &'static str {
        match self {
            HellaDecision::Work => "work",
            HellaDecision::Ignore => "ignore",
        }
    }
}

#[derive(Clone, Debug)]
pub struct HellaOutcome {
    pub reply: ModelReply,
    pub decision: HellaDecision,
    pub reason: String,
    pub turn: ConversationTurn,
}

pub struct RoundInput<'a> {
    pub run_id: &'a str,
    /// Prompt family this prompt belongs to; learning candidates mined
    /// from the conversation stay linked to it permanently.
    pub prompt_family: &'a str,
    pub parent_trace_sha256: Option<String>,
    pub envelope: BarnEnvelope,
    pub demand: Option<&'a Demand>,
    pub wire_antibodies: &'a AntibodyRegistry,
    pub hella_seat: &'a Seat,
    pub hella_base_prompt: &'a str,
    pub hella_template_sha256: &'a str,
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
    pub hella: HellaOutcome,
    /// None when Hella ignored the prompt: the Forge never convened.
    pub forge: Option<ForgeOutcome>,
    pub sieve: Option<SieveVerdict>,
    pub garden: Option<GardenOutcome>,
    pub learning_candidates: Vec<LearningCandidate>,
    pub trace: TraceRecord,
    pub narrative: String,
    pub novella: String,
}

/// Parse Hella's routing decision. Mandatory and fail-closed: an
/// unparseable intake stops the round rather than letting the prompt
/// reach anyone else by default.
pub fn parse_hella_decision(text: &str) -> Result<(HellaDecision, String), String> {
    let mut decision = None;
    let mut reason = String::new();
    for line in text.lines() {
        let t = line.trim().trim_start_matches('*').trim();
        if let Some(rest) = t.strip_prefix("HELLA_DECISION:") {
            decision = Some(match rest.trim().to_uppercase().as_str() {
                "WORK" => HellaDecision::Work,
                "IGNORE" => HellaDecision::Ignore,
                other => return Err(format!("unknown HELLA_DECISION {other:?}")),
            });
        }
        if let Some(rest) = t.strip_prefix("HELLA_REASON:") {
            reason = rest.trim().to_string();
        }
    }
    match decision {
        Some(d) => Ok((d, reason)),
        None => Err("Hella turn must carry a HELLA_DECISION: WORK|IGNORE line".to_string()),
    }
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
    let envelope_sha256 = slip.envelope_sha256().to_string();
    let prompt_text = slip.slip_text().to_string();
    let prompt_sha256 = crate::sha256_hex(prompt_text.as_bytes());

    // Hella's seat must be admitted before she receives anything.
    {
        let admitted = slip.admitted_seats();
        let mut routes = vec![input.hella_seat.model_id.clone()];
        routes.extend(input.hella_seat.alternative_model_ids.iter().cloned());
        for route in &routes {
            if admitted.get("hella") != Some(route) && admitted.get("hella_alt") != Some(route) {
                return Err(RoundRefusal::Hella(format!(
                    "hella seat route {route} not admitted by preset"
                )));
            }
        }
        if input.hella_seat.name != "hella" {
            return Err(RoundRefusal::Hella(format!(
                "intake seat must be hella, got {:?}",
                input.hella_seat.name
            )));
        }
    }

    let handoff = receive_slip(
        slip,
        &state_in,
        input.demand,
        input.wire_antibodies,
        input.constructor_base_prompt,
        input.requested_layer,
    )
    .map_err(RoundRefusal::Entryway)?;

    // Hella first: Prompt Geometry + work/ignore routing, before any
    // other employee sees the prompt.
    let geometry = handoff.geometry();
    let hella_prompt = format!(
        "{}\n\n## Prompt Geometry (your instrument)\n- prompt_class: {:?}\n- morphism_type: {:?}\n- entropy: {} ({})\n- structural_coherence: {} ({})\n- decidability: {} ({})\n- novelty: {} ({})\n- intent_clarity: {} ({})\n- hostility: {} ({})\n- fingerprint_sha256: {}\n- prompt_antibody_tags: {:?}\n\n## The prompt\n{}\n\n## Intake instruction\nYou are Hella. You receive every prompt before anyone else. Decide what the house works on and what it ignores. Say why, briefly, in your own voice, then end with exactly:\nHELLA_DECISION: WORK|IGNORE\nHELLA_REASON: <one line>\n",
        input.hella_base_prompt.trim_end(),
        geometry.prompt_class,
        geometry.morphism_type,
        geometry.entropy.value(),
        geometry.entropy.provenance(),
        geometry.structural_coherence.value(),
        geometry.structural_coherence.provenance(),
        geometry.decidability.value(),
        geometry.decidability.provenance(),
        geometry.novelty.value(),
        geometry.novelty.provenance(),
        geometry.intent_clarity.value(),
        geometry.intent_clarity.provenance(),
        geometry.hostility.value(),
        geometry.hostility.provenance(),
        geometry.fingerprint_sha256,
        handoff.prompt_antibody_tags(),
        prompt_text,
    );
    let hella_call = call_employee(
        model,
        input.hella_seat,
        &hella_prompt,
        input.forge_config.retry_limit,
        accountant,
        input.forge_config.call_cost_units,
    )
    .map_err(|e: CallError| RoundRefusal::Hella(format!("hella call failed: {e}")))?;
    let (decision, reason) =
        parse_hella_decision(&hella_call.reply.text).map_err(RoundRefusal::Hella)?;
    let origin = model.execution_origin();
    let hella_emp = employee("hella").expect("hella is in the retinue");
    let hella_turn = ConversationTurn {
        seq: 1,
        speaker_id: "hella".to_string(),
        speaker_name: hella_emp.name.to_string(),
        duty: hella_emp.duty.as_str().to_string(),
        stage: "entryway".to_string(),
        scene: "Hella receives the prompt".to_string(),
        configured_model_key: input.hella_seat.model_id.clone(),
        actual_model_key: hella_call.reply.model_id.clone(),
        actual_provider: hella_call.reply.provider.clone(),
        actual_model_slug: hella_call.reply.model_slug.clone(),
        origin,
        template_sha256: input.hella_template_sha256.to_string(),
        prompt_sha256: crate::sha256_hex(hella_prompt.as_bytes()),
        token_units: hella_call.reply.token_units,
        finish_reason: hella_call.reply.finish_reason.clone(),
        fallback_used: hella_call.fallback_used,
        candidate_refs: Vec::new(),
        text: hella_call.reply.text.clone(),
    };
    let hella = HellaOutcome {
        reply: hella_call.reply,
        decision,
        reason,
        turn: hella_turn.clone(),
    };

    let metrics = vec![
        TraceMetricEntry {
            name: "prompt_class".to_string(),
            provenance: "heuristic".to_string(),
            value: format!("{:?}", geometry.prompt_class),
        },
        TraceMetricEntry {
            name: "geometry_fingerprint_sha256".to_string(),
            provenance: "measured".to_string(),
            value: geometry.fingerprint_sha256.clone(),
        },
    ];

    if decision == HellaDecision::Ignore {
        // The Forge never convenes. The narrative carries Hella's words
        // and the custody record says exactly that.
        let trace = TraceRecord {
            run_id: input.run_id.to_string(),
            round: round_no as u32,
            parent_trace_sha256: input.parent_trace_sha256,
            envelope_sha256,
            state_in_sha256: state_in_sha256.clone(),
            state_out_sha256: state_in_sha256,
            candidate_sha256: crate::sha256_hex(b""),
            candidate_origin: handoff.slip().candidate_origin(),
            evidence_origin: origin,
            checker_name: None,
            claim_digest: None,
            result_provenance: "none".to_string(),
            custody: "HellaIgnored".to_string(),
            calls: vec![TraceCallEntry {
                seat_name: "hella".to_string(),
                model_id: hella.reply.model_id.clone(),
                origin,
                template_sha256: input.hella_template_sha256.to_string(),
                token_units: hella.reply.token_units,
                finish_reason: hella.reply.finish_reason.clone(),
            }],
            metrics,
            opposition_calls: 0,
            distinct_opposer_models: 0,
            valid_counterexamples: 0,
            harness_verdict: HarnessVerdict::None,
            terminal: Terminal::DiagnosticOnly,
            disposition: Disposition::Reject,
            mathematical_status: MathematicalStatus::NotEstablished,
            research_status: ResearchStatus::NotEstablished,
            garden_door: "NotEntered".to_string(),
            antibodies_captured: Vec::new(),
            prompt_sha256,
            prompt_family: input.prompt_family.to_string(),
            hella_decision: decision.as_str().to_string(),
            woland_route: "not_reached".to_string(),
            selected_candidate: None,
            review_routing: Vec::new(),
            conversation: vec![hella_turn],
            learning_candidates: Vec::new(),
            budget: accountant.snapshot(),
            authority_effect: None,
        };
        let narrative = render_narrative(&trace);
        let novella = render_novella(&trace);
        return Ok(RoundOutput {
            hella,
            forge: None,
            sieve: None,
            garden: None,
            learning_candidates: Vec::new(),
            trace,
            narrative,
            novella,
        });
    }

    let no_ext: Option<
        &fn(
            crate::domain::opposition::WitnessKind,
            &str,
        ) -> Result<crate::domain::gate::HarnessVerdict, ()>,
    > = None;
    let mut forge = run_forge(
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

    // Assemble the full conversation: Hella first, then the Forge turns,
    // renumbered in speaking order, template custody filled per speaker.
    let mut conversation = vec![hella_turn];
    for mut t in forge.conversation.drain(..) {
        t.template_sha256 = match t.speaker_id.as_str() {
            "begemot" => input.constructor_template_sha256.to_string(),
            "koroviev" => input.opposer_template_sha256.to_string(),
            "woland" => input.woland_template_sha256.to_string(),
            _ => String::new(),
        };
        conversation.push(t);
    }
    for (i, t) in conversation.iter_mut().enumerate() {
        t.seq = i + 1;
    }
    let learning_candidates =
        mine_learning_candidates(&conversation, &prompt_sha256, input.prompt_family);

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
    for t in &conversation {
        calls.push(TraceCallEntry {
            seat_name: t.speaker_id.clone(),
            model_id: t.actual_model_key.clone(),
            origin: t.origin,
            template_sha256: t.template_sha256.clone(),
            token_units: t.token_units,
            finish_reason: t.finish_reason.clone(),
        });
    }

    let mut metrics = metrics;
    metrics.push(TraceMetricEntry {
        name: "sbe_prompt_purity".to_string(),
        provenance: "heuristic".to_string(),
        value: format!("{:.6}", sieve.prompt_sbe.purity),
    });
    metrics.push(TraceMetricEntry {
        name: "sbe_candidate_purity".to_string(),
        provenance: "heuristic".to_string(),
        value: format!("{:.6}", sieve.candidate_sbe.purity),
    });
    metrics.push(TraceMetricEntry {
        name: "purity_is_not_correctness".to_string(),
        provenance: "measured".to_string(),
        value: sieve.purity_is_not_correctness.to_string(),
    });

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
        opposition_calls: forge.koroviev_sections.len(),
        distinct_opposer_models: forge.distinct_opposer_models,
        valid_counterexamples,
        harness_verdict: sieve.gate.harness_verdict,
        terminal: sieve.gate.terminal,
        disposition: sieve.gate.host_disposition,
        mathematical_status: sieve.status.mathematical_status(),
        research_status: sieve.status.research_status(),
        garden_door: format!("{:?}", garden.door),
        antibodies_captured: captured,
        prompt_sha256,
        prompt_family: input.prompt_family.to_string(),
        hella_decision: decision.as_str().to_string(),
        woland_route: forge.woland_route.as_str().to_string(),
        selected_candidate: Some(forge.selected_candidate),
        review_routing: forge.review_routing.clone(),
        conversation,
        learning_candidates: learning_candidates.clone(),
        budget: accountant.snapshot(),
        authority_effect: None,
    };
    let narrative = render_narrative(&trace);
    let novella = render_novella(&trace);

    Ok(RoundOutput {
        hella,
        forge: Some(forge),
        sieve: Some(sieve),
        garden: Some(garden),
        learning_candidates,
        trace,
        narrative,
        novella,
    })
}
