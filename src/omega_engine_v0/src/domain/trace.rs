//! Custody-bound trace record and canonical JSONL serialization.
//!
//! Schema v2 carries the run's actual conversation: every employee turn,
//! in order, with the provider/model that actually answered. `narrative.md`
//! and `Novella.md` are renderings of these same events; neither is
//! authority over this record, and this record is not verification
//! authority either. Historical v1 traces (summary only, no conversation
//! stored) are left as they are: a conversation that was never recorded
//! is not reconstructed after the fact.
//!
//! Pure zero-dependency domain module (no `serde`, no `HashMap`). Every field
//! is emitted in fixed canonical order with RFC-8259 string escaping. The
//! narrative renderer reads exclusively from `TraceRecord`; narrative is never
//! authority over trace.
//! AuthorityEffect: None.

use crate::domain::budget::BudgetSnapshot;
use crate::domain::gate::{Disposition, HarnessVerdict, Terminal};
use crate::domain::status::{ExecutionOrigin, MathematicalStatus, ResearchStatus};
use crate::sha256_hex;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceCallEntry {
    pub seat_name: String,
    pub model_id: String,
    pub origin: ExecutionOrigin,
    pub template_sha256: String,
    pub token_units: u64,
    pub finish_reason: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceMetricEntry {
    pub name: String,
    pub provenance: String, // "measured" | "heuristic" | "unmeasured"
    pub value: String,
}

/// One employee turn in the run's conversation, exactly as spoken.
/// `configured_model_key` is what the roster assigned; `actual_*` is what
/// answered. They differ only when an explicit configured alternative was
/// used after a primary provider failure, and `fallback_used` says so.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConversationTurn {
    pub seq: usize,
    pub speaker_id: String,
    pub speaker_name: String,
    pub duty: String,
    pub stage: String,
    pub scene: String,
    pub configured_model_key: String,
    pub actual_model_key: String,
    pub actual_provider: String,
    pub actual_model_slug: String,
    pub origin: ExecutionOrigin,
    pub template_sha256: String,
    pub prompt_sha256: String,
    pub token_units: u64,
    pub finish_reason: String,
    pub fallback_used: bool,
    /// Candidate indices this turn speaks about (1-based; empty if none).
    pub candidate_refs: Vec<usize>,
    pub text: String,
}

/// A candidate lesson mined from the Forge conversation. Candidates only:
/// nothing here is promoted, verified, or injected until a later,
/// separately-authorized consolidation. Permanently linked to the prompt,
/// its family, and the conversation turns it came from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LearningCandidate {
    /// skill | rule | antiskill | antirule | antipattern | helpful_pattern
    pub kind: String,
    pub statement: String,
    pub prompt_sha256: String,
    pub prompt_family: String,
    pub source_turns: Vec<usize>,
    /// Always "candidate_only" in this slice.
    pub status: String,
    pub authority_effect: Option<()>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceRecord {
    pub run_id: String,
    pub round: u32,
    pub parent_trace_sha256: Option<String>,
    pub envelope_sha256: String,
    pub state_in_sha256: String,
    pub state_out_sha256: String,
    pub candidate_sha256: String,
    pub candidate_origin: ExecutionOrigin,
    pub evidence_origin: ExecutionOrigin,
    pub checker_name: Option<String>,
    pub claim_digest: Option<String>,
    pub result_provenance: String,
    pub custody: String,
    pub calls: Vec<TraceCallEntry>,
    pub metrics: Vec<TraceMetricEntry>,
    pub opposition_calls: usize,
    pub distinct_opposer_models: usize,
    pub valid_counterexamples: usize,
    pub harness_verdict: HarnessVerdict,
    pub terminal: Terminal,
    pub disposition: Disposition,
    pub mathematical_status: MathematicalStatus,
    pub research_status: ResearchStatus,
    pub garden_door: String,
    pub antibodies_captured: Vec<String>,
    pub prompt_sha256: String,
    pub prompt_family: String,
    /// Hella's routing decision: "work" | "ignore".
    pub hella_decision: String,
    /// Woland's route: "continue" | "revise" | "master_review" | "stop" | "not_reached".
    pub woland_route: String,
    pub selected_candidate: Option<usize>,
    /// Review routing when Woland sends the result onward; empty otherwise.
    pub review_routing: Vec<String>,
    pub conversation: Vec<ConversationTurn>,
    pub learning_candidates: Vec<LearningCandidate>,
    pub budget: BudgetSnapshot,
    pub authority_effect: Option<()>,
}

pub fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn opt_str(v: &Option<String>) -> String {
    match v {
        Some(s) => json_escape(s),
        None => "null".to_string(),
    }
}

fn origin_str(o: ExecutionOrigin) -> &'static str {
    match o {
        ExecutionOrigin::Synthetic => "synthetic",
        ExecutionOrigin::Live => "live",
        ExecutionOrigin::Host => "host",
    }
}

impl TraceRecord {
    /// Deterministic single-line JSON (JSONL row). Fixed field order.
    pub fn to_canonical_jsonl(&self) -> String {
        let mut calls_json = String::from("[");
        for (i, c) in self.calls.iter().enumerate() {
            if i > 0 {
                calls_json.push(',');
            }
            calls_json.push_str(&format!(
                "{{\"seat_name\":{},\"model_id\":{},\"origin\":{},\"template_sha256\":{},\"token_units\":{},\"finish_reason\":{}}}",
                json_escape(&c.seat_name),
                json_escape(&c.model_id),
                json_escape(origin_str(c.origin)),
                json_escape(&c.template_sha256),
                c.token_units,
                json_escape(&c.finish_reason),
            ));
        }
        calls_json.push(']');

        let mut metrics_json = String::from("[");
        for (i, m) in self.metrics.iter().enumerate() {
            if i > 0 {
                metrics_json.push(',');
            }
            metrics_json.push_str(&format!(
                "{{\"name\":{},\"provenance\":{},\"value\":{}}}",
                json_escape(&m.name),
                json_escape(&m.provenance),
                json_escape(&m.value),
            ));
        }
        metrics_json.push(']');

        let mut abs_json = String::from("[");
        for (i, a) in self.antibodies_captured.iter().enumerate() {
            if i > 0 {
                abs_json.push(',');
            }
            abs_json.push_str(&json_escape(a));
        }
        abs_json.push(']');

        let mut conv_json = String::from("[");
        for (i, t) in self.conversation.iter().enumerate() {
            if i > 0 {
                conv_json.push(',');
            }
            let refs: Vec<String> = t.candidate_refs.iter().map(|n| n.to_string()).collect();
            conv_json.push_str(&format!(
                "{{\"seq\":{},\"speaker_id\":{},\"speaker_name\":{},\"duty\":{},\"stage\":{},\"scene\":{},\"configured_model_key\":{},\"actual_model_key\":{},\"actual_provider\":{},\"actual_model_slug\":{},\"origin\":{},\"template_sha256\":{},\"prompt_sha256\":{},\"token_units\":{},\"finish_reason\":{},\"fallback_used\":{},\"candidate_refs\":[{}],\"text\":{}}}",
                t.seq,
                json_escape(&t.speaker_id),
                json_escape(&t.speaker_name),
                json_escape(&t.duty),
                json_escape(&t.stage),
                json_escape(&t.scene),
                json_escape(&t.configured_model_key),
                json_escape(&t.actual_model_key),
                json_escape(&t.actual_provider),
                json_escape(&t.actual_model_slug),
                json_escape(origin_str(t.origin)),
                json_escape(&t.template_sha256),
                json_escape(&t.prompt_sha256),
                t.token_units,
                json_escape(&t.finish_reason),
                t.fallback_used,
                refs.join(","),
                json_escape(&t.text),
            ));
        }
        conv_json.push(']');

        let mut learn_json = String::from("[");
        for (i, c) in self.learning_candidates.iter().enumerate() {
            if i > 0 {
                learn_json.push(',');
            }
            let turns: Vec<String> = c.source_turns.iter().map(|n| n.to_string()).collect();
            learn_json.push_str(&format!(
                "{{\"kind\":{},\"statement\":{},\"prompt_sha256\":{},\"prompt_family\":{},\"source_turns\":[{}],\"status\":{},\"authority_effect\":null}}",
                json_escape(&c.kind),
                json_escape(&c.statement),
                json_escape(&c.prompt_sha256),
                json_escape(&c.prompt_family),
                turns.join(","),
                json_escape(&c.status),
            ));
        }
        learn_json.push(']');

        let routing_json = format!(
            "[{}]",
            self.review_routing
                .iter()
                .map(|r| json_escape(r))
                .collect::<Vec<_>>()
                .join(",")
        );
        let selected_json = match self.selected_candidate {
            Some(n) => n.to_string(),
            None => "null".to_string(),
        };

        format!(
            concat!(
                "{{",
                "\"schema\":\"omega_engine_v0/trace/v2\",",
                "\"run_id\":{},",
                "\"round\":{},",
                "\"parent_trace_sha256\":{},",
                "\"envelope_sha256\":{},",
                "\"state_in_sha256\":{},",
                "\"state_out_sha256\":{},",
                "\"candidate_sha256\":{},",
                "\"candidate_origin\":{},",
                "\"evidence_origin\":{},",
                "\"checker_name\":{},",
                "\"claim_digest\":{},",
                "\"result_provenance\":{},",
                "\"custody\":{},",
                "\"calls\":{},",
                "\"metrics\":{},",
                "\"opposition_calls\":{},",
                "\"distinct_opposer_models\":{},",
                "\"valid_counterexamples\":{},",
                "\"harness_verdict\":{},",
                "\"terminal\":{},",
                "\"disposition\":{},",
                "\"mathematical_status\":{},",
                "\"research_status\":{},",
                "\"garden_door\":{},",
                "\"antibodies_captured\":{},",
                "\"prompt_sha256\":{},",
                "\"prompt_family\":{},",
                "\"hella_decision\":{},",
                "\"woland_route\":{},",
                "\"selected_candidate\":{},",
                "\"review_routing\":{},",
                "\"conversation\":{},",
                "\"learning_candidates\":{},",
                "\"budget\":{{\"spent_calls\":{},\"spent_cost_units\":{},\"spent_token_units\":{},\"max_calls\":{},\"max_cost_units\":{},\"max_token_units\":{},\"cost_unit_kind\":{}}},",
                "\"authority_effect\":null",
                "}}"
            ),
            json_escape(&self.run_id),
            self.round,
            opt_str(&self.parent_trace_sha256),
            json_escape(&self.envelope_sha256),
            json_escape(&self.state_in_sha256),
            json_escape(&self.state_out_sha256),
            json_escape(&self.candidate_sha256),
            json_escape(origin_str(self.candidate_origin)),
            json_escape(origin_str(self.evidence_origin)),
            opt_str(&self.checker_name),
            opt_str(&self.claim_digest),
            json_escape(&self.result_provenance),
            json_escape(&self.custody),
            calls_json,
            metrics_json,
            self.opposition_calls,
            self.distinct_opposer_models,
            self.valid_counterexamples,
            json_escape(&format!("{:?}", self.harness_verdict)),
            json_escape(&format!("{:?}", self.terminal)),
            json_escape(&format!("{:?}", self.disposition)),
            json_escape(&format!("{:?}", self.mathematical_status)),
            json_escape(&format!("{:?}", self.research_status)),
            json_escape(&self.garden_door),
            abs_json,
            json_escape(&self.prompt_sha256),
            json_escape(&self.prompt_family),
            json_escape(&self.hella_decision),
            json_escape(&self.woland_route),
            selected_json,
            routing_json,
            conv_json,
            learn_json,
            self.budget.spent_calls,
            self.budget.spent_cost_units,
            self.budget.spent_token_units,
            self.budget.max_calls,
            self.budget.max_cost_units,
            self.budget.max_token_units,
            json_escape(self.budget.cost_unit_kind),
        )
    }

    pub fn trace_sha256(&self) -> String {
        sha256_hex(self.to_canonical_jsonl().as_bytes())
    }
}
