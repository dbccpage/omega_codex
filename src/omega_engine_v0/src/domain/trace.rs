//! Custody-bound trace record and canonical JSONL serialization.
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

        format!(
            concat!(
                "{{",
                "\"schema\":\"omega_engine_v0/trace/v1\",",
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
