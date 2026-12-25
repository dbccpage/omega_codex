//! 7-Act Narrative renderer derived strictly from one custody-bound `TraceRecord`.
//!
//! Narrative is NEVER authority over trace; it carries an explicit header
//! binding it to `trace_sha256`.
//! AuthorityEffect: None.

use crate::domain::trace::TraceRecord;

pub fn render_narrative(trace: &TraceRecord) -> String {
    let trace_hash = trace.trace_sha256();
    let mut out = String::new();
    out.push_str(&format!(
        "# Omega Engine V0 — Run `{}` (Round {})\n\n",
        trace.run_id, trace.round
    ));
    out.push_str(&format!(
        "> **Rendered from `trace_sha256={trace_hash}`.** Narrative is non-authoritative; \
         `trace.jsonl` is the sole machine record. `AuthorityEffect: None`.\n\n"
    ));

    // Act I: Barn & Entryway
    out.push_str("## Act I — Barn & Entryway (Admission & Perception)\n\n");
    out.push_str(&format!("- **Envelope SHA-256:** `{}`\n", trace.envelope_sha256));
    out.push_str(&format!("- **State In SHA-256:** `{}`\n", trace.state_in_sha256));
    out.push_str(&format!("- **Candidate Origin:** `{:?}`\n", trace.candidate_origin));
    if !trace.metrics.is_empty() {
        out.push_str("\n| Metric | Provenance | Value |\n|---|---|---|\n");
        for m in &trace.metrics {
            out.push_str(&format!("| `{}` | `{}` | `{}` |\n", m.name, m.provenance, m.value));
        }
    }
    out.push('\n');

    // Act II: Forge & Blind Opposition
    out.push_str("## Act II — Forge & Blind Opposition\n\n");
    out.push_str(&format!("- **Candidate SHA-256:** `{}`\n", trace.candidate_sha256));
    out.push_str(&format!("- **Opposition Calls:** {} (distinct opposer models: {})\n", trace.opposition_calls, trace.distinct_opposer_models));
    out.push_str(&format!("- **Valid Host-Replayed Counterexamples:** {}\n\n", trace.valid_counterexamples));
    if !trace.calls.is_empty() {
        out.push_str("| Seat | Model | Origin | Tokens | Finish | Template SHA-256 |\n|---|---|---|---:|---|---|\n");
        for c in &trace.calls {
            out.push_str(&format!(
                "| `{}` | `{}` | `{:?}` | {} | `{}` | `{}` |\n",
                c.seat_name,
                c.model_id,
                c.origin,
                c.token_units,
                c.finish_reason,
                &c.template_sha256[..c.template_sha256.len().min(12)]
            ));
        }
        out.push('\n');
    }

    // Act III: Sieve & Host Verification
    out.push_str("## Act III — Sieve & Host Verification\n\n");
    out.push_str(&format!(
        "- **Checker:** `{}`\n- **Claim Digest:** `{}`\n- **Result Provenance:** `{}`\n- **Evidence Origin:** `{:?}`\n- **Harness Verdict:** `{:?}`\n\n",
        trace.checker_name.as_deref().unwrap_or("(none)"),
        trace.claim_digest.as_deref().unwrap_or("(none)"),
        trace.result_provenance,
        trace.evidence_origin,
        trace.harness_verdict,
    ));

    // Act IV: Custody & Safety Gate
    out.push_str("## Act IV — Custody & Safety Gate\n\n");
    out.push_str(&format!(
        "- **Candidate Custody:** `{}`\n- **Terminal:** `{:?}`\n- **Disposition:** `{:?}`\n- **Mathematical Status:** `{:?}`\n- **Research Status:** `{:?}`\n- **AuthorityEffect:** `None`\n\n",
        trace.custody,
        trace.terminal,
        trace.disposition,
        trace.mathematical_status,
        trace.research_status,
    ));

    // Act V: Gardens Door & State Transition
    out.push_str("## Act V — Gardens Door & State Transition\n\n");
    out.push_str(&format!("- **Garden Door:** `{}`\n", trace.garden_door));
    out.push_str(&format!("- **State Out SHA-256:** `{}`\n", trace.state_out_sha256));
    out.push_str(&format!(
        "- **Parent Trace SHA-256:** `{}`\n\n",
        trace.parent_trace_sha256.as_deref().unwrap_or("(root)")
    ));

    // Act VI: Budget & Custody Accounting
    out.push_str("## Act VI — Budget & Custody Accounting\n\n");
    out.push_str(&format!(
        "- **Calls:** {} / {}\n- **Cost Units:** {} / {} (`{}`)\n- **Token Units:** {} / {}\n\n",
        trace.budget.spent_calls,
        trace.budget.max_calls,
        trace.budget.spent_cost_units,
        trace.budget.max_cost_units,
        trace.budget.cost_unit_kind,
        trace.budget.spent_token_units,
        trace.budget.max_token_units,
    ));

    // Act VII: Immune Capture & Antibody Registry
    out.push_str("## Act VII — Immune Capture & Antibody Registry\n\n");
    if trace.antibodies_captured.is_empty() {
        out.push_str("- 0 new failure observations captured this round.\n");
    } else {
        for ab in &trace.antibodies_captured {
            out.push_str(&format!("- Captured `{ab}`\n"));
        }
    }
    out
}
