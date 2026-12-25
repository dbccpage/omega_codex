//! `narrative.md` and `Novella.md`: renderings of the run's actual
//! conversation, derived strictly from one custody-bound `TraceRecord`.
//!
//! The narrative is the story of one cognitive attempt: Hella receives
//! the prompt and reads its geometry, Begemot constructs three
//! candidates, Koroviev opposes them in detail, Woland adjudicates and
//! routes the result. Their actual words live here, speaker-attributed,
//! in order, with the provider/model that actually answered each turn.
//! A summary table pretending to be that conversation is the defect this
//! renderer replaces.
//!
//! Neither rendering is authority: `trace.jsonl` is the sole machine
//! record, narrative elegance mints nothing, and a run whose conversation
//! was never recorded renders as exactly that — no conversation is
//! fabricated after the fact. AuthorityEffect: None.

use crate::domain::trace::{ConversationTurn, TraceRecord};

fn turn_header(t: &ConversationTurn) -> String {
    let fallback = if t.fallback_used {
        format!(
            " (configured `{}`; explicit alternative answered)",
            t.configured_model_key
        )
    } else {
        String::new()
    };
    let refs = if t.candidate_refs.is_empty() {
        String::new()
    } else {
        format!(
            " · candidate {}",
            t.candidate_refs
                .iter()
                .map(|n| n.to_string())
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    format!(
        "#### {}. {} — {} ({}){}\n\n- **Model that answered:** `{}` via `{}` (`{}`){} · origin `{:?}` · {} tokens · finish `{}`\n- **Prompt SHA-256:** `{}` · **Template SHA-256:** `{}`\n\n",
        t.seq,
        t.speaker_name,
        t.scene,
        t.duty,
        refs,
        t.actual_model_slug,
        t.actual_provider,
        t.actual_model_key,
        fallback,
        t.origin,
        t.token_units,
        t.finish_reason,
        t.prompt_sha256,
        if t.template_sha256.is_empty() {
            "(none)"
        } else {
            &t.template_sha256
        },
    )
}

fn render_turns(out: &mut String, trace: &TraceRecord) {
    if trace.conversation.is_empty() {
        out.push_str(
            "> **No conversation was recorded for this run.** The trace carries \
             summary fields only, so there are no employee turns to render. \
             Nothing below invents words nobody said.\n\n",
        );
        return;
    }
    let mut last_scene = "";
    for t in &trace.conversation {
        if t.scene != last_scene {
            out.push_str(&format!("### {}\n\n", t.scene));
            last_scene = &t.scene;
        }
        out.push_str(&turn_header(t));
        out.push_str(t.text.trim_end());
        out.push_str("\n\n");
    }
}

pub fn render_narrative(trace: &TraceRecord) -> String {
    let trace_hash = trace.trace_sha256();
    let mut out = String::new();
    out.push_str(&format!(
        "# Omega Engine — Run `{}` (Round {})\n\n",
        trace.run_id, trace.round
    ));
    out.push_str(&format!(
        "> **Rendered from `trace_sha256={trace_hash}`.** This narrative carries the \
         retinue's actual conversation; `trace.jsonl` is the sole machine record and \
         neither rendering is verification authority. `AuthorityEffect: None`.\n\n"
    ));
    out.push_str(&format!(
        "- **Prompt SHA-256:** `{}`\n- **Prompt family:** `{}`\n- **Hella's decision:** `{}`\n- **Woland's route:** `{}`\n- **Selected candidate:** `{}`\n- **Review routing:** `{}`\n\n",
        trace.prompt_sha256,
        trace.prompt_family,
        trace.hella_decision,
        trace.woland_route,
        trace
            .selected_candidate
            .map(|n| n.to_string())
            .unwrap_or_else(|| "(none)".to_string()),
        if trace.review_routing.is_empty() {
            "(none)".to_string()
        } else {
            trace.review_routing.join(", ")
        },
    ));

    out.push_str("## Act I — Hella Receives the Prompt (Intake & Prompt Geometry)\n\n");
    out.push_str(&format!(
        "- **Envelope SHA-256:** `{}`\n- **State In SHA-256:** `{}`\n- **Candidate Origin:** `{:?}`\n",
        trace.envelope_sha256, trace.state_in_sha256, trace.candidate_origin
    ));
    if !trace.metrics.is_empty() {
        out.push_str("\n| Metric | Provenance | Value |\n|---|---|---|\n");
        for m in &trace.metrics {
            out.push_str(&format!(
                "| `{}` | `{}` | `{}` |\n",
                m.name, m.provenance, m.value
            ));
        }
    }
    out.push('\n');

    out.push_str("## Act II — The Forge Conversation\n\n");
    out.push_str(
        "Begemot constructs three similar candidates; Koroviev opposes each in \
         detail; Woland adjudicates. Their words, in order:\n\n",
    );
    render_turns(&mut out, trace);

    out.push_str("## Act III — Sieve & Host Verification\n\n");
    out.push_str(&format!(
        "- **Candidate SHA-256 (selected):** `{}`\n- **Opposition sections:** {} (one Koroviev, {} model source)\n- **Valid Host-Replayed Counterexamples:** {}\n- **Checker:** `{}`\n- **Claim Digest:** `{}`\n- **Result Provenance:** `{}`\n- **Evidence Origin:** `{:?}`\n- **Harness Verdict:** `{:?}`\n\n",
        trace.candidate_sha256,
        trace.opposition_calls,
        trace.distinct_opposer_models,
        trace.valid_counterexamples,
        trace.checker_name.as_deref().unwrap_or("(none)"),
        trace.claim_digest.as_deref().unwrap_or("(none)"),
        trace.result_provenance,
        trace.evidence_origin,
        trace.harness_verdict,
    ));

    out.push_str("## Act IV — Custody & Safety Gate\n\n");
    out.push_str(&format!(
        "- **Candidate Custody:** `{}`\n- **Terminal:** `{:?}`\n- **Disposition:** `{:?}`\n- **Mathematical Status:** `{:?}`\n- **Research Status:** `{:?}`\n- **AuthorityEffect:** `None`\n\n",
        trace.custody,
        trace.terminal,
        trace.disposition,
        trace.mathematical_status,
        trace.research_status,
    ));

    out.push_str("## Act V — Gardens Door & State Transition\n\n");
    out.push_str(&format!(
        "- **Garden Door:** `{}`\n- **State Out SHA-256:** `{}`\n- **Parent Trace SHA-256:** `{}`\n\n",
        trace.garden_door,
        trace.state_out_sha256,
        trace.parent_trace_sha256.as_deref().unwrap_or("(root)")
    ));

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
    if !trace.calls.is_empty() {
        out.push_str("| Employee | Model key that answered | Origin | Tokens | Finish |\n|---|---|---|---:|---|\n");
        for c in &trace.calls {
            out.push_str(&format!(
                "| `{}` | `{}` | `{:?}` | {} | `{}` |\n",
                c.seat_name, c.model_id, c.origin, c.token_units, c.finish_reason
            ));
        }
        out.push('\n');
    }

    out.push_str("## Act VII — Immune Capture, Antibodies & Operad Candidates\n\n");
    if trace.antibodies_captured.is_empty() {
        out.push_str("- 0 new failure observations captured this round.\n");
    } else {
        for ab in &trace.antibodies_captured {
            out.push_str(&format!("- Captured `{ab}`\n"));
        }
    }
    if trace.learning_candidates.is_empty() {
        out.push_str("- 0 learning candidates mined from this conversation.\n");
    } else {
        out.push_str("\nCandidate lessons from the Forge conversation (candidate-only; nothing promoted or verified):\n\n");
        for c in &trace.learning_candidates {
            out.push_str(&format!(
                "- `{}` {} — prompt family `{}`, source turns {:?}, status `{}`\n",
                c.kind, c.statement, c.prompt_family, c.source_turns, c.status
            ));
        }
    }
    out
}

/// Deterministic novella rendering of the same conversation events:
/// chapters by scene, dialogue as spoken. This is a rendering seam, not
/// a prose generator — no words are added to anyone's mouth, and the
/// richer Novella the house is growing toward will still render from
/// these same custody-bound turns.
pub fn render_novella(trace: &TraceRecord) -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "# Novella — Run `{}` (Round {})\n\n",
        trace.run_id, trace.round
    ));
    out.push_str(&format!(
        "> Rendered from `trace_sha256={}`. The dialogue below is the retinue's \
         actual conversation, chaptered by scene. `AuthorityEffect: None`.\n\n",
        trace.trace_sha256()
    ));
    if trace.conversation.is_empty() {
        out.push_str(
            "No conversation was recorded for this run, so there is no novella \
             to render. The house does not invent dialogue after the fact.\n",
        );
        return out;
    }
    let mut chapter = 0usize;
    let mut last_scene = "";
    for t in &trace.conversation {
        if t.scene != last_scene {
            chapter += 1;
            out.push_str(&format!("## Chapter {} — {}\n\n", chapter, t.scene));
            last_scene = &t.scene;
        }
        out.push_str(&format!("**{}** ({}):\n\n", t.speaker_name, t.duty));
        for line in t.text.trim_end().lines() {
            out.push_str(&format!("> {line}\n"));
        }
        out.push_str(&format!(
            "\n*— answered by `{}` via `{}`.*\n\n",
            t.actual_model_slug, t.actual_provider
        ));
    }
    out.push_str(&format!(
        "## Epilogue — Custody\n\nHella decided `{}`; Woland routed `{}`; terminal `{:?}`; \
         mathematical status `{:?}`; research status `{:?}`. The conversation above \
         is evidence of who said what, never verification of what was said.\n",
        trace.hella_decision,
        trace.woland_route,
        trace.terminal,
        trace.mathematical_status,
        trace.research_status,
    ));
    out
}
