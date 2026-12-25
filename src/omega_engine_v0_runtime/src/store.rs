//! Atomic run output store (`trace.jsonl`, `narrative.md`, `budget.json`,
//! `antibodies/registry.jsonl`, `antibodies/registry_head.json`).
//! AuthorityEffect: None.

use std::path::Path;

use _v0::app::controller::RoundOutput;
use _v0::domain::antibody::AntibodyLedger;
use _v0::domain::trace::json_escape;

use crate::secrets::{redact_secrets, SecretString};

fn write_atomic(path: &Path, content: &str) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent)
            .map_err(|e| format!("create_dir_all {}: {e}", parent.display()))?;
    }
    let tmp = path.with_extension("tmp");
    std::fs::write(&tmp, content.as_bytes())
        .map_err(|e| format!("write {}: {e}", tmp.display()))?;
    std::fs::rename(&tmp, path).map_err(|e| format!("rename {}: {e}", path.display()))?;
    Ok(())
}

pub fn write_run_artifacts(
    out_dir: &Path,
    output: &RoundOutput,
    ledger: &AntibodyLedger,
    secrets: &[&SecretString],
) -> Result<(), String> {
    let trace_line = redact_secrets(&output.trace.to_canonical_jsonl(), secrets);
    let narrative = redact_secrets(&output.narrative, secrets);
    let b = output.trace.budget;
    let budget_json = format!(
        "{{\"spent_calls\":{},\"max_calls\":{},\"spent_cost_units\":{},\"max_cost_units\":{},\"spent_token_units\":{},\"max_token_units\":{},\"cost_unit_kind\":{},\"authority_effect\":null}}\n",
        b.spent_calls,
        b.max_calls,
        b.spent_cost_units,
        b.max_cost_units,
        b.spent_token_units,
        b.max_token_units,
        json_escape(b.cost_unit_kind),
    );
    write_atomic(&out_dir.join("trace.jsonl"), &format!("{trace_line}\n"))?;
    write_atomic(&out_dir.join("narrative.md"), &narrative)?;
    write_atomic(&out_dir.join("budget.json"), &budget_json)?;

    let mut reg_lines = String::new();
    for e in ledger.entries() {
        let line = format!(
            "{{\"signature_id\":{},\"label\":{},\"frequency\":{},\"lifecycle\":\"{:?}\",\"check\":{},\"constraint_text\":{},\"prev_entry_sha256\":{},\"entry_sha256\":{}}}\n",
            json_escape(&e.signature_id),
            json_escape(&e.label),
            e.frequency,
            e.lifecycle,
            json_escape(e.check.as_str()),
            json_escape(&e.constraint_text),
            json_escape(&e.prev_entry_sha256),
            json_escape(&e.entry_sha256),
        );
        reg_lines.push_str(&redact_secrets(&line, secrets));
    }
    let head = ledger.head();
    let head_json = format!(
        "{{\"entry_count\":{},\"head_sha256\":{}}}\n",
        head.entry_count,
        json_escape(&head.head_sha256)
    );
    let ab_dir = out_dir.join("antibodies");
    write_atomic(&ab_dir.join("registry.jsonl"), &reg_lines)?;
    write_atomic(&ab_dir.join("registry_head.json"), &head_json)?;

    // Preserve full redacted seat replies for human review (non-authoritative).
    let rdir = out_dir.join("replies");
    write_atomic(
        &rdir.join("constructor.md"),
        &redact_secrets(&output.forge.begemot_reply.text, secrets),
    )?;
    for (idx, rep) in output.forge.opposer_replies.iter().enumerate() {
        write_atomic(
            &rdir.join(format!("opposer_{idx}.md")),
            &redact_secrets(&rep.text, secrets),
        )?;
    }
    if let Some(rep) = &output.forge.woland_reply {
        write_atomic(
            &rdir.join("adjudicator.md"),
            &redact_secrets(&rep.text, secrets),
        )?;
    }
    Ok(())
}
