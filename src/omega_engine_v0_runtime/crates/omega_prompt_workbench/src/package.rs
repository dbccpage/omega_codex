//! The package: a deterministic stored ZIP of plain files, a manifest with a
//! sha256 per file, and a START_HERE.md for a reader who has never seen the
//! workbench. Fail closed: a secret-shaped string in any file refuses the
//! package. Never contains keys, tokens, environment, user ids or other runs.
//! AuthorityEffect: None.

use crate::check::planned_checks;
use crate::prepare::Run;
use crate::receipt::receipt;
use crate::util::{canonical_file_bytes, secret_shapes, sha256_hex};
use crate::{refuse, zip, PACKAGE_SCHEMA};
use base64::Engine as _;
use omega_symbol_game_runtime::refusal::Refusal;
use serde_json::{json, Value};

#[derive(Debug, Clone)]
pub struct Package {
    /// Every file in the archive, including `manifest.json`, sorted by name.
    pub files: Vec<(String, Vec<u8>)>,
    pub manifest: Value,
    pub zip: Vec<u8>,
}

impl Package {
    pub fn zip_base64(&self) -> String {
        base64::engine::general_purpose::STANDARD.encode(&self.zip)
    }

    pub fn manifest_value(&self) -> &Value {
        &self.manifest
    }

    pub fn file(&self, name: &str) -> Option<&[u8]> {
        self.files
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, d)| d.as_slice())
    }
}

fn start_here(run: &Run) -> String {
    let family = if run.is_procurement() {
        "a procurement comparison (quantity, options with prices and delivery days, budget, deadline)"
    } else {
        "a general task"
    };
    let reply_line = match &run.checks {
        Some(c) => format!(
            "A reply was checked (origin: {}). {}\nSee `checks.json` for each check and `response.json` for the reply exactly as received.",
            c.origin, c.summary_text
        ),
        None => "No reply has been checked yet, so there is no `response.json` and `checks.json` only lists the checks that are planned. Nothing about any answer was measured.".to_owned(),
    };
    let edited = if run.edited.is_some() {
        "- `edited_prompt.txt`: a COPY of your prompt with the proposed edits added. `original_prompt.txt` is your prompt exactly as you wrote it and was never changed. The edits are listed in `operators.json`.\n"
    } else {
        ""
    };
    let revision = if run.revision.is_some() {
        "- `revision_prompt.txt`: proposed revision to review and copy. The evidence, hashes and candidate lineage are in `workflow.json`; it is separate from the compiled prompt and reply checks.\n"
    } else {
        ""
    };
    let response = if run.checks.is_some() {
        "- `response.json`: the reply that was checked, exactly as received, with any fields the checker did not recognise set aside. It is text to read. Nothing in it was run or obeyed.\n"
    } else {
        ""
    };
    let result = format!(
        "# Start here\n\nThis folder is a record of one session in the Anomalon PFP Prompt Workbench. It was made without calling any model unless `receipt.json` says a model reply was used. Nothing in this folder gives anyone permission to buy, send, sign or act.\n\n## What happened\n\nYour prompt was read as {family}. The workbench chose that on its own and said why in `workflow.json`.\n\n{reply_line}\n\n## The files, in the order to read them\n\n- `original_prompt.txt`: your prompt exactly as you wrote it.\n{edited}- `portable_prompt.md`: a ready-to-paste prompt for any chat product. If your product has two boxes (system and message), the file says which part goes where.\n- `system_prompt.txt` and `user_prompt.txt`: the same prompt split into the two parts.\n- `evaluator_prompts.md`: optional text for asking a second, separate model to review an answer. It was NOT run.\n- `workflow.json`: the steps, which ones ran and which did not, the facts read from your prompt with the byte positions they came from, and the response contract.\n- `operators.json`: the operations that shaped the prompt, in plain words, and any edits applied to the copy.\n- `assumptions.json`: what the workbench does not know about your task, and what the reply assumed.\n- `checks.json`: each check, what it tested, and whether it was Accepted, Rejected or NotMeasured.\n{response}- `quantum.json`: a numerical reading of how the words in the prompt are spread. It describes word structure. It is not a measure of quality or meaning.\n- `receipt.json`: the host's own record of the run. Only the host writes it.\n- `manifest.json`: the sha256 of every other file, so you can tell whether a file has changed.\n\n## How to read the checks\n\nA check names one property, for example \"quantity times unit price equals the quoted subtotal\". Accepted means that property held for this reply. Rejected means it did not. NotMeasured means no check exists for that property, so nothing was learned. Accepted checks do not show the whole answer is right. They show only what each check says.\n\n## What this record does not establish\n\n- That the recommendation is correct, safe or best.\n- That any price, stock level or delivery date is real.\n- That anyone approved anything.\n\n## What to do next\n\n1. Read `portable_prompt.md`.\n2. Paste it into a chat product of your choice and read the reply yourself.\n3. If you want the host to check a reply, paste it into the Workbench \"Check\" tab.\n4. Keep this folder with the decision it informed, together with the fact that you, not the workbench, made the decision.\n"
    );
    result.replacen(
        "- `portable_prompt.md`:",
        &format!("{revision}- `portable_prompt.md`:"),
        1,
    )
}

fn json_file(v: &Value) -> Vec<u8> {
    canonical_file_bytes(v)
}

fn evaluator_md(run: &Run) -> String {
    format!(
        "# Evaluator prompts (NOT RUN)\n\n{}\n\nThe two parts below are copy-ready. Replace the two bracketed slots in Part 2 with the candidate reply and with the contents of `checks.json` (or the words \"no host check was run\") before using them.\n\n## Part 1: system\n\n{}\n\n## Part 2: user\n\n{}\n",
        run.evaluator.note, run.evaluator.system, run.evaluator.user
    )
}

fn operators_json(run: &Run) -> Value {
    json!({
        "authority_effect": "None",
        "selected_operations": run.selected_ops,
        "healthy_operations_applied": run.applied_healthy,
        "edit": run.edited.as_ref().map(|e| json!({
            "rule": e.rule, "edited_sha256": e.sha256, "diffs": e.diffs,
        })),
        "witnessed_anti_patterns": run.operads["witnesses"],
        "operations_proposed_by_the_catalogue": run.operads["operations"],
        "residual_statement": run.residual_statement,
        "residual_delta": run.residual_delta,
        "lineage": run.lineage.iter().zip(&run.lineage_node_ids).map(|(n, id)| json!({
            "node_id": id, "parent_id": n.parent_id, "relation": n.relation, "prompt_digest": n.prompt_digest,
        })).collect::<Vec<_>>(),
    })
}

fn assumptions_json(run: &Run) -> Value {
    json!({
        "authority_effect": "None",
        "statement": "These are the things the workbench does not know about your task. It does not understand language; it reads patterns in your text.",
        "host_declared_unresolved": if run.is_procurement() && run.family.comparison().is_none() { json!([]) } else { json!(run.unresolved) },
        "fallback_probe_candidates_not_a_verified_unknown_set": if run.is_procurement() && run.family.comparison().is_none() { json!(run.unresolved) } else { json!([]) },
        "facts_recognized_by_bounded_text_patterns": run.probes.iter().filter(|p| p.status == "supplied_by_pattern").collect::<Vec<_>>(),
        "topics_the_request_mentions_but_the_host_does_not_interpret": run.probes.iter().filter(|p| p.status == "seed_mentions_topic").collect::<Vec<_>>(),
        "extraction_notes": run.family.notes,
        "reply_assumptions": run.checks.as_ref().and_then(|c| c.typed_answer.as_ref()).map(|t| t["assumptions"].clone()),
        "reply_unresolved": run.checks.as_ref().and_then(|c| c.typed_answer.as_ref()).map(|t| t["unresolved"].clone()),
    })
}

fn checks_json(run: &Run) -> Value {
    match &run.checks {
        Some(c) => serde_json::to_value(c).unwrap_or(Value::Null),
        None => json!({
            "status": "not_run",
            "reason": "no reply has been checked for this run",
            "authority_effect": "None",
            "planned_checks": planned_checks(run).into_iter().map(|(id, kind, predicate)| json!({
                "check_id": id, "evaluator_kind": kind, "predicate": predicate,
            })).collect::<Vec<_>>(),
        }),
    }
}

fn response_json(run: &Run) -> Option<Value> {
    let c = run.checks.as_ref()?;
    Some(json!({
        "authority_effect": "None",
        "origin": c.origin,
        "fixture": c.fixture,
        "served_by": c.served_by,
        "requested_model": c.requested_model,
        "raw_reply": c.raw_reply,
        "raw_reply_sha256": c.raw_reply_sha256,
        "normalization": c.normalization,
        "typed_answer": c.typed_answer,
        "ignored_fields": c.ignored_fields,
        "note": "This is text a model or a person wrote. Nothing in it was run, followed or obeyed. Fields the checker did not recognise are under ignored_fields and were never read.",
    }))
}

fn workflow_json(run: &Run) -> Value {
    let wire = run.to_wire_value();
    json!({
        "authority_effect": "None",
        "run_id": run.run_id,
        "parent_run": run.parent_run,
        "mode_requested": run.mode_requested,
        "mode_granted": run.mode_granted,
        "mode_reason": run.mode_reason,
        "family": wire["family"],
        "binding": wire["binding"],
        "contract": run.contract,
        "forge": run.forge,
        "revision": run.revision,
        "stages": run.stages,
        "evaluator": {"status": run.evaluator.status, "note": run.evaluator.note},
        "wire_form": {"system": run.wire.system, "user": run.wire.user, "binding": run.wire.binding},
    })
}

/// Build the package for a run. Deterministic: the same run gives the same bytes.
pub fn package(run: &Run) -> Result<Package, Refusal> {
    let mut files: Vec<(String, Vec<u8>)> = vec![
        ("START_HERE.md".into(), start_here(run).into_bytes()),
        (
            "original_prompt.txt".into(),
            run.seed_text.clone().into_bytes(),
        ),
        (
            "system_prompt.txt".into(),
            run.prompts.system.clone().into_bytes(),
        ),
        (
            "user_prompt.txt".into(),
            run.prompts.user.clone().into_bytes(),
        ),
        (
            "portable_prompt.md".into(),
            run.prompts.portable.clone().into_bytes(),
        ),
        (
            "evaluator_prompts.md".into(),
            evaluator_md(run).into_bytes(),
        ),
        ("workflow.json".into(), json_file(&workflow_json(run))),
        ("operators.json".into(), json_file(&operators_json(run))),
        ("assumptions.json".into(), json_file(&assumptions_json(run))),
        ("checks.json".into(), json_file(&checks_json(run))),
        (
            "quantum.json".into(),
            json_file(&if run.quantum.is_null() {
                json!({"status": "NOT_COMPUTED", "authority_effect": "None"})
            } else {
                run.quantum.clone()
            }),
        ),
        ("receipt.json".into(), json_file(&receipt(run))),
    ];
    if let Some(e) = &run.edited {
        files.push(("edited_prompt.txt".into(), e.text.clone().into_bytes()));
    }
    if let Some(revision) = &run.revision {
        files.push((
            "revision_prompt.txt".into(),
            revision.text.as_bytes().to_vec(),
        ));
    }
    if let Some(r) = response_json(run) {
        files.push(("response.json".into(), json_file(&r)));
    }
    // Fail closed on anything secret-shaped, in every file, before any byte leaves.
    for (name, data) in &files {
        let shapes = secret_shapes(&String::from_utf8_lossy(data));
        if !shapes.is_empty() {
            return Err(refuse(
                "PACKAGE_SECRET_REFUSED",
                format!(
                    "{name} contains text shaped like a secret ({}); the package was not built",
                    shapes.join(", ")
                ),
            ));
        }
    }
    files.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    let listing: Vec<Value> = files
        .iter()
        .map(|(n, d)| json!({"name": n, "sha256": sha256_hex(d), "bytes": d.len()}))
        .collect();
    let manifest = json!({
        "schema_version": PACKAGE_SCHEMA,
        "authority_effect": "None",
        "run_id": run.run_id,
        "created_at": run.prepared_at,
        "files": listing,
        "versions": {
            "crate": env!("CARGO_PKG_VERSION"),
            "engine": run.engine_version,
            "catalogs": run.catalog_versions,
            "run_schema": crate::RUN_SCHEMA,
        },
        "note": "Lists every file in the archive except manifest.json. Keys, tokens, environment values, user ids and other runs are never included.",
    });
    let manifest_bytes = json_file(&manifest);
    let shapes = secret_shapes(&String::from_utf8_lossy(&manifest_bytes));
    if !shapes.is_empty() {
        return Err(refuse(
            "PACKAGE_SECRET_REFUSED",
            "manifest.json contained a secret-shaped string; the package was not built",
        ));
    }
    files.push(("manifest.json".into(), manifest_bytes));
    files.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    let zip = zip::build(&files)?;
    Ok(Package {
        files,
        manifest,
        zip,
    })
}
