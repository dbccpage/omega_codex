use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fs::File;
use std::io::{BufRead, BufReader, Write};
use std::path::Path;

#[derive(Debug, Deserialize)]
struct TraceEntry {
    run_id: String,
    fingerprint: Option<String>,
    verdict: VerdictMetadata,
    monkey_outputs: Option<Vec<MonkeySnippet>>,
}

#[derive(Debug, Deserialize)]
struct VerdictMetadata {
    verdict: String,
    reason: Option<String>,
}

#[derive(Debug, Deserialize)]
struct MonkeySnippet {
    snippet: String,
}

#[derive(Debug, Deserialize)]
struct AbadonnaCrystallization {
    run_id: Option<String>,
    proof_strategy: Option<String>,
    concrete_fixes: Option<Vec<String>>,
    structural_notes: Option<String>,
}

#[derive(Debug, Serialize)]
struct DpoPair {
    fingerprint: String,
    prompt_hash: String,
    chosen_run_id: String,
    chosen_code: String,
    rejected_run_id: String,
    rejected_code: String,
    synthetic_feedback: String,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    println!("Starting DPO Data Extraction Pipeline (POC)...");

    let workspace_root =
        Path::new(&std::env::var("CARGO_MANIFEST_DIR").unwrap_or_else(|_| ".".to_string()))
            .join("..");
    let trace_path = workspace_root.join(".intelligence/.knowledge/unified_oe_trace.jsonl");
    let abadonna_path =
        workspace_root.join(".intelligence/.knowledge/pontius_pilate_crystallizations.jsonl");
    let out_path = workspace_root.join(".intelligence/.knowledge/dpo_pairs.jsonl");

    let mut traces_by_fingerprint: HashMap<String, Vec<TraceEntry>> = HashMap::new();

    // 1. Gather traces
    if trace_path.exists() {
        let file = File::open(&trace_path)?;
        for line in BufReader::new(file).lines() {
            let line = line?;
            if let Ok(entry) = serde_json::from_str::<TraceEntry>(&line) {
                if let Some(fp) = &entry.fingerprint {
                    traces_by_fingerprint
                        .entry(fp.clone())
                        .or_default()
                        .push(entry);
                }
            }
        }
        println!(
            "Loaded traces for {} unique prompts.",
            traces_by_fingerprint.len()
        );
    } else {
        println!("Trace file not found at: {:?}", trace_path);
    }

    // 2. Gather Abadonna rationales
    let mut abadonna_rationales: HashMap<String, AbadonnaCrystallization> = HashMap::new();
    if abadonna_path.exists() {
        let file = File::open(&abadonna_path)?;
        for line in BufReader::new(file).lines() {
            let line = line?;
            if let Ok(entry) = serde_json::from_str::<AbadonnaCrystallization>(&line) {
                if let Some(run_id) = &entry.run_id {
                    abadonna_rationales.insert(run_id.clone(), entry);
                }
            }
        }
        println!(
            "Loaded {} Abadonna crystallizations.",
            abadonna_rationales.len()
        );
    }

    // 3. Extract DPO Pairs
    let mut pairs = Vec::new();

    for (fingerprint, entries) in traces_by_fingerprint {
        let mut chosen = None;
        let mut rejected = None;

        for entry in &entries {
            if entry.verdict.verdict == "PROMOTED" {
                chosen = Some(entry);
            } else if entry.verdict.verdict == "COMPOSTED" {
                // Prefer composted runs that have Abadonna feedback
                if abadonna_rationales.contains_key(&entry.run_id) {
                    rejected = Some(entry);
                } else if rejected.is_none() {
                    rejected = Some(entry);
                }
            }
        }

        if let (Some(c), Some(r)) = (chosen, rejected) {
            let mut synthetic_feedback = String::new();
            if let Some(h) = abadonna_rationales.get(&r.run_id) {
                synthetic_feedback.push_str(&format!(
                    "Strategy: {}\n",
                    h.proof_strategy.as_deref().unwrap_or("None")
                ));
                if let Some(fixes) = &h.concrete_fixes {
                    synthetic_feedback.push_str(&format!("Fixes: {:?}\n", fixes));
                }
                synthetic_feedback.push_str(&format!(
                    "Structural Notes: {}\n",
                    h.structural_notes.as_deref().unwrap_or("None")
                ));
            } else {
                synthetic_feedback.push_str(
                    &r.verdict
                        .reason
                        .clone()
                        .unwrap_or_else(|| "Failed structural requirements.".to_string()),
                );
            }

            // In local/POC mode, we extract traces from snippets. Real mode will read .compost/ .rs files and ascent/lambdas/.
            let chosen_code = "fn dummy_chosen() {} // (Placeholder for PROMOTED code)".to_string();
            let rejected_snippet = r
                .monkey_outputs
                .as_ref()
                .and_then(|outputs| outputs.first().map(|o| o.snippet.clone()))
                .unwrap_or_else(|| "fn dummy_rejected() {}".to_string());

            pairs.push(DpoPair {
                fingerprint: fingerprint.clone(),
                prompt_hash: fingerprint,
                chosen_run_id: c.run_id.clone(),
                chosen_code,
                rejected_run_id: r.run_id.clone(),
                rejected_code: rejected_snippet,
                synthetic_feedback,
            });
        }
    }

    println!("Extracted {} DPO pairs.", pairs.len());

    if !pairs.is_empty() {
        let mut out_file = File::create(&out_path)?;
        for pair in pairs {
            writeln!(out_file, "{}", serde_json::to_string(&pair)?)?;
        }
        println!("Wrote DPO dataset to {:?}", out_path);
    } else {
        println!("No DPO pairs found. (Need both PROMOTED and COMPOSTED runs for the same prompt fingerprint).");
    }

    Ok(())
}
