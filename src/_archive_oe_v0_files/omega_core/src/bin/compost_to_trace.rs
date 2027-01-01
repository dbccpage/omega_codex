//! Converts legacy compost files (.compost/*.json) into unified_oe_trace.jsonl
//!
//! The compost files come from the old Python pipeline. This converter reads them
//! and writes EpistemicTrace-shaped JSONL records that the MotifMiner can consume.
//!
//! Usage:
//!   cargo run --bin compost_to_trace -- --compost-dir .compost --output unified_oe_trace.jsonl

use std::fs;
use std::io::Write;
use std::path::PathBuf;

use serde::{Deserialize, Serialize};

// Compost file schema (from the Python pipeline)
#[allow(dead_code)]
#[derive(Debug, Deserialize)]
struct CompostFile {
    original_file: Option<String>,
    composted_at: Option<String>,
    run_id: Option<String>,
    fingerprint: Option<String>,
    #[serde(default)]
    failure_categories: Vec<String>,
    verdict: Option<CompostVerdict>,
    perception: Option<CompostPerception>,
    sbe: Option<serde_json::Value>,
}

#[allow(dead_code)]
#[derive(Debug, Deserialize)]
struct CompostVerdict {
    verdict: Option<String>,
    epistemic_value: Option<f64>,
    quality: Option<f64>,
    reason: Option<String>,
}

#[allow(dead_code)]
#[derive(Debug, Deserialize)]
struct CompostPerception {
    prompt_class: Option<String>,
    morphism_type: Option<String>,
    entropy: Option<f64>,
    coherence: Option<f64>,
    decidability: Option<f64>,
    hostility: Option<f64>,
}

// Minimal EpistemicTrace-shaped output for the MotifMiner
// (Only the fields MotifMiner actually reads)
#[derive(Debug, Serialize)]
struct TraceRecord {
    morphism_id: String,
    problem_id: String,
    geometry: TraceGeometry,
    rounds: Vec<serde_json::Value>,
    raw_phases: Vec<serde_json::Value>,
    outcome: TraceOutcome,
    failure_patterns: Vec<String>,
}

#[derive(Debug, Serialize)]
struct TraceGeometry {
    entropy: f64,
    coherence: f64,
    cost: f64,
}

#[derive(Debug, Serialize)]
struct TraceOutcome {
    verdict: String,
    alerts: Vec<TraceAlert>,
}

#[derive(Debug, Serialize)]
struct TraceAlert {
    detector: String,
    severity: f64,
    evidence: String,
    historical_context: String,
    round: u8,
    lambda_subgraph: Option<String>,
}

fn main() {
    let args: Vec<String> = std::env::args().collect();

    let mut compost_dir = PathBuf::from(".compost");
    let mut output_path = PathBuf::from("unified_oe_trace.jsonl");

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--compost-dir" => {
                i += 1;
                if i < args.len() {
                    compost_dir = PathBuf::from(&args[i]);
                }
            }
            "--output" => {
                i += 1;
                if i < args.len() {
                    output_path = PathBuf::from(&args[i]);
                }
            }
            "--help" | "-h" => {
                println!("Usage: compost_to_trace [--compost-dir DIR] [--output FILE]");
                return;
            }
            _ => {}
        }
        i += 1;
    }

    println!("Reading compost from: {}", compost_dir.display());
    println!("Writing traces to:    {}", output_path.display());

    let entries = match fs::read_dir(&compost_dir) {
        Ok(e) => e,
        Err(e) => {
            eprintln!("Cannot read {}: {}", compost_dir.display(), e);
            std::process::exit(1);
        }
    };

    let mut out = fs::File::create(&output_path).expect("Cannot create output file");
    let mut count = 0;

    for entry in entries {
        let entry = match entry {
            Ok(e) => e,
            Err(_) => continue,
        };
        let path = entry.path();
        if path.extension().and_then(|s| s.to_str()) != Some("json") {
            continue;
        }

        let content = match fs::read_to_string(&path) {
            Ok(c) => c,
            Err(_) => continue,
        };

        let compost: CompostFile = match serde_json::from_str(&content) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("  Skip {}: {}", path.display(), e);
                continue;
            }
        };

        let trace = convert_compost(&compost, &path);
        if let Ok(json) = serde_json::to_string(&trace) {
            writeln!(out, "{}", json).ok();
            count += 1;
        }
    }

    println!("Converted {} compost files to EpistemicTrace JSONL.", count);
}

fn convert_compost(c: &CompostFile, path: &std::path::Path) -> TraceRecord {
    let perception = c.perception.as_ref();
    let verdict = c.verdict.as_ref();
    let file_stem = path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("unknown");

    // Build alerts from failure_categories
    let alerts: Vec<TraceAlert> = c
        .failure_categories
        .iter()
        .map(|cat| {
            // Map Python failure categories to trap detector names
            let detector = match cat.as_str() {
                "NO_CODE" => "ImperativeCodeFallback",
                "FORMAT_VIOLATION" => "CategoryTheoryLexiconViolation",
                "sorry_used" => "TautologicalLemma",
                "incomplete_proof" => "TextbookRegression",
                "type_error" => "DimensionalAbstractionDrift",
                "missing_import" => "HiddenBoundaryCondition",
                _ => "ConceptualAttractorLoop",
            };

            // Generate a lambda_subgraph from the failure pattern.
            // This is the key field the MotifMiner uses to identify recurring patterns.
            let subgraph = format!(
                "COMPOST→{}→{}",
                cat,
                verdict
                    .and_then(|v| v.reason.as_deref())
                    .unwrap_or("unknown")
            );

            TraceAlert {
                detector: detector.to_string(),
                severity: 0.8,
                evidence: cat.clone(),
                historical_context: verdict.and_then(|v| v.reason.clone()).unwrap_or_default(),
                round: 1,
                lambda_subgraph: Some(subgraph),
            }
        })
        .collect();

    // If no failure categories but verdict is COMPOSTED, create a generic alert
    let alerts = if alerts.is_empty()
        && verdict
            .map(|v| v.verdict.as_deref() == Some("COMPOSTED"))
            .unwrap_or(false)
    {
        vec![TraceAlert {
            detector: "GenericCompostFailure".to_string(),
            severity: 0.5,
            evidence: verdict
                .and_then(|v| v.reason.clone())
                .unwrap_or("No monkey output".into()),
            historical_context: "Composted without specific failure category".into(),
            round: 1,
            lambda_subgraph: Some(format!(
                "COMPOST→GENERIC→{}",
                verdict
                    .and_then(|v| v.reason.as_deref())
                    .unwrap_or("unknown")
            )),
        }]
    } else {
        alerts
    };

    TraceRecord {
        morphism_id: c.run_id.clone().unwrap_or_else(|| file_stem.to_string()),
        problem_id: c
            .original_file
            .clone()
            .unwrap_or_else(|| file_stem.to_string()),
        geometry: TraceGeometry {
            entropy: perception.and_then(|p| p.entropy).unwrap_or(0.5),
            coherence: perception.and_then(|p| p.coherence).unwrap_or(0.5),
            cost: 1.0,
        },
        rounds: vec![],
        raw_phases: vec![],
        outcome: TraceOutcome {
            verdict: verdict
                .and_then(|v| v.verdict.clone())
                .unwrap_or("COMPOSTED".into()),
            alerts,
        },
        failure_patterns: c.failure_categories.clone(),
    }
}
