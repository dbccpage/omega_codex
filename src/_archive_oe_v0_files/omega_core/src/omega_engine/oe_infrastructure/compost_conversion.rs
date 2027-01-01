//! Library module for compost-to-trace conversion.
//!
//! Converts legacy compost files (.compost/*.json) into unified_oe_trace.jsonl
//! records that the MotifMiner can consume.
//!
//! Extracted from `src/bin/compost_to_trace.rs` to enable PyO3 access without subprocess.

use std::fs;
use std::io::Write;
use std::path::Path;

use pyo3::prelude::*;
use serde::{Deserialize, Serialize};

// ═══════════════════════════════════════════════════════════════
// Compost file schema (from the Python pipeline)
// ═══════════════════════════════════════════════════════════════

#[derive(Debug, Deserialize)]
struct CompostFile {
    original_file: Option<String>,
    #[allow(dead_code)]
    composted_at: Option<String>,
    run_id: Option<String>,
    #[allow(dead_code)]
    fingerprint: Option<String>,
    #[serde(default)]
    failure_categories: Vec<String>,
    verdict: Option<CompostVerdict>,
    perception: Option<CompostPerception>,
    #[allow(dead_code)]
    sbe: Option<serde_json::Value>,
}

#[derive(Debug, Deserialize)]
struct CompostVerdict {
    verdict: Option<String>,
    #[allow(dead_code)]
    epistemic_value: Option<f64>,
    #[allow(dead_code)]
    quality: Option<f64>,
    reason: Option<String>,
}

#[derive(Debug, Deserialize)]
struct CompostPerception {
    #[allow(dead_code)]
    prompt_class: Option<String>,
    #[allow(dead_code)]
    morphism_type: Option<String>,
    entropy: Option<f64>,
    coherence: Option<f64>,
    #[allow(dead_code)]
    decidability: Option<f64>,
    #[allow(dead_code)]
    hostility: Option<f64>,
}

// ═══════════════════════════════════════════════════════════════
// Trace output types (EpistemicTrace-shaped for MotifMiner)
// ═══════════════════════════════════════════════════════════════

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

// ═══════════════════════════════════════════════════════════════
// Core conversion logic (shared by CLI binary and PyO3 function)
// ═══════════════════════════════════════════════════════════════

fn convert_compost(c: &CompostFile, file_stem: &str) -> TraceRecord {
    let perception = c.perception.as_ref();
    let verdict = c.verdict.as_ref();

    let alerts: Vec<TraceAlert> = c
        .failure_categories
        .iter()
        .map(|cat| {
            let detector = match cat.as_str() {
                "NO_CODE" => "ImperativeCodeFallback",
                "FORMAT_VIOLATION" => "CategoryTheoryLexiconViolation",
                "sorry_used" => "TautologicalLemma",
                "incomplete_proof" => "TextbookRegression",
                "type_error" => "DimensionalAbstractionDrift",
                "missing_import" => "HiddenBoundaryCondition",
                _ => "ConceptualAttractorLoop",
            };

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
                .unwrap_or_else(|| "No monkey output".into()),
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
                .unwrap_or_else(|| "COMPOSTED".into()),
            alerts,
        },
        failure_patterns: c.failure_categories.clone(),
    }
}

/// Process all compost JSON files in a directory and write JSONL traces.
///
/// Returns the number of files successfully converted.
pub fn process_compost_directory(compost_dir: &Path, output_path: &Path) -> std::io::Result<usize> {
    let entries = fs::read_dir(compost_dir)?;
    let mut out = fs::File::create(output_path)?;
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
            Err(_) => continue,
        };

        let file_stem = path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("unknown");

        let trace = convert_compost(&compost, file_stem);
        if let Ok(json) = serde_json::to_string(&trace) {
            writeln!(out, "{}", json).ok();
            count += 1;
        }
    }

    Ok(count)
}

// ═══════════════════════════════════════════════════════════════
// PyO3 interface
// ═══════════════════════════════════════════════════════════════

/// Convert all compost JSON files in a directory to unified trace JSONL.
///
/// Returns the count of files successfully converted.
/// Returns 0 for an empty or nonexistent directory.
#[pyfunction]
#[pyo3(name = "compost_to_trace")]
fn py_compost_to_trace(compost_dir: String, output_path: String) -> PyResult<usize> {
    let dir = Path::new(&compost_dir);
    let out = Path::new(&output_path);

    if !dir.exists() || !dir.is_dir() {
        return Ok(0);
    }

    process_compost_directory(dir, out)
        .map_err(|e| pyo3::exceptions::PyIOError::new_err(e.to_string()))
}

pub fn register_pyo3(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(pyo3::wrap_pyfunction!(py_compost_to_trace, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn test_convert_empty_compost() {
        let c = CompostFile {
            original_file: None,
            composted_at: None,
            run_id: None,
            fingerprint: None,
            failure_categories: vec![],
            verdict: None,
            perception: None,
            sbe: None,
        };
        let trace = convert_compost(&c, "test_file");
        assert_eq!(trace.morphism_id, "test_file");
        assert_eq!(trace.problem_id, "test_file");
        assert_eq!(trace.outcome.verdict, "COMPOSTED");
        assert!(trace.outcome.alerts.is_empty());
    }

    #[test]
    fn test_convert_compost_with_failures() {
        let c = CompostFile {
            original_file: Some("problem_42.lean".into()),
            composted_at: Some("2026-01-15".into()),
            run_id: Some("run-abc-123".into()),
            fingerprint: Some("deadbeef".into()),
            failure_categories: vec!["NO_CODE".into(), "sorry_used".into()],
            verdict: Some(CompostVerdict {
                verdict: Some("COMPOSTED".into()),
                epistemic_value: Some(0.1),
                quality: Some(0.2),
                reason: Some("proof incomplete".into()),
            }),
            perception: Some(CompostPerception {
                prompt_class: Some("theorem_proving".into()),
                morphism_type: Some("lean4".into()),
                entropy: Some(0.7),
                coherence: Some(0.3),
                decidability: Some(0.5),
                hostility: Some(0.0),
            }),
            sbe: None,
        };
        let trace = convert_compost(&c, "problem_42");
        assert_eq!(trace.morphism_id, "run-abc-123");
        assert_eq!(trace.problem_id, "problem_42.lean");
        assert_eq!(trace.outcome.alerts.len(), 2);
        assert_eq!(trace.outcome.alerts[0].detector, "ImperativeCodeFallback");
        assert_eq!(trace.outcome.alerts[1].detector, "TautologicalLemma");
        assert!(trace.outcome.alerts[0].lambda_subgraph.as_ref().unwrap().contains("COMPOST"));
        assert_eq!(trace.geometry.entropy, 0.7);
        assert_eq!(trace.geometry.coherence, 0.3);
        assert_eq!(trace.failure_patterns.len(), 2);
    }

    #[test]
    fn test_process_empty_directory() {
        let dir = std::env::temp_dir().join("compost_test_empty");
        fs::create_dir_all(&dir).ok();
        let out = std::env::temp_dir().join("compost_test_empty_out.jsonl");

        let count = process_compost_directory(&dir, &out).unwrap();
        assert_eq!(count, 0);

        // Cleanup
        fs::remove_dir_all(&dir).ok();
        fs::remove_file(&out).ok();
    }

    #[test]
    fn test_process_directory_with_files() {
        let dir = std::env::temp_dir().join("compost_test_with_files");
        fs::create_dir_all(&dir).ok();

        // Write a test compost file
        let compost_json = r#"{
            "original_file": "test.lean",
            "run_id": "run-001",
            "failure_categories": ["NO_CODE"],
            "verdict": {"verdict": "COMPOSTED", "reason": "no code found"},
            "perception": {"entropy": 0.9, "coherence": 0.1}
        }"#;
        fs::write(dir.join("test_compost.json"), compost_json).unwrap();

        let out = std::env::temp_dir().join("compost_test_with_files_out.jsonl");
        let count = process_compost_directory(&dir, &out).unwrap();
        assert_eq!(count, 1);

        // Verify output is valid JSONL
        let output_content = fs::read_to_string(&out).unwrap();
        let lines: Vec<&str> = output_content.trim().lines().collect();
        assert_eq!(lines.len(), 1);
        let parsed: serde_json::Value = serde_json::from_str(lines[0]).unwrap();
        assert_eq!(parsed["morphism_id"], "run-001");
        assert_eq!(parsed["problem_id"], "test.lean");

        // Cleanup
        fs::remove_dir_all(&dir).ok();
        fs::remove_file(&out).ok();
    }
}
