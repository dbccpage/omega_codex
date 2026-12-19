//! Versioned subprocess CLI for the `aleph-ir` Rust engine.
//!
//! AuthorityEffect: None.
//!
//! Exit codes:
//!   0  = accepted
//!   10 = obstructed
//!   11 = refused
//!   12 = unresolved
//!   13 = budget_exhausted
//!   2  = usage error or infrastructure EngineError

use aleph_ir::expr::{analyze_jsonl, Budget};
use aleph_ir::outcome::{EngineEnvelope, EngineError, MathematicalOutcome};
use aleph_ir::{display_class_count, stable_class_count, witness_paths};
use serde_json::json;
use std::fs::File;
use std::io::{self, BufReader};
use std::process::ExitCode;

fn emit_json<T: serde::Serialize>(value: &T) {
    println!(
        "{}",
        serde_json::to_string(value).expect("response serialization is infallible")
    );
}

fn emit_error(code: &str, detail: impl Into<String>) -> ExitCode {
    let err = EngineError::new(code, detail);
    emit_json(&json!({
        "schema": aleph_ir::outcome::ENGINE_RESULT_SCHEMA,
        "authority_effect": aleph_ir::outcome::AUTHORITY_EFFECT,
        "error": err,
    }));
    ExitCode::from(2)
}

fn parse_usize_flag(flag: &str, val: Option<&String>) -> Result<usize, ExitCode> {
    let raw = val.ok_or_else(|| emit_error("usage", format!("missing value for {flag}")))?;
    raw.parse::<usize>()
        .map_err(|e| emit_error("usage", format!("invalid integer for {flag}: {e}")))
}

fn run_dag_stats(args: &[String]) -> ExitCode {
    let mut max_nodes: Option<usize> = None;
    let mut max_decls: Option<usize> = None;
    let mut check_view_injective = false;
    let mut emit_node_keys = false;
    let mut input: Option<&str> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--max-nodes" => {
                match parse_usize_flag("--max-nodes", args.get(i + 1)) {
                    Ok(v) => max_nodes = Some(v),
                    Err(code) => return code,
                }
                i += 2;
            }
            "--max-decls" => {
                match parse_usize_flag("--max-decls", args.get(i + 1)) {
                    Ok(v) => max_decls = Some(v),
                    Err(code) => return code,
                }
                i += 2;
            }
            "--check-view-injective" => {
                check_view_injective = true;
                i += 1;
            }
            "--emit-node-keys" => {
                emit_node_keys = true;
                i += 1;
            }
            other if other.starts_with('-') && other != "-" => {
                return emit_error("usage", format!("unknown flag: {other}"));
            }
            path => {
                if input.is_some() {
                    return emit_error("usage", "expected at most one input path");
                }
                input = Some(path);
                i += 1;
            }
        }
    }

    let Some(path) = input else {
        return emit_error(
            "usage",
            "usage: aleph-ir dag-stats [--max-nodes N] [--max-decls N] [--check-view-injective] [--emit-node-keys] <path-or-->",
        );
    };
    let budget = Budget {
        max_nodes,
        max_decls,
    };

    let result = if path == "-" {
        let stdin = io::stdin();
        analyze_jsonl(
            BufReader::new(stdin.lock()),
            budget,
            check_view_injective,
            emit_node_keys,
        )
    } else {
        match File::open(path) {
            Ok(file) => analyze_jsonl(
                BufReader::new(file),
                budget,
                check_view_injective,
                emit_node_keys,
            ),
            Err(e) => Err(EngineError::new("io-error", format!("{path}: {e}"))),
        }
    };

    match result {
        Ok(outcome) => {
            let exit = outcome.exit_code() as u8;
            emit_json(&EngineEnvelope::wrap(outcome));
            ExitCode::from(exit)
        }
        Err(err) => {
            emit_json(&json!({
                "schema": aleph_ir::outcome::ENGINE_RESULT_SCHEMA,
                "authority_effect": aleph_ir::outcome::AUTHORITY_EFFECT,
                "error": err,
            }));
            ExitCode::from(2)
        }
    }
}

fn run_component_witness() -> ExitCode {
    let paths = witness_paths();
    let payload = json!({
        "path_count": paths.len(),
        "display_classes": display_class_count(&paths),
        "stable_classes": stable_class_count(&paths),
        "displays": paths.iter().map(|p| p.display()).collect::<Vec<_>>(),
    });
    let outcome = MathematicalOutcome::Accepted(payload);
    let exit = outcome.exit_code() as u8;
    emit_json(&EngineEnvelope::wrap(outcome));
    ExitCode::from(exit)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("dag-stats") => run_dag_stats(&args[1..]),
        Some("component-witness") => run_component_witness(),
        _ => emit_error(
            "usage",
            "usage: aleph-ir <dag-stats|component-witness> [args...]",
        ),
    }
}

