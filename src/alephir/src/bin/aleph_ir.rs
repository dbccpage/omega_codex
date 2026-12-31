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
//!
//! Every subcommand accepts `--max-memory SIZE` (default 2G, or the
//! `ALEPH_IR_MAX_MEMORY` environment variable; `unlimited` turns it off) and
//! `--memory-report` (one `aleph_ir.memory-report/v1` JSON line on stderr at
//! exit). See `infrastructure::memory_cap`. A run stopped by the cap prints a
//! `memory-cap-exceeded` refusal (exit 11) or, where a command can spill,
//! a resumable `max_memory` budget receipt (exit 13).

use aleph_ir::application::compress_op::{run_compress, run_compress_raw};
use aleph_ir::application::corpus_ops::IngestConfig;
use aleph_ir::application::corpus_ops::{
    analyze_families, backfill_deps_and_sigs, ingest_jsonl, inspect_declaration,
    query_declarations, query_deps_scoped,
};
use aleph_ir::application::dag_ops::{analyze_jsonl, verify_witness};
use aleph_ir::application::detect_op::{run_detect, DetectOptions};
use aleph_ir::application::export_pool_op::{run_export_pool, ExportPoolConfig};
use aleph_ir::application::generalize_op::{
    extract_pair, run_anti_unify, run_anti_unify_batch, run_canonical_condition,
    run_index_conditions, run_query_conditions, run_transport_cert_with_universes,
};
use aleph_ir::application::inventory_ops::inventory_tree;
use aleph_ir::application::sync_op::{run_sync, SyncConfig};
use aleph_ir::domain::compress::CompressInput;
use aleph_ir::domain::expr::Budget;
use aleph_ir::domain::generalize::{
    anti_unify, canonical_condition, transport_certificate_with_universes, AntiUnifyOutcome,
};
use aleph_ir::domain::inventory::{
    canon_module, decide_artifact_reuse, fingerprint_dependencies, FingerprintNode, ReuseInputs,
};
use aleph_ir::domain::ir_keys::QueryFilter;
use aleph_ir::infrastructure::jsonl::{parse_json_bounded, MAX_JSON_DEPTH};
use aleph_ir::outcome::{
    EngineEnvelope, EngineError, MathematicalOutcome, ObstructionWitness, PartialReceipt,
};
use aleph_ir::{display_class_count, stable_class_count, witness_paths};
use serde_json::json;
use std::fs::File;
use std::io::{self, BufReader};
use std::path::PathBuf;
use std::process::ExitCode;
use aleph_ir::infrastructure::memory_cap;

#[global_allocator]
static ALLOC: memory_cap::CountingAlloc = memory_cap::CountingAlloc;

/// Called once by the allocator when the Rust heap would cross the hard
/// line: print the refusal envelope and exit 11 (never abort).
fn on_memory_trip(requested: usize, live: usize) {
    let detail = format!(
        "an allocation of {} KiB with {} MiB live would cross the hard line of the {} MiB cap; raise it with {} or {}",
        requested >> 10,
        live >> 20,
        memory_cap::cap_bytes().unwrap_or(0) >> 20,
        memory_cap::FLAG,
        memory_cap::ENV_VAR,
    );
    let _ = emit_json(&EngineEnvelope::wrap(MathematicalOutcome::<serde_json::Value>::Refused(
        aleph_ir::outcome::RefusalReason::new(memory_cap::REFUSAL_CODE, detail),
    )));
    if MEMORY_REPORT.load(std::sync::atomic::Ordering::Relaxed) {
        print_memory_report();
    }
    std::process::exit(11);
}

static MEMORY_REPORT: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static CAP_SOURCE: std::sync::OnceLock<&'static str> = std::sync::OnceLock::new();

fn print_memory_report() {
    let mut v = memory_cap::report_json();
    v["schema"] = json!("aleph_ir.memory-report/v1");
    v["source"] = json!(CAP_SOURCE.get().copied().unwrap_or("default"));
    eprintln!("{v}");
}

fn emit_json<T: serde::Serialize>(value: &T) -> bool {
    match serde_json::to_string(value) {
        Ok(s) => {
            println!("{s}");
            true
        }
        Err(e) => {
            let fallback = json!({
                "schema": aleph_ir::outcome::ENGINE_RESULT_SCHEMA,
                "authority_effect": aleph_ir::outcome::AUTHORITY_EFFECT,
                "error": {
                    "code": "serialization-error",
                    "detail": e.to_string(),
                },
            });
            if let Ok(err_str) = serde_json::to_string(&fallback) {
                println!("{err_str}");
            } else {
                eprintln!("serialization-error: {e}");
            }
            false
        }
    }
}

fn emit_error(code: &str, detail: impl Into<String>) -> ExitCode {
    let err = EngineError::new(code, detail);
    let _ = emit_json(&json!({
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

fn parse_i64_flag(flag: &str, val: Option<&String>) -> Result<i64, ExitCode> {
    let raw = val.ok_or_else(|| emit_error("usage", format!("missing value for {flag}")))?;
    raw.parse::<i64>()
        .map_err(|e| emit_error("usage", format!("invalid integer for {flag}: {e}")))
}

fn parse_str_flag(flag: &str, val: Option<&String>) -> Result<String, ExitCode> {
    val.cloned()
        .ok_or_else(|| emit_error("usage", format!("missing value for {flag}")))
}

fn parse_bool_flag(flag: &str, val: Option<&String>) -> Result<bool, ExitCode> {
    let raw = val.ok_or_else(|| emit_error("usage", format!("missing value for {flag}")))?;
    match raw.as_str() {
        "true" | "1" => Ok(true),
        "false" | "0" => Ok(false),
        _ => Err(emit_error(
            "usage",
            format!("invalid boolean for {flag}: {raw}"),
        )),
    }
}

fn parse_f64_flag(flag: &str, val: Option<&String>) -> Result<f64, ExitCode> {
    let raw = val.ok_or_else(|| emit_error("usage", format!("missing value for {flag}")))?;
    raw.parse::<f64>()
        .map_err(|e| emit_error("usage", format!("invalid float for {flag}: {e}")))
}

fn emit_result<T: serde::Serialize>(result: aleph_ir::outcome::EngineResult<T>) -> ExitCode {
    match result {
        Ok(outcome) => {
            let exit = outcome.exit_code() as u8;
            if emit_json(&EngineEnvelope::wrap(outcome)) {
                ExitCode::from(exit)
            } else {
                ExitCode::from(2)
            }
        }
        // A memory-cap stop deep in a use case is a refusal, not a fault.
        Err(err) if err.code == memory_cap::REFUSAL_CODE => emit_result::<serde_json::Value>(Ok(
            MathematicalOutcome::Refused(aleph_ir::outcome::RefusalReason::new(err.code, err.detail)),
        )),
        Err(err) => {
            let _ = emit_json(&json!({
                "schema": aleph_ir::outcome::ENGINE_RESULT_SCHEMA,
                "authority_effect": aleph_ir::outcome::AUTHORITY_EFFECT,
                "error": err,
            }));
            ExitCode::from(2)
        }
    }
}

fn run_dag_stats(args: &[String]) -> ExitCode {
    let mut max_nodes: Option<usize> = None;
    let mut max_decls: Option<usize> = None;
    let mut max_input_bytes: Option<usize> = None;
    let mut max_record_bytes: Option<usize> = None;
    let mut max_expr_visits: Option<usize> = None;
    let mut max_expr_depth: Option<usize> = None;
    let mut max_scalar_bytes: Option<usize> = None;
    let mut max_output_bytes: Option<usize> = None;
    let mut max_time_ms: Option<u64> = None;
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
            "--max-input-bytes" => {
                match parse_usize_flag("--max-input-bytes", args.get(i + 1)) {
                    Ok(v) => max_input_bytes = Some(v),
                    Err(code) => return code,
                }
                i += 2;
            }
            "--max-record-bytes" => {
                match parse_usize_flag("--max-record-bytes", args.get(i + 1)) {
                    Ok(v) => max_record_bytes = Some(v),
                    Err(code) => return code,
                }
                i += 2;
            }
            "--max-expr-visits" => {
                match parse_usize_flag("--max-expr-visits", args.get(i + 1)) {
                    Ok(v) => max_expr_visits = Some(v),
                    Err(code) => return code,
                }
                i += 2;
            }
            "--max-expr-depth" => {
                match parse_usize_flag("--max-expr-depth", args.get(i + 1)) {
                    Ok(v) => max_expr_depth = Some(v),
                    Err(code) => return code,
                }
                i += 2;
            }
            "--max-scalar-bytes" => {
                match parse_usize_flag("--max-scalar-bytes", args.get(i + 1)) {
                    Ok(v) => max_scalar_bytes = Some(v),
                    Err(code) => return code,
                }
                i += 2;
            }
            "--max-output-bytes" => {
                match parse_usize_flag("--max-output-bytes", args.get(i + 1)) {
                    Ok(v) => max_output_bytes = Some(v),
                    Err(code) => return code,
                }
                i += 2;
            }
            "--max-time-ms" => {
                match parse_usize_flag("--max-time-ms", args.get(i + 1)) {
                    Ok(v) => max_time_ms = Some(v as u64),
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
            "usage: aleph-ir dag-stats [budget flags] [--check-view-injective] [--emit-node-keys] <path-or-->",
        );
    };
    let budget = Budget {
        max_nodes,
        max_decls,
        max_input_bytes,
        max_record_bytes,
        max_expr_visits,
        max_expr_depth,
        max_scalar_bytes,
        max_output_bytes,
        max_time_ms,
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
    emit_result(result)
}

fn run_verify_witness(args: &[String]) -> ExitCode {
    let mut input: Option<String> = None;
    let mut witness_path: Option<String> = None;
    let mut max_record_bytes: Option<usize> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--input" => {
                match parse_str_flag("--input", args.get(i + 1)) {
                    Ok(v) => input = Some(v),
                    Err(code) => return code,
                }
                i += 2;
            }
            "--witness" => {
                match parse_str_flag("--witness", args.get(i + 1)) {
                    Ok(v) => witness_path = Some(v),
                    Err(code) => return code,
                }
                i += 2;
            }
            "--max-record-bytes" => {
                match parse_usize_flag("--max-record-bytes", args.get(i + 1)) {
                    Ok(v) => max_record_bytes = Some(v),
                    Err(code) => return code,
                }
                i += 2;
            }
            other => return emit_error("usage", format!("unknown flag: {other}")),
        }
    }
    let (Some(input_path), Some(wpath)) = (input, witness_path) else {
        return emit_error(
            "usage",
            "usage: aleph-ir verify-witness --input <corpus.jsonl> --witness <witness.json>",
        );
    };
    let witness_text = match std::fs::read_to_string(&wpath) {
        Ok(s) => s,
        Err(e) => return emit_error("io-error", format!("{wpath}: {e}")),
    };
    let witness_value = match parse_json_bounded(&witness_text, MAX_JSON_DEPTH) {
        Ok(v) => v,
        Err(e) => return emit_error("malformed-witness", format!("{wpath}: {}", e.detail)),
    };
    let witness: ObstructionWitness = match serde_json::from_value(witness_value) {
        Ok(w) => w,
        Err(e) => return emit_error("malformed-witness", format!("{wpath}: {e}")),
    };
    let budget = Budget {
        max_record_bytes,
        ..Budget::unbounded()
    };
    let result = match File::open(&input_path) {
        Ok(file) => verify_witness(BufReader::new(file), &witness, budget),
        Err(e) => Err(EngineError::new("io-error", format!("{input_path}: {e}"))),
    };
    emit_result(result)
}

fn run_ingest(args: &[String]) -> ExitCode {
    let mut db: Option<String> = None;
    let mut input: Option<String> = None;
    let mut compiler_identity = String::new();
    let mut exporter_identity = "ExportIR".to_owned();
    let mut proof_body_policy = "omitted".to_owned();
    let mut package = String::new();
    let mut source_sha256 = String::new();
    let mut owner = String::new();
    let mut batch_size: usize = 2000;
    let mut resume = true;
    let mut max_decls: Option<usize> = None;
    let mut max_record_bytes: Option<usize> = None;
    let mut max_input_bytes: Option<usize> = None;
    let mut max_nodes: Option<usize> = None;
    let mut max_time_ms: Option<u64> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--db" => {
                match parse_str_flag("--db", args.get(i + 1)) {
                    Ok(v) => db = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--input" => {
                match parse_str_flag("--input", args.get(i + 1)) {
                    Ok(v) => input = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--compiler" => {
                match parse_str_flag("--compiler", args.get(i + 1)) {
                    Ok(v) => compiler_identity = v,
                    Err(c) => return c,
                }
                i += 2;
            }
            "--exporter" => {
                match parse_str_flag("--exporter", args.get(i + 1)) {
                    Ok(v) => exporter_identity = v,
                    Err(c) => return c,
                }
                i += 2;
            }
            "--proof-body-policy" => {
                match parse_str_flag("--proof-body-policy", args.get(i + 1)) {
                    Ok(v) => proof_body_policy = v,
                    Err(c) => return c,
                }
                i += 2;
            }
            "--package" => {
                match parse_str_flag("--package", args.get(i + 1)) {
                    Ok(v) => package = v,
                    Err(c) => return c,
                }
                i += 2;
            }
            "--source-sha256" => {
                match parse_str_flag("--source-sha256", args.get(i + 1)) {
                    Ok(v) => source_sha256 = v,
                    Err(c) => return c,
                }
                i += 2;
            }
            "--owner" => {
                match parse_str_flag("--owner", args.get(i + 1)) {
                    Ok(v) => owner = v,
                    Err(c) => return c,
                }
                i += 2;
            }
            "--batch-size" => {
                match parse_usize_flag("--batch-size", args.get(i + 1)) {
                    Ok(v) => batch_size = v,
                    Err(c) => return c,
                }
                i += 2;
            }
            "--no-resume" => {
                resume = false;
                i += 1;
            }
            "--max-decls" => {
                match parse_usize_flag("--max-decls", args.get(i + 1)) {
                    Ok(v) => max_decls = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--max-record-bytes" => {
                match parse_usize_flag("--max-record-bytes", args.get(i + 1)) {
                    Ok(v) => max_record_bytes = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--max-input-bytes" => {
                match parse_usize_flag("--max-input-bytes", args.get(i + 1)) {
                    Ok(v) => max_input_bytes = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--max-nodes" => {
                match parse_usize_flag("--max-nodes", args.get(i + 1)) {
                    Ok(v) => max_nodes = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--max-time-ms" => {
                match parse_usize_flag("--max-time-ms", args.get(i + 1)) {
                    Ok(v) => max_time_ms = Some(v as u64),
                    Err(c) => return c,
                }
                i += 2;
            }
            other => return emit_error("usage", format!("unknown flag: {other}")),
        }
    }
    let (Some(db_path), Some(input_path)) = (db, input) else {
        return emit_error(
            "usage",
            "usage: aleph-ir ingest --db <path.sqlite> --input <corpus.jsonl-or--> [options]",
        );
    };
    let cfg = IngestConfig {
        db_path: PathBuf::from(db_path),
        compiler_identity,
        exporter_identity,
        proof_body_policy,
        package,
        source_sha256,
        owner,
        batch_size,
        resume,
        budget: Budget {
            max_decls,
            max_record_bytes,
            max_input_bytes,
            max_nodes,
            max_time_ms,
            ..Budget::unbounded()
        },
    };
    let result = if input_path == "-" {
        let stdin = io::stdin();
        ingest_jsonl(BufReader::new(stdin.lock()), &cfg)
    } else {
        match File::open(&input_path) {
            Ok(file) => ingest_jsonl(BufReader::new(file), &cfg),
            Err(e) => Err(EngineError::new("io-error", format!("{input_path}: {e}"))),
        }
    };
    emit_result(result)
}

fn run_query(args: &[String]) -> ExitCode {
    let mut db: Option<String> = None;
    let mut name: Option<String> = None;
    let mut module: Option<String> = None;
    let mut contains: Option<String> = None;
    let mut exact_key: Option<String> = None;
    let mut type_key: Option<String> = None;
    let mut kind: Option<String> = None;
    let mut limit: usize = 50;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--db" => {
                match parse_str_flag("--db", args.get(i + 1)) {
                    Ok(v) => db = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--name" => {
                match parse_str_flag("--name", args.get(i + 1)) {
                    Ok(v) => name = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--module" => {
                match parse_str_flag("--module", args.get(i + 1)) {
                    Ok(v) => module = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--contains" => {
                match parse_str_flag("--contains", args.get(i + 1)) {
                    Ok(v) => contains = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--exact-key" => {
                match parse_str_flag("--exact-key", args.get(i + 1)) {
                    Ok(v) => exact_key = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--type-key" => {
                match parse_str_flag("--type-key", args.get(i + 1)) {
                    Ok(v) => type_key = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--kind" => {
                match parse_str_flag("--kind", args.get(i + 1)) {
                    Ok(v) => kind = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--limit" => {
                match parse_usize_flag("--limit", args.get(i + 1)) {
                    Ok(v) => limit = v,
                    Err(c) => return c,
                }
                i += 2;
            }
            other => return emit_error("usage", format!("unknown flag: {other}")),
        }
    }
    let Some(db_path) = db else {
        return emit_error(
            "usage",
            "usage: aleph-ir query --db <path.sqlite> [--name N] [--module M] [--contains S] [--exact-key K] [--type-key K] [--kind K] [--limit L]",
        );
    };
    let filter = QueryFilter {
        name,
        module,
        contains,
        exact_key,
        type_key,
        kind,
        limit,
    };
    emit_result(query_declarations(&PathBuf::from(db_path), &filter))
}

fn run_inspect(args: &[String]) -> ExitCode {
    let mut db: Option<String> = None;
    let mut id: Option<i64> = None;
    let mut name: Option<String> = None;
    let mut module: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--db" => {
                match parse_str_flag("--db", args.get(i + 1)) {
                    Ok(v) => db = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--id" => {
                match parse_i64_flag("--id", args.get(i + 1)) {
                    Ok(v) => id = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--name" => {
                match parse_str_flag("--name", args.get(i + 1)) {
                    Ok(v) => name = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--module" => {
                match parse_str_flag("--module", args.get(i + 1)) {
                    Ok(v) => module = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            other => return emit_error("usage", format!("unknown flag: {other}")),
        }
    }
    let Some(db_path) = db else {
        return emit_error(
            "usage",
            "usage: aleph-ir inspect --db <path.sqlite> (--id ID | --name NAME [--module MOD])",
        );
    };
    emit_result(inspect_declaration(
        &PathBuf::from(db_path),
        id,
        name.as_deref(),
        module.as_deref(),
    ))
}

fn run_analyze_families(args: &[String]) -> ExitCode {
    let mut db: Option<String> = None;
    let mut min_cluster: usize = 2;
    let mut limit: usize = 50;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--db" => {
                match parse_str_flag("--db", args.get(i + 1)) {
                    Ok(v) => db = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--min-cluster" => {
                match parse_usize_flag("--min-cluster", args.get(i + 1)) {
                    Ok(v) => min_cluster = v,
                    Err(c) => return c,
                }
                i += 2;
            }
            "--limit" => {
                match parse_usize_flag("--limit", args.get(i + 1)) {
                    Ok(v) => limit = v,
                    Err(c) => return c,
                }
                i += 2;
            }
            other => return emit_error("usage", format!("unknown flag: {other}")),
        }
    }
    let Some(db_path) = db else {
        return emit_error(
            "usage",
            "usage: aleph-ir analyze-families --db <path.sqlite> [--min-cluster N] [--limit N]",
        );
    };
    emit_result(analyze_families(
        &PathBuf::from(db_path),
        min_cluster,
        limit,
    ))
}

fn run_backfill(args: &[String]) -> ExitCode {
    let mut db: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--db" => {
                match parse_str_flag("--db", args.get(i + 1)) {
                    Ok(v) => db = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            other => return emit_error("usage", format!("unknown flag: {other}")),
        }
    }
    let Some(db_path) = db else {
        return emit_error("usage", "usage: aleph-ir backfill --db <path.sqlite>");
    };
    emit_result(backfill_deps_and_sigs(&PathBuf::from(db_path)))
}

fn run_deps(args: &[String]) -> ExitCode {
    let mut db: Option<String> = None;
    let mut name: Option<String> = None;
    let mut direction = "forward".to_owned();
    let mut depth: usize = 2;
    let mut max_nodes: usize = 500;
    let mut package: Option<String> = None;
    let mut toolchain: Option<String> = None;
    let mut decl_id: Option<i64> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--db" => {
                match parse_str_flag("--db", args.get(i + 1)) {
                    Ok(v) => db = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--name" => {
                match parse_str_flag("--name", args.get(i + 1)) {
                    Ok(v) => name = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--direction" => {
                match parse_str_flag("--direction", args.get(i + 1)) {
                    Ok(v) => direction = v,
                    Err(c) => return c,
                }
                i += 2;
            }
            "--depth" => {
                match parse_usize_flag("--depth", args.get(i + 1)) {
                    Ok(v) => depth = v,
                    Err(c) => return c,
                }
                i += 2;
            }
            "--max-nodes" => {
                match parse_usize_flag("--max-nodes", args.get(i + 1)) {
                    Ok(v) => max_nodes = v,
                    Err(c) => return c,
                }
                i += 2;
            }
            "--package" => {
                match parse_str_flag("--package", args.get(i + 1)) {
                    Ok(v) => package = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--toolchain" => {
                match parse_str_flag("--toolchain", args.get(i + 1)) {
                    Ok(v) => toolchain = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--decl-id" => {
                match parse_i64_flag("--decl-id", args.get(i + 1)) {
                    Ok(v) => decl_id = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            other => return emit_error("usage", format!("unknown flag: {other}")),
        }
    }
    let (Some(db_path), Some(decl_name)) = (db, name) else {
        return emit_error(
            "usage",
            "usage: aleph-ir deps --db <path.sqlite> --name <decl> [--direction forward|reverse] [--depth N] [--max-nodes N] [--package P] [--toolchain T] [--decl-id ID]",
        );
    };
    emit_result(query_deps_scoped(
        &PathBuf::from(db_path),
        &decl_name,
        &direction,
        depth,
        max_nodes,
        package.as_deref(),
        toolchain.as_deref(),
        decl_id,
    ))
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
    if emit_json(&EngineEnvelope::wrap(outcome)) {
        ExitCode::from(exit)
    } else {
        ExitCode::from(2)
    }
}

fn read_json_input(path: &str) -> Result<serde_json::Value, ExitCode> {
    let text = if path == "-" {
        io::read_to_string(io::stdin())
            .map_err(|e| emit_error("io-error", format!("stdin: {e}")))?
    } else {
        std::fs::read_to_string(path).map_err(|e| emit_error("io-error", format!("{path}: {e}")))?
    };
    parse_json_bounded(&text, MAX_JSON_DEPTH)
        .map_err(|e| emit_error("usage", format!("invalid JSON input: {}", e.detail)))
}

/// `aleph-ir inventory` — computational core ported from
/// `omega_engine/alephir/aleph_ir/inventory.py` + converge.py
/// `inventory_tree`. Output is the standard `EngineEnvelope`
/// (ALEPHIR_REFACTOR_005); the incremental scan and the Lean header
/// grammar are `aleph-ir sync`. AuthorityEffect: None; digests are
/// invalidation indexes, not certificates.
fn run_inventory(args: &[String]) -> ExitCode {
    match args.first().map(String::as_str) {
        Some("canon") => {
            let names: Vec<String> = args[1..].iter().map(|n| canon_module(n)).collect();
            emit_result(Ok(MathematicalOutcome::Accepted(json!({ "canon": names }))))
        }
        Some("fingerprint") => {
            let mut input: Option<String> = None;
            let mut i = 1;
            while i < args.len() {
                match args[i].as_str() {
                    "--input" => match parse_str_flag("--input", args.get(i + 1)) {
                        Ok(v) => input = Some(v),
                        Err(code) => return code,
                    },
                    other => return emit_error("usage", format!("unknown flag: {other}")),
                }
                i += 2;
            }
            let Some(input) = input else {
                return emit_error(
                    "usage",
                    "usage: aleph-ir inventory fingerprint --input <nodes.json-or-->",
                );
            };
            let value = match read_json_input(&input) {
                Ok(v) => v,
                Err(code) => return code,
            };
            let nodes: std::collections::BTreeMap<String, FingerprintNode> =
                match serde_json::from_value(value) {
                    Ok(n) => n,
                    Err(e) => {
                        return emit_error("usage", format!("invalid fingerprint nodes: {e}"))
                    }
                };
            emit_result(fingerprint_dependencies(&nodes).map(MathematicalOutcome::Accepted))
        }
        Some("reuse") => {
            let mut input: Option<String> = None;
            let mut i = 1;
            while i < args.len() {
                match args[i].as_str() {
                    "--input" => match parse_str_flag("--input", args.get(i + 1)) {
                        Ok(v) => input = Some(v),
                        Err(code) => return code,
                    },
                    other => return emit_error("usage", format!("unknown flag: {other}")),
                }
                i += 2;
            }
            let Some(input) = input else {
                return emit_error(
                    "usage",
                    "usage: aleph-ir inventory reuse --input <reuse.json-or-->",
                );
            };
            let value = match read_json_input(&input) {
                Ok(v) => v,
                Err(code) => return code,
            };
            let inputs: ReuseInputs = match serde_json::from_value(value) {
                Ok(n) => n,
                Err(e) => return emit_error("usage", format!("invalid reuse inputs: {e}")),
            };
            // A violated reuse contract is a refusal (exit 11), not an
            // infrastructure error.
            emit_result(Ok(match decide_artifact_reuse(&inputs) {
                Ok(decision) => MathematicalOutcome::Accepted(decision),
                Err(reason) => MathematicalOutcome::Refused(reason),
            }))
        }
        Some("tree") => {
            let mut repo = PathBuf::from(".");
            let mut revision = "HEAD".to_owned();
            let mut prefixes: Vec<String> = Vec::new();
            let mut out: Option<PathBuf> = None;
            let mut i = 1;
            while i < args.len() {
                match args[i].as_str() {
                    "--repo" => match parse_str_flag("--repo", args.get(i + 1)) {
                        Ok(v) => repo = PathBuf::from(v),
                        Err(code) => return code,
                    },
                    "--revision" => match parse_str_flag("--revision", args.get(i + 1)) {
                        Ok(v) => revision = v,
                        Err(code) => return code,
                    },
                    "--prefix" => match parse_str_flag("--prefix", args.get(i + 1)) {
                        Ok(v) => prefixes.push(v),
                        Err(code) => return code,
                    },
                    "--out" => match parse_str_flag("--out", args.get(i + 1)) {
                        Ok(v) => out = Some(PathBuf::from(v)),
                        Err(code) => return code,
                    },
                    other => return emit_error("usage", format!("unknown flag: {other}")),
                }
                i += 2;
            }
            let Some(out) = out else {
                return emit_error(
                    "usage",
                    "usage: aleph-ir inventory tree [--repo <path>] [--revision <rev>] [--prefix <path>]... --out <manifest.jsonl>",
                );
            };
            emit_result(
                inventory_tree(&repo, &revision, &out, &prefixes)
                    .map(MathematicalOutcome::Accepted),
            )
        }
        _ => emit_error(
            "usage",
            "usage: aleph-ir inventory <canon|fingerprint|reuse|tree> [args...]",
        ),
    }
}

fn read_json_inline_or_path(raw: &str) -> Result<serde_json::Value, ExitCode> {
    let trimmed = raw.trim();
    if trimmed == "-" {
        return read_json_input("-");
    }
    if trimmed.starts_with('[') || trimmed.starts_with('{') {
        if let Ok(val) = parse_json_bounded(trimmed, MAX_JSON_DEPTH) {
            return Ok(val);
        }
    }
    read_json_input(raw)
}

fn run_generalize(args: &[String]) -> ExitCode {
    let mut mode = "anti-unify".to_owned();
    let mut pair_file: Option<String> = None;
    let mut left_json: Option<String> = None;
    let mut right_json: Option<String> = None;
    let mut batch: Option<String> = None;
    let mut bijective_holes = false;
    let mut max_holes: Option<usize> = None;
    let mut input: Option<String> = None;
    let mut universes: usize = 0;
    let mut db: Option<String> = None;
    let mut kind: Option<String> = None;
    let mut name: Option<String> = None;
    let mut raw = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--mode" => {
                match parse_str_flag("--mode", args.get(i + 1)) {
                    Ok(v) => mode = v,
                    Err(c) => return c,
                }
                i += 2;
            }
            "--pair-file" => {
                match parse_str_flag("--pair-file", args.get(i + 1)) {
                    Ok(v) => pair_file = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--left-json" => {
                match parse_str_flag("--left-json", args.get(i + 1)) {
                    Ok(v) => left_json = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--right-json" => {
                match parse_str_flag("--right-json", args.get(i + 1)) {
                    Ok(v) => right_json = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--batch" => {
                match parse_str_flag("--batch", args.get(i + 1)) {
                    Ok(v) => batch = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--bijective-holes" => {
                bijective_holes = true;
                i += 1;
            }
            "--max-holes" => {
                match parse_usize_flag("--max-holes", args.get(i + 1)) {
                    Ok(v) => max_holes = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--input" => {
                match parse_str_flag("--input", args.get(i + 1)) {
                    Ok(v) => input = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--universes" => {
                match parse_usize_flag("--universes", args.get(i + 1)) {
                    Ok(v) => universes = v,
                    Err(c) => return c,
                }
                i += 2;
            }
            "--db" => {
                match parse_str_flag("--db", args.get(i + 1)) {
                    Ok(v) => db = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--kind" => {
                match parse_str_flag("--kind", args.get(i + 1)) {
                    Ok(v) => kind = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--name" => {
                match parse_str_flag("--name", args.get(i + 1)) {
                    Ok(v) => name = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--raw" => {
                raw = true;
                i += 1;
            }
            other => return emit_error("usage", format!("unknown flag: {other}")),
        }
    }

    match mode.as_str() {
        "anti-unify" => {
            if let Some(batch_path) = batch {
                let res = if batch_path == "-" {
                    let stdin = io::stdin();
                    run_anti_unify_batch(BufReader::new(stdin.lock()), bijective_holes, max_holes)
                } else {
                    match File::open(&batch_path) {
                        Ok(f) => {
                            run_anti_unify_batch(BufReader::new(f), bijective_holes, max_holes)
                        }
                        Err(e) => Err(EngineError::new("io-error", format!("{batch_path}: {e}"))),
                    }
                };
                if raw {
                    return match res {
                        Ok(MathematicalOutcome::Accepted(list)) => {
                            if emit_json(&list) {
                                ExitCode::from(0)
                            } else {
                                ExitCode::from(2)
                            }
                        }
                        other => emit_result(other),
                    };
                }
                return emit_result(res);
            }

            let (left, right) = if let Some(pfile) = pair_file {
                let val = match read_json_input(&pfile) {
                    Ok(v) => v,
                    Err(c) => return c,
                };
                match extract_pair(&val) {
                    Ok(p) => p,
                    Err(e) => return emit_error(&e.code, e.detail),
                }
            } else if let (Some(l_raw), Some(r_raw)) = (left_json, right_json) {
                let l = match parse_json_bounded(&l_raw, MAX_JSON_DEPTH) {
                    Ok(v) => v,
                    Err(e) => {
                        return emit_error("malformed-json", format!("--left-json: {}", e.detail))
                    }
                };
                let r = match parse_json_bounded(&r_raw, MAX_JSON_DEPTH) {
                    Ok(v) => v,
                    Err(e) => {
                        return emit_error("malformed-json", format!("--right-json: {}", e.detail))
                    }
                };
                (l, r)
            } else {
                return emit_error(
                    "usage",
                    "usage: aleph-ir generalize --mode anti-unify (--pair-file P | --left-json L --right-json R | --batch B)",
                );
            };

            if raw {
                return match anti_unify(&left, &right, bijective_holes, max_holes) {
                    Ok(AntiUnifyOutcome::Complete(res)) => {
                        if emit_json(&res) {
                            ExitCode::from(0)
                        } else {
                            ExitCode::from(2)
                        }
                    }
                    Ok(AntiUnifyOutcome::BudgetExhausted { holes_allocated }) => {
                        emit_result::<serde_json::Value>(Ok(MathematicalOutcome::BudgetExhausted(
                            PartialReceipt {
                                budget_kind: "max_holes".to_owned(),
                                limit: max_holes.unwrap_or(0) as u64,
                                counted_as: "holes_allocated".to_owned(),
                                declarations_processed: 0,
                                total_expr_nodes: holes_allocated,
                                unique_dag_nodes: holes_allocated,
                                input_bytes_read: 0,
                                elapsed_ms: 0,
                            },
                        )))
                    }
                    Err(e) => emit_error(&e.code, e.detail),
                };
            }

            emit_result(run_anti_unify(&left, &right, bijective_holes, max_holes))
        }
        "canonical-condition" => {
            let tree = if let Some(raw_in) = input.or(left_json) {
                match read_json_inline_or_path(&raw_in) {
                    Ok(v) => v,
                    Err(c) => return c,
                }
            } else {
                return emit_error(
                    "usage",
                    "usage: aleph-ir generalize --mode canonical-condition --input <JSON|PATH> [--universes N]",
                );
            };
            if raw {
                return match canonical_condition(&tree, universes) {
                    Ok(cond) => {
                        if emit_json(&cond) {
                            ExitCode::from(0)
                        } else {
                            ExitCode::from(2)
                        }
                    }
                    Err(reason) => {
                        if emit_json(&json!({ "status": "unsupported", "reason": reason.detail })) {
                            ExitCode::from(0)
                        } else {
                            ExitCode::from(2)
                        }
                    }
                };
            }
            emit_result(run_canonical_condition(&tree, universes))
        }
        "transport-cert" => {
            let (left, right) = if let Some(pfile) = pair_file {
                let val = match read_json_input(&pfile) {
                    Ok(v) => v,
                    Err(c) => return c,
                };
                match extract_pair(&val) {
                    Ok(p) => p,
                    Err(e) => return emit_error(&e.code, e.detail),
                }
            } else if let (Some(l_raw), Some(r_raw)) = (left_json, right_json) {
                let l = match read_json_inline_or_path(&l_raw) {
                    Ok(v) => v,
                    Err(c) => return c,
                };
                let r = match read_json_inline_or_path(&r_raw) {
                    Ok(v) => v,
                    Err(c) => return c,
                };
                (l, r)
            } else {
                return emit_error(
                    "usage",
                    "usage: aleph-ir generalize --mode transport-cert (--pair-file P | --left-json L --right-json R) [--universes N]",
                );
            };
            if raw {
                return match transport_certificate_with_universes(&left, &right, universes) {
                    Ok(cert) => {
                        if emit_json(&cert) {
                            ExitCode::from(0)
                        } else {
                            ExitCode::from(2)
                        }
                    }
                    Err(reason) => {
                        if emit_json(&json!({ "status": "unsupported", "reason": reason.detail })) {
                            ExitCode::from(0)
                        } else {
                            ExitCode::from(2)
                        }
                    }
                };
            }
            emit_result(run_transport_cert_with_universes(&left, &right, universes))
        }
        "index-conditions" => {
            let Some(db_path) = db else {
                return emit_error(
                    "usage",
                    "usage: aleph-ir generalize --mode index-conditions --db <path.sqlite>",
                );
            };
            emit_result(run_index_conditions(&PathBuf::from(db_path)))
        }
        "query-conditions" => {
            let (Some(db_path), Some(qkind), Some(qname)) = (db, kind, name) else {
                return emit_error(
                    "usage",
                    "usage: aleph-ir generalize --mode query-conditions --db <path.sqlite> --kind <KIND> --name <NAME>",
                );
            };
            emit_result(run_query_conditions(
                &PathBuf::from(db_path),
                &qkind,
                &qname,
            ))
        }
        other => emit_error("usage", format!("unknown generalize --mode: {other}")),
    }
}

fn run_detect_cmd(args: &[String]) -> ExitCode {
    let mut input: Option<String> = None;
    let mut mode = "cross".to_owned();
    let mut max_pairs_per_bucket: Option<usize> = None;
    let mut max_scores: Option<usize> = None;
    let mut max_postings: Option<usize> = None;
    let mut aliases: Option<PathBuf> = None;
    let mut max_rare_df: usize = 4;
    let mut out_path: Option<PathBuf> = None;
    let mut raw = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--mode" => {
                match parse_str_flag("--mode", args.get(i + 1)) {
                    Ok(v) => mode = v,
                    Err(c) => return c,
                }
                i += 2;
            }
            "--max-pairs-per-bucket" => {
                match parse_usize_flag("--max-pairs-per-bucket", args.get(i + 1)) {
                    Ok(v) => max_pairs_per_bucket = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--max-scores" => {
                match parse_usize_flag("--max-scores", args.get(i + 1)) {
                    Ok(v) => max_scores = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--max-postings" => {
                match parse_usize_flag("--max-postings", args.get(i + 1)) {
                    Ok(v) => max_postings = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--aliases" => {
                match parse_str_flag("--aliases", args.get(i + 1)) {
                    Ok(v) => aliases = Some(PathBuf::from(v)),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--max-rare-df" => {
                match parse_usize_flag("--max-rare-df", args.get(i + 1)) {
                    Ok(v) => max_rare_df = v,
                    Err(c) => return c,
                }
                i += 2;
            }
            "--out" => {
                match parse_str_flag("--out", args.get(i + 1)) {
                    Ok(v) => out_path = Some(PathBuf::from(v)),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--input" => {
                match parse_str_flag("--input", args.get(i + 1)) {
                    Ok(v) => input = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--raw" => {
                raw = true;
                i += 1;
            }
            other if other.starts_with('-') && other != "-" => {
                return emit_error("usage", format!("unknown flag: {other}"));
            }
            path => {
                if input.is_some() {
                    return emit_error("usage", "expected at most one input path");
                }
                input = Some(path.to_owned());
                i += 1;
            }
        }
    }

    let Some(path) = input else {
        return emit_error(
            "usage",
            "usage: aleph-ir detect <input.jsonl-or--> [--mode cross|within|all] [--max-pairs-per-bucket N] [--max-scores N] [--max-postings N] [--aliases PATH] [--max-rare-df N] [--out PATH] [--raw]",
        );
    };

    let opts = DetectOptions {
        mode: &mode,
        max_pairs_per_bucket,
        max_scores,
        max_postings,
        aliases_path: aliases.as_deref(),
        max_rare_df,
    };

    let result = if path == "-" {
        let stdin = io::stdin();
        run_detect(BufReader::new(stdin.lock()), &opts)
    } else {
        match File::open(&path) {
            Ok(file) => run_detect(BufReader::new(file), &opts),
            Err(e) => Err(EngineError::new("io-error", format!("{path}: {e}"))),
        }
    };

    let payload = match result {
        Ok(MathematicalOutcome::Accepted(p)) => p,
        other => return emit_result(other),
    };

    if let Some(ref dest) = out_path {
        match serde_json::to_string_pretty(&payload) {
            Ok(mut text) => {
                text.push('\n');
                if let Err(e) = std::fs::write(dest, text) {
                    return emit_error("io-error", format!("{}: {e}", dest.display()));
                }
            }
            Err(e) => return emit_error("serialization-error", e.to_string()),
        }
        if raw {
            return ExitCode::from(0);
        }
    }

    if raw {
        match serde_json::to_string_pretty(&payload) {
            Ok(text) => {
                println!("{text}");
                ExitCode::from(0)
            }
            Err(e) => emit_error("serialization-error", e.to_string()),
        }
    } else {
        emit_result(Ok(MathematicalOutcome::Accepted(payload)))
    }
}

fn run_compress_cmd(args: &[String]) -> ExitCode {
    let mut input_path: Option<String> = None;
    let mut allow_repair: Option<bool> = None;
    let mut cost_budget: Option<f64> = None;
    let mut missing_policy: Option<String> = None;
    let mut strict_budget = false;
    let mut raw = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--input" => {
                match parse_str_flag("--input", args.get(i + 1)) {
                    Ok(v) => input_path = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--allow-repair" => {
                match parse_bool_flag("--allow-repair", args.get(i + 1)) {
                    Ok(v) => allow_repair = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--cost-budget" => {
                match parse_f64_flag("--cost-budget", args.get(i + 1)) {
                    Ok(v) => cost_budget = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--missing-policy" => {
                match parse_str_flag("--missing-policy", args.get(i + 1)) {
                    Ok(v) => missing_policy = Some(v),
                    Err(c) => return c,
                }
                i += 2;
            }
            "--strict-budget" => {
                strict_budget = true;
                i += 1;
            }
            "--raw" => {
                raw = true;
                i += 1;
            }
            other if other.starts_with('-') && other != "-" => {
                return emit_error("usage", format!("unknown flag: {other}"));
            }
            path => {
                if input_path.is_some() {
                    return emit_error("usage", "expected at most one input path");
                }
                input_path = Some(path.to_owned());
                i += 1;
            }
        }
    }

    let Some(path) = input_path else {
        return emit_error(
            "usage",
            "usage: aleph-ir compress --input <path-or--> [--allow-repair true|false] [--cost-budget N] [--missing-policy reject|self_loop|unresolved] [--strict-budget] [--raw]",
        );
    };

    let val = match read_json_input(&path) {
        Ok(v) => v,
        Err(c) => return c,
    };
    let mut cfg: CompressInput = match serde_json::from_value(val) {
        Ok(c) => c,
        Err(e) => return emit_error("malformed-input", format!("invalid compress input: {e}")),
    };
    if let Some(ar) = allow_repair {
        cfg.allow_repair = ar;
    }
    if let Some(cb) = cost_budget {
        cfg.cost_budget = Some(cb);
    }
    if let Some(mp) = missing_policy {
        cfg.missing_policy = mp;
    }

    if raw {
        return match run_compress_raw(&cfg) {
            Ok(receipt) => {
                if emit_json(&receipt) {
                    ExitCode::from(0)
                } else {
                    ExitCode::from(2)
                }
            }
            Err(e) => emit_error(&e.code, e.detail),
        };
    }

    emit_result(run_compress(&cfg, strict_budget))
}

/// `aleph-ir account --manifest M.json [--lean <lean binary>]`: full-cost
/// ledger (ALEPHIR_REFACTOR_004). Exit 0 accepted, 11 refused, 2 error.
fn run_account(args: &[String]) -> ExitCode {
    use aleph_ir::infrastructure::account_io::{load_account_input, ManifestProblem};
    let mut manifest: Option<String> = None;
    let mut lean: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--manifest" => {
                manifest = match parse_str_flag("--manifest", args.get(i + 1)) {
                    Ok(v) => Some(v),
                    Err(code) => return code,
                };
                i += 2;
            }
            "--lean" => {
                lean = match parse_str_flag("--lean", args.get(i + 1)) {
                    Ok(v) => Some(v),
                    Err(code) => return code,
                };
                i += 2;
            }
            other => return emit_error("usage", format!("unknown flag for account: {other}")),
        }
    }
    let Some(manifest) = manifest else {
        return emit_error(
            "usage",
            "usage: aleph-ir account --manifest M.json [--lean BIN]",
        );
    };
    let lean_path = lean.map(PathBuf::from);
    match load_account_input(&PathBuf::from(manifest), lean_path.as_deref()) {
        Ok(input) => emit_result(Ok(aleph_ir::domain::accounting::account(input))),
        Err(ManifestProblem::Refused(reason)) => {
            emit_result::<()>(Ok(aleph_ir::outcome::MathematicalOutcome::Refused(reason)))
        }
        Err(ManifestProblem::Error(err)) => emit_error(&err.code, err.detail),
    }
}

fn run_sync_cmd(args: &[String]) -> ExitCode {
    let mut root: Option<PathBuf> = None;
    let mut module_root: Option<PathBuf> = None;
    let mut db: Option<PathBuf> = None;
    let mut jobs: Option<usize> = None;
    let mut max_reads: Option<usize> = None;
    let mut verify_all = false;
    let mut batch: usize = 1024;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--root" => match parse_str_flag("--root", args.get(i + 1)) {
                Ok(v) => root = Some(PathBuf::from(v)),
                Err(c) => return c,
            },
            "--module-root" => match parse_str_flag("--module-root", args.get(i + 1)) {
                Ok(v) => module_root = Some(PathBuf::from(v)),
                Err(c) => return c,
            },
            "--db" => match parse_str_flag("--db", args.get(i + 1)) {
                Ok(v) => db = Some(PathBuf::from(v)),
                Err(c) => return c,
            },
            "--jobs" => match parse_usize_flag("--jobs", args.get(i + 1)) {
                Ok(v) => jobs = Some(v),
                Err(c) => return c,
            },
            "--max-reads" => match parse_usize_flag("--max-reads", args.get(i + 1)) {
                Ok(v) => max_reads = Some(v),
                Err(c) => return c,
            },
            "--batch" => match parse_usize_flag("--batch", args.get(i + 1)) {
                Ok(v) => batch = v,
                Err(c) => return c,
            },
            "--verify-all" => {
                verify_all = true;
                i += 1;
                continue;
            }
            other => return emit_error("usage", format!("unknown flag: {other}")),
        }
        i += 2;
    }
    let (Some(root), Some(db)) = (root, db) else {
        return emit_error(
            "usage",
            "usage: aleph-ir sync --root <dir> --db <sync.sqlite> [--module-root <dir>] [--jobs N] [--max-reads N] [--batch N] [--verify-all]",
        );
    };
    emit_result(run_sync(&SyncConfig {
        root,
        module_root,
        db,
        jobs,
        max_reads,
        verify_all,
        batch,
    }))
}

fn run_export_pool_cmd(args: &[String]) -> ExitCode {
    let mut sync_db: Option<PathBuf> = None;
    let mut olean_root: Option<PathBuf> = None;
    let mut out_dir: Option<PathBuf> = None;
    let mut exporter: Option<PathBuf> = None;
    let mut jobs: usize = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut include_proofs = false;
    let mut shared_exprs = false;
    let mut max_decls: Option<usize> = None;
    let mut timeout_s: u64 = 600;
    let mut path_prefix: Option<String> = None;
    let mut limit: Option<usize> = None;
    let mut retry_failed = false;
    let mut verify_artifacts = false;
    let mut toolchain_libdir: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        let flag = args[i].as_str();
        match flag {
            "--verify-artifacts" => {
                verify_artifacts = true;
                i += 1;
                continue;
            }
            "--include-proofs" => {
                include_proofs = true;
                i += 1;
                continue;
            }
            "--shared-exprs" => {
                shared_exprs = true;
                i += 1;
                continue;
            }
            "--retry-failed" => {
                retry_failed = true;
                i += 1;
                continue;
            }
            "--sync-db" | "--olean-root" | "--out" | "--exporter" | "--prefix"
            | "--toolchain-libdir" => {
                let v = match parse_str_flag(flag, args.get(i + 1)) {
                    Ok(v) => v,
                    Err(c) => return c,
                };
                match flag {
                    "--sync-db" => sync_db = Some(PathBuf::from(v)),
                    "--olean-root" => olean_root = Some(PathBuf::from(v)),
                    "--out" => out_dir = Some(PathBuf::from(v)),
                    "--exporter" => exporter = Some(PathBuf::from(v)),
                    "--toolchain-libdir" => toolchain_libdir = Some(PathBuf::from(v)),
                    _ => path_prefix = Some(v),
                }
            }
            "--jobs" | "--max" | "--timeout-s" | "--limit" => {
                let v = match parse_usize_flag(flag, args.get(i + 1)) {
                    Ok(v) => v,
                    Err(c) => return c,
                };
                match flag {
                    "--jobs" => jobs = v.max(1),
                    "--max" => max_decls = Some(v),
                    "--timeout-s" => timeout_s = v as u64,
                    _ => limit = Some(v),
                }
            }
            other => return emit_error("usage", format!("unknown flag: {other}")),
        }
        i += 2;
    }
    let (Some(sync_db), Some(olean_root), Some(out_dir), Some(exporter)) =
        (sync_db, olean_root, out_dir, exporter)
    else {
        return emit_error(
            "usage",
            "usage: aleph-ir export-pool --sync-db <sync.sqlite> --olean-root <dir> --out <dir> --exporter <aleph-export-ir> [--jobs N] [--include-proofs] [--shared-exprs] [--max N] [--timeout-s S] [--prefix PATH] [--limit N] [--retry-failed] [--toolchain-libdir DIR] [--verify-artifacts]",
        );
    };
    emit_result(run_export_pool(&ExportPoolConfig {
        sync_db,
        olean_root,
        out_dir,
        exporter,
        toolchain_libdir,
        jobs,
        include_proofs,
        shared_exprs,
        max_decls,
        timeout_s,
        path_prefix,
        limit,
        retry_failed,
        verify_artifacts,
    }))
}

fn parse_corpus_source(
    args: &[String],
    usage: &str,
    extra: &mut dyn FnMut(&str, Option<&String>) -> Option<Result<(), ExitCode>>,
) -> Result<aleph_ir::application::normal_forms_op::CorpusSource, ExitCode> {
    use aleph_ir::application::normal_forms_op::CorpusSource;
    let mut db: Option<String> = None;
    let mut jsonl: Vec<PathBuf> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--db" => {
                db = Some(parse_str_flag("--db", args.get(i + 1))?);
                i += 2;
            }
            "--jsonl" => {
                // `--jsonl a b c` (the usage text's `<file>...`, phase 10.1F)
                // and repeated `--jsonl a --jsonl b` both work.
                let first = parse_str_flag("--jsonl", args.get(i + 1))?;
                if first.starts_with("--") {
                    return Err(emit_error("usage", format!("--jsonl needs a file, got {first}")));
                }
                jsonl.push(PathBuf::from(first));
                i += 2;
                while i < args.len() && !args[i].starts_with("--") {
                    jsonl.push(PathBuf::from(&args[i]));
                    i += 1;
                }
            }
            other => match extra(other, args.get(i + 1)) {
                Some(Ok(())) => i += 2,
                Some(Err(c)) => return Err(c),
                None => return Err(emit_error("usage", format!("unknown flag: {other}"))),
            },
        }
    }
    match (db, jsonl.is_empty()) {
        (Some(d), true) => Ok(CorpusSource::Db(PathBuf::from(d))),
        (None, false) => Ok(CorpusSource::Jsonl(jsonl)),
        _ => Err(emit_error("usage", usage.to_owned())),
    }
}

fn run_normal_forms(args: &[String]) -> ExitCode {
    let usage = "usage: aleph-ir normal-forms (--db <path.sqlite> | --jsonl <file>...) [--min-cluster N] [--limit N] [--member-limit N]";
    let mut opts = aleph_ir::application::normal_forms_op::NormalFormsOptions {
        min_cluster: 2,
        limit: 50,
        member_limit: 20,
    };
    let source = {
        let mut extra = |flag: &str, val: Option<&String>| -> Option<Result<(), ExitCode>> {
            let slot = match flag {
                "--min-cluster" => &mut opts.min_cluster,
                "--limit" => &mut opts.limit,
                "--member-limit" => &mut opts.member_limit,
                _ => return None,
            };
            Some(parse_usize_flag(flag, val).map(|v| *slot = v))
        };
        match parse_corpus_source(args, usage, &mut extra) {
            Ok(s) => s,
            Err(c) => return c,
        }
    };
    emit_result(aleph_ir::application::normal_forms_op::normal_forms(&source, &opts))
}

fn run_axiom_census(args: &[String]) -> ExitCode {
    let usage = "usage: aleph-ir axiom-census (--db <path.sqlite> | --jsonl <file>...) [--limit N] [--witness-max-nodes N]";
    let mut opts = aleph_ir::domain::axiom_census::CensusOptions {
        limit: 200,
        witness_max_nodes: 100_000,
    };
    let source = {
        let mut extra = |flag: &str, val: Option<&String>| -> Option<Result<(), ExitCode>> {
            let slot = match flag {
                "--limit" => &mut opts.limit,
                "--witness-max-nodes" => &mut opts.witness_max_nodes,
                _ => return None,
            };
            Some(parse_usize_flag(flag, val).map(|v| *slot = v))
        };
        match parse_corpus_source(args, usage, &mut extra) {
            Ok(s) => s,
            Err(c) => return c,
        }
    };
    emit_result(aleph_ir::application::normal_forms_op::axiom_census(&source, &opts))
}

fn run_audit_cmd(args: &[String]) -> ExitCode {
    use aleph_ir::application::audit_op::{run_audit, AuditConfig, AuditInput, ProjectInput, VerifyOptions};
    use aleph_ir::application::normal_forms_op::CorpusSource;
    let usage = "usage: aleph-ir audit --out <dir> (--project <lean root> --olean-root <dir> --exporter <aleph-export-ir> [--sync-db P] [--export-dir D] [--prefix P] [--toolchain-libdir D] [--export-timeout-s S] [--lake BIN] | --db <corpus.sqlite> [--whole-project] [--single-environment] | --jsonl <file>... [--whole-project] [--single-environment]) [--exporter <aleph-export-ir>] [--verify-top K] [--verify-max-members N] [--python BIN] [--verifier-root DIR] [--lean BIN] [--import M]... [--lean-path DIR]... [--verify-timeout-s S] [--jobs N] [--cluster-limit N] [--census-limit N] [--hub-limit N] [--unreferenced-limit N]";
    let mut out: Option<PathBuf> = None;
    let mut db: Option<PathBuf> = None;
    let mut jsonl: Vec<PathBuf> = Vec::new();
    let mut project: Option<PathBuf> = None;
    let mut olean_root: Option<PathBuf> = None;
    let mut exporter: Option<PathBuf> = None;
    let mut sync_db: Option<PathBuf> = None;
    let mut export_dir: Option<PathBuf> = None;
    let mut prefix: Option<String> = None;
    let mut toolchain_libdir: Option<PathBuf> = None;
    let mut lake = PathBuf::from("lake");
    let mut export_timeout_s: u64 = 600;
    let mut whole = false;
    let mut single_env = false;
    let mut verify_top: Option<usize> = None;
    let mut max_members: usize = 8;
    let mut python = PathBuf::from("python3");
    let mut verifier_root: Option<PathBuf> = None;
    let mut lean: Option<PathBuf> = None;
    let mut imports: Vec<String> = Vec::new();
    let mut lean_path: Vec<PathBuf> = Vec::new();
    let mut verify_timeout_s: u64 = 1800;
    let mut jobs: usize = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut cluster_limit: usize = 200;
    let mut census_limit: usize = 1000;
    let mut hub_limit: usize = 20;
    let mut unreferenced_limit: usize = 200;
    let mut i = 0;
    while i < args.len() {
        let flag = args[i].as_str();
        if flag == "--whole-project" {
            whole = true;
            i += 1;
            continue;
        }
        if flag == "--single-environment" {
            single_env = true;
            i += 1;
            continue;
        }
        let val = args.get(i + 1);
        let r: Result<(), ExitCode> = match flag {
            "--verify-top" => parse_usize_flag(flag, val).map(|v| verify_top = Some(v)),
            "--verify-max-members" => parse_usize_flag(flag, val).map(|v| max_members = v),
            "--jobs" => parse_usize_flag(flag, val).map(|v| jobs = v.max(1)),
            "--cluster-limit" => parse_usize_flag(flag, val).map(|v| cluster_limit = v),
            "--census-limit" => parse_usize_flag(flag, val).map(|v| census_limit = v),
            "--hub-limit" => parse_usize_flag(flag, val).map(|v| hub_limit = v),
            "--unreferenced-limit" => parse_usize_flag(flag, val).map(|v| unreferenced_limit = v),
            "--export-timeout-s" => parse_usize_flag(flag, val).map(|v| export_timeout_s = v as u64),
            "--verify-timeout-s" => parse_usize_flag(flag, val).map(|v| verify_timeout_s = v as u64),
            _ => match parse_str_flag(flag, val) {
                Err(c) => Err(c),
                Ok(v) => {
                    match flag {
                        "--out" => out = Some(PathBuf::from(v)),
                        "--db" => db = Some(PathBuf::from(v)),
                        "--jsonl" => jsonl.push(PathBuf::from(v)),
                        "--project" => project = Some(PathBuf::from(v)),
                        "--olean-root" => olean_root = Some(PathBuf::from(v)),
                        "--exporter" => exporter = Some(PathBuf::from(v)),
                        "--sync-db" => sync_db = Some(PathBuf::from(v)),
                        "--export-dir" => export_dir = Some(PathBuf::from(v)),
                        "--prefix" => prefix = Some(v),
                        "--toolchain-libdir" => toolchain_libdir = Some(PathBuf::from(v)),
                        "--lake" => lake = PathBuf::from(v),
                        "--python" => python = PathBuf::from(v),
                        "--verifier-root" => verifier_root = Some(PathBuf::from(v)),
                        "--lean" => lean = Some(PathBuf::from(v)),
                        "--import" => imports.push(v),
                        "--lean-path" => lean_path.push(PathBuf::from(v)),
                        other => return emit_error("usage", format!("unknown flag: {other}\n{usage}")),
                    }
                    Ok(())
                }
            },
        };
        if let Err(c) = r {
            return c;
        }
        i += 2;
    }
    let Some(out_dir) = out else {
        return emit_error("usage", usage);
    };
    let verify_exporter = exporter.clone();
    let input = match (project, db, jsonl.is_empty()) {
        (Some(root), None, true) => {
            let (Some(olean_root), Some(exporter)) = (olean_root, exporter) else {
                return emit_error("usage", format!("--project needs --olean-root and --exporter\n{usage}"));
            };
            if whole || single_env {
                return emit_error("usage", "--whole-project and --single-environment are decided by the export for --project");
            }
            AuditInput::Project(ProjectInput {
                root,
                olean_root,
                exporter,
                sync_db: sync_db.unwrap_or_else(|| out_dir.join("sync.sqlite")),
                export_dir: export_dir.unwrap_or_else(|| out_dir.join("export")),
                jobs,
                prefix,
                toolchain_libdir,
                timeout_s: export_timeout_s,
                lake,
            })
        }
        (None, Some(d), true) => AuditInput::Corpus { source: CorpusSource::Db(d), whole_project: whole, single_environment: single_env },
        (None, None, false) => AuditInput::Corpus { source: CorpusSource::Jsonl(jsonl), whole_project: whole, single_environment: single_env },
        _ => return emit_error("usage", usage),
    };
    let verify = verify_top.map(|top| VerifyOptions {
        top,
        max_members,
        python,
        module_root: verifier_root.unwrap_or_else(|| {
            PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../omega_engine/alephir")
        }),
        lean,
        extra_imports: imports,
        lean_path,
        timeout_s: verify_timeout_s,
        exporter: verify_exporter,
    });
    emit_result(run_audit(&AuditConfig {
        input,
        out_dir,
        verify,
        cluster_limit,
        census_limit,
        hub_limit,
        unreferenced_limit,
    }))
}

fn run_mine_schemas(args: &[String]) -> ExitCode {
    use aleph_ir::application::schema_mine_op::{mine_schemas, MineOptions};
    let usage = "usage: aleph-ir mine-schemas --train <jsonl>... --heldout <jsonl>... [--rules <jsonl>] [--train-source <.lean>] [--heldout-source <.lean>] [--out <dir>] [--pair-window N] [--min-weight N] [--max-candidates N] [--egraph-node-budget N] [--egraph-iterations N] [--limit N]";
    let mut o = MineOptions::default();
    let mut i = 0;
    while i < args.len() {
        let flag = args[i].as_str();
        let val = args.get(i + 1);
        let path = || val.map(std::path::PathBuf::from);
        let r: Result<(), ExitCode> = match flag {
            "--train" | "--heldout" | "--rules" | "--train-source" | "--heldout-source" | "--out" => match path() {
                None => Err(emit_error("usage", usage)),
                Some(p) => {
                    match flag {
                        "--train" => o.train.push(p),
                        "--heldout" => o.heldout.push(p),
                        "--rules" => o.rules.push(p),
                        "--train-source" => o.train_sources.push(p),
                        "--heldout-source" => o.heldout_sources.push(p),
                        _ => o.out_dir = Some(p),
                    }
                    Ok(())
                }
            },
            "--pair-window" => parse_usize_flag(flag, val).map(|v| o.pair_window = v),
            "--min-weight" => parse_usize_flag(flag, val).map(|v| o.min_weight = v),
            "--max-candidates" => parse_usize_flag(flag, val).map(|v| o.max_candidates = v),
            "--egraph-node-budget" => parse_usize_flag(flag, val).map(|v| o.egraph_node_budget = v),
            "--egraph-iterations" => parse_usize_flag(flag, val).map(|v| o.egraph_iterations = v),
            "--limit" => parse_usize_flag(flag, val).map(|v| o.limit = v),
            _ => Err(emit_error("usage", usage)),
        };
        if let Err(c) = r {
            return c;
        }
        i += 2;
    }
    // Deep ExportIR trees recurse; run on a large stack.
    match std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(move || mine_schemas(&o))
        .map(|h| h.join())
    {
        Ok(Ok(result)) => emit_result(result),
        _ => emit_error("internal", "mining thread failed"),
    }
}

fn run_archive_statements(args: &[String]) -> ExitCode {
    use aleph_ir::application::schema_mine_op::archive_statements;
    let usage = "usage: aleph-ir archive-statements --archive <file> --out <jsonl>";
    let (mut archive, mut out) = (None, None);
    let mut i = 0;
    while i < args.len() {
        match (args[i].as_str(), args.get(i + 1)) {
            ("--archive", Some(v)) => archive = Some(std::path::PathBuf::from(v)),
            ("--out", Some(v)) => out = Some(std::path::PathBuf::from(v)),
            _ => return emit_error("usage", usage),
        }
        i += 2;
    }
    let (Some(archive), Some(out)) = (archive, out) else { return emit_error("usage", usage) };
    // Review 1872 F8: a failed decode leaves nothing at --out (an earlier
    // output there would read as this archive's statements); a success is
    // written to a temporary file and renamed into place.
    let clear = |out: &std::path::Path| {
        if out.is_file() {
            let _ = std::fs::remove_file(out);
        }
    };
    let bytes = match memory_cap::read_capped("archive-statements", &archive) {
        Ok(b) => b,
        Err(e) if e.kind() == std::io::ErrorKind::OutOfMemory => {
            clear(&out);
            return emit_result::<serde_json::Value>(Ok(MathematicalOutcome::Refused(
                aleph_ir::outcome::RefusalReason::new(memory_cap::REFUSAL_CODE, e.to_string()),
            )))
        }
        Err(e) => {
            clear(&out);
            return emit_error("io", format!("{}: {e}", archive.display()));
        }
    };
    let res = std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(move || archive_statements(&bytes))
        .map(|h| h.join());
    use aleph_ir::outcome::MathematicalOutcome;
    let lines = match res {
        Ok(Ok(Ok(v))) => v,
        Ok(Ok(Err(r))) => {
            clear(&out);
            return emit_result::<serde_json::Value>(Ok(MathematicalOutcome::Refused(r)));
        }
        _ => {
            clear(&out);
            return emit_error("internal", "decode thread failed");
        }
    };
    let mut text = String::new();
    for l in &lines {
        text.push_str(&l.to_string());
        text.push('\n');
    }
    let tmp = out.with_extension(format!("tmp.{}", std::process::id()));
    if let Err(e) = std::fs::write(&tmp, text).and_then(|_| std::fs::rename(&tmp, &out)) {
        let _ = std::fs::remove_file(&tmp);
        clear(&out);
        return emit_error("io", format!("{}: {e}", out.display()));
    }
    emit_result(Ok(MathematicalOutcome::Accepted(
        serde_json::json!({"entries": lines.len(), "out": out.display().to_string()}),
    )))
}

fn main() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    if let Some(i) = args.iter().position(|a| a == "--memory-report") {
        args.remove(i);
        MEMORY_REPORT.store(true, std::sync::atomic::Ordering::Relaxed);
    }
    let env = std::env::var(memory_cap::ENV_VAR).ok();
    match memory_cap::resolve(&mut args, env.as_deref()) {
        Ok((setting, source)) => {
            let _ = CAP_SOURCE.set(source.as_str());
            memory_cap::install(setting, on_memory_trip);
        }
        Err(e) => return emit_error("usage", e),
    }
    let code = dispatch(&args);
    if MEMORY_REPORT.load(std::sync::atomic::Ordering::Relaxed) {
        print_memory_report();
    }
    code
}

fn run_shared_correspondence(args: &[String]) -> ExitCode {
    let usage = "usage: aleph-ir shared-correspondence --shared <shared.jsonl> --tree <tree.jsonl> [--parse-limit BYTES]";
    let (mut shared, mut tree, mut limit) = (None, None, 32usize << 20);
    let mut i = 0;
    while i < args.len() {
        match (args[i].as_str(), args.get(i + 1)) {
            ("--shared", Some(v)) => shared = Some(std::path::PathBuf::from(v)),
            ("--tree", Some(v)) => tree = Some(std::path::PathBuf::from(v)),
            ("--parse-limit", v) => match parse_usize_flag("--parse-limit", v) {
                Ok(n) => limit = n,
                Err(code) => return code,
            },
            _ => return emit_error("usage", usage),
        }
        i += 2;
    }
    let (Some(shared), Some(tree)) = (shared, tree) else { return emit_error("usage", usage) };
    emit_result(aleph_ir::application::shared_check_op::run_correspondence(&shared, &tree, limit))
}

fn run_acquire_cmd(args: &[String]) -> ExitCode {
    let usage = "usage: aleph-ir acquire --audit <audit-dir> --out <dir> --source-revision <rev> --acquired-at <RFC3339> [--license-spdx ID] [--license-file PATH] [--independent-check kernel.txt]";
    let mut a = aleph_ir::application::acquire_op::AcquireArgs {
        audit_dir: Default::default(), out: Default::default(), source_revision: String::new(), acquired_at: String::new(),
        license_spdx: "Apache-2.0".into(), license_file: None, independent_check: None,
    };
    let mut i = 0;
    while i < args.len() {
        let Some(v) = args.get(i + 1) else { return emit_error("usage", usage) };
        match args[i].as_str() {
            "--audit" => a.audit_dir = v.into(),
            "--out" => a.out = v.into(),
            "--source-revision" => a.source_revision = v.clone(),
            "--acquired-at" => a.acquired_at = v.clone(),
            "--license-spdx" => a.license_spdx = v.clone(),
            "--license-file" => a.license_file = Some(v.into()),
            "--independent-check" => a.independent_check = Some(v.into()),
            _ => return emit_error("usage", usage),
        }
        i += 2;
    }
    if a.audit_dir.as_os_str().is_empty() || a.out.as_os_str().is_empty() || a.source_revision.is_empty() || a.acquired_at.is_empty() {
        return emit_error("usage", usage);
    }
    emit_result(aleph_ir::application::acquire_op::run_acquire(&a))
}

fn run_dataset_cmd(args: &[String]) -> ExitCode {
    let usage = "usage: aleph-ir dataset --acquisition <acquire-out> --out <new-dir> --split-seed <seed> [--source-root <project>] [--revocations ids.txt] [--obstructions obstructions.jsonl]";
    let mut a = aleph_ir::application::dataset_op::DatasetArgs {
        acquisition: Default::default(), out: Default::default(), split_seed: String::new(),
        source_root: None, revocations: None, obstructions: None,
    };
    let mut i = 0;
    while i < args.len() {
        let Some(v) = args.get(i + 1) else { return emit_error("usage", usage) };
        match args[i].as_str() {
            "--acquisition" => a.acquisition = v.into(),
            "--out" => a.out = v.into(),
            "--split-seed" => a.split_seed = v.clone(),
            "--source-root" => a.source_root = Some(v.into()),
            "--revocations" => a.revocations = Some(v.into()),
            "--obstructions" => a.obstructions = Some(v.into()),
            _ => return emit_error("usage", usage),
        }
        i += 2;
    }
    if a.acquisition.as_os_str().is_empty() || a.out.as_os_str().is_empty() || a.split_seed.is_empty() {
        return emit_error("usage", usage);
    }
    emit_result(aleph_ir::application::dataset_op::run_dataset(&a))
}

fn dispatch(args: &[String]) -> ExitCode {
    match args.first().map(String::as_str) {
        Some("dag-stats") => run_dag_stats(&args[1..]),
        Some("verify-witness") => run_verify_witness(&args[1..]),
        Some("ingest") => run_ingest(&args[1..]),
        Some("query") => run_query(&args[1..]),
        Some("inspect") => run_inspect(&args[1..]),
        Some("analyze-families") => run_analyze_families(&args[1..]),
        Some("backfill") => run_backfill(&args[1..]),
        Some("deps") => run_deps(&args[1..]),
        Some("component-witness") => run_component_witness(),
        Some("inventory") => run_inventory(&args[1..]),
        Some("generalize") => run_generalize(&args[1..]),
        Some("detect") => run_detect_cmd(&args[1..]),
        Some("compress") => run_compress_cmd(&args[1..]),
        Some("account") => run_account(&args[1..]),
        Some("sync") => run_sync_cmd(&args[1..]),
        Some("export-pool") => run_export_pool_cmd(&args[1..]),
        Some("normal-forms") => run_normal_forms(&args[1..]),
        Some("axiom-census") => run_axiom_census(&args[1..]),
        Some("audit") => run_audit_cmd(&args[1..]),
        Some("mine-schemas") => run_mine_schemas(&args[1..]),
        Some("archive-statements") => run_archive_statements(&args[1..]),
        Some("shared-correspondence") => run_shared_correspondence(&args[1..]),
        Some("acquire") => run_acquire_cmd(&args[1..]),
        Some("dataset") => run_dataset_cmd(&args[1..]),
        _ => emit_error(
            "usage",
            "usage: aleph-ir <dag-stats|verify-witness|ingest|query|inspect|analyze-families|backfill|deps|component-witness|inventory|generalize|detect|compress|account|sync|export-pool|normal-forms|axiom-census|audit|mine-schemas|archive-statements|shared-correspondence> [args...]",
        ),
    }
}
