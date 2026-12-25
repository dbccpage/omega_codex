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

use aleph_ir::expr::{analyze_jsonl, verify_witness, Budget};
use aleph_ir::outcome::{
    EngineEnvelope, EngineError, MathematicalOutcome, ObstructionWitness,
};
use aleph_ir::store::{
    analyze_families, backfill_deps_and_sigs, ingest_jsonl, inspect_declaration,
    query_declarations, query_deps_scoped, IngestConfig, QueryFilter,
};
use aleph_ir::inventory::{
    canon_module, decide_artifact_reuse, fingerprint_dependencies, inventory_tree,
    FingerprintNode, ReuseInputs,
};
use aleph_ir::{display_class_count, stable_class_count, witness_paths};
use serde_json::json;
use std::fs::File;
use std::io::{self, BufReader};
use std::path::PathBuf;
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

fn parse_i64_flag(flag: &str, val: Option<&String>) -> Result<i64, ExitCode> {
    let raw = val.ok_or_else(|| emit_error("usage", format!("missing value for {flag}")))?;
    raw.parse::<i64>()
        .map_err(|e| emit_error("usage", format!("invalid integer for {flag}: {e}")))
}

fn parse_str_flag(flag: &str, val: Option<&String>) -> Result<String, ExitCode> {
    val.cloned()
        .ok_or_else(|| emit_error("usage", format!("missing value for {flag}")))
}

fn emit_result<T: serde::Serialize>(result: aleph_ir::outcome::EngineResult<T>) -> ExitCode {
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
    let witness: ObstructionWitness = match serde_json::from_str(&witness_text) {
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
    let mut batch_size: usize = 25;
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
    emit_result(analyze_families(&PathBuf::from(db_path), min_cluster, limit))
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
        return emit_error(
            "usage",
            "usage: aleph-ir backfill --db <path.sqlite>",
        );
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
    emit_json(&EngineEnvelope::wrap(outcome));
    ExitCode::from(exit)
}

fn read_json_input(path: &str) -> Result<serde_json::Value, ExitCode> {
    let text = if path == "-" {
        io::read_to_string(io::stdin())
            .map_err(|e| emit_error("io-error", format!("stdin: {e}")))?
    } else {
        std::fs::read_to_string(path).map_err(|e| emit_error("io-error", format!("{path}: {e}")))?
    };
    serde_json::from_str(&text).map_err(|e| emit_error("usage", format!("invalid JSON input: {e}")))
}

/// `aleph-ir inventory` — computational core ported from
/// `omega_engine_one_aleph_ir/aleph_ir/inventory.py` + converge.py
/// `inventory_tree`. SQLite three-pass scan and the Lean header
/// grammar are fenced to slice 2. AuthorityEffect: None; digests are
/// invalidation indexes, not certificates.
fn run_inventory(args: &[String]) -> ExitCode {
    match args.first().map(String::as_str) {
        Some("canon") => {
            let names: Vec<String> = args[1..].iter().map(|n| canon_module(n)).collect();
            emit_json(&json!({ "canon": names }));
            ExitCode::from(0)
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
            emit_json(&fingerprint_dependencies(&nodes));
            ExitCode::from(0)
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
            emit_json(&decide_artifact_reuse(&inputs));
            ExitCode::from(0)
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
            match inventory_tree(&repo, &revision, &out, &prefixes) {
                Ok(summary) => {
                    emit_json(&summary);
                    ExitCode::from(0)
                }
                Err(detail) => emit_error("inventory-tree", detail),
            }
        }
        _ => emit_error(
            "usage",
            "usage: aleph-ir inventory <canon|fingerprint|reuse|tree> [args...]",
        ),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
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
        _ => emit_error(
            "usage",
            "usage: aleph-ir <dag-stats|verify-witness|ingest|query|inspect|analyze-families|backfill|deps|component-witness|inventory> [args...]",
        ),
    }
}
