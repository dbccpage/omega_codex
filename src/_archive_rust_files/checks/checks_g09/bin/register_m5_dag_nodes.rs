//! Register the 64 Milestone 5 WDP nodes (TFQ-0615 to TFQ-0678) in
//! `dag/derivation_dag.json`. On the committed DAG the nodes are present and the
//! command only reports that.
//!
//! When the nodes are absent, the Python original validated the enlarged DAG in
//! memory before writing it. That validator belongs to another check group and is
//! not linked here, so this command then stops without writing unless
//! `--skip-validation` is given; run `validate_derivation_dag` afterwards.

use checks_g09::pyjson::{dumps, parse_bytes};
use checks_g09::register_m5::{derived_count, register, FIRST_ID, PAPERS_DATA, PAPERS_DIR};
use codex_check_common::repo_path;

fn run() -> Result<i32, String> {
    let skip_validation = std::env::args().skip(1).any(|a| a == "--skip-validation");
    let dag_path = repo_path("dag/derivation_dag.json");
    let load = |rel: &str| {
        let p = repo_path(rel);
        let raw = std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        parse_bytes(&raw).map_err(|e| format!("{}: {e}", p.display()))
    };
    let mut data = load("dag/derivation_dag.json")?;
    let papers = load(PAPERS_DATA)?;
    let read_paper = |name: &str| std::fs::read_to_string(repo_path(PAPERS_DIR).join(name)).map_err(|e| e.to_string());
    if !register(&mut data, &papers, &read_paper)? {
        println!("{FIRST_ID} already in DAG nodes. Skipping append.");
        return Ok(0);
    }
    let len = |key: &str| data.get(key).and_then(|v| v.as_arr()).map(|v| v.len()).unwrap_or(0);
    println!("Total nodes after expansion: {}", len("nodes"));
    println!("Total edges after expansion: {}", len("edges"));
    println!("DERIVED bucket count: {}", derived_count(&data));
    if !skip_validation {
        eprintln!(
            "not written: the enlarged DAG has not been validated here. Rerun with \
             --skip-validation and then run validate_derivation_dag."
        );
        return Ok(1);
    }
    std::fs::write(&dag_path, dumps(&data, Some(2), true)).map_err(|e| format!("{}: {e}", dag_path.display()))?;
    println!("Wrote updated DAG to {} (not validated)", dag_path.display());
    Ok(0)
}

fn main() {
    match run() {
        Ok(code) => std::process::exit(code),
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(1);
        }
    }
}
