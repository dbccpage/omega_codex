//! Rewrite dag/derivation_dag.json to name the Rust checks that replaced the repository's
//! Python (see `checks_g03::migrate_rust_checks`). Deterministic and idempotent.
//!
//! Usage: migrate_dag_to_rust_checks [--check]
//!   --check   write nothing; exit 1 if a run would change the file

use checks_g03::migrate_rust_checks::{check_migrated, migrate_text};
use std::process::ExitCode;

fn main() -> ExitCode {
    let check_only = match std::env::args().nth(1).as_deref() {
        None => false,
        Some("--check") => true,
        Some(other) => {
            eprintln!("usage: migrate_dag_to_rust_checks [--check] (unknown argument {other})");
            return ExitCode::from(2);
        }
    };
    let root = codex_check_common::repo_root();
    let path = root.join("dag/derivation_dag.json");
    let run = || -> Result<bool, String> {
        let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let (new_text, report) = migrate_text(&root, &text)?;
        check_migrated(&new_text)?;
        println!("nodes with a checks list: {}", report.nodes_with_checks_key);
        println!("python_checks entries read: {}", report.python_entries);
        println!("rust_checks entries written: {}", report.rust_entries);
        println!("legacy_audit_scripts entries written: {}", report.legacy_audit_entries);
        println!("entries with no Rust check: {}", report.dropped.len());
        for (py, why) in &report.dropped {
            println!("  dropped {py}: {why}");
        }
        println!("python_module -> rust_module: {}", report.python_modules);
        for py in &report.python_modules_unported {
            println!("  python_module removed (module not ported): {py}");
        }
        println!("status_detail renames: {}", report.status_renames);
        println!("prose phrases rewritten: {}", report.phrases);
        println!("prose paths rewritten: {}", report.prose_paths.len());
        for (old, new) in &report.prose_paths {
            println!("  {old} -> {new}");
        }
        println!("prose paths left (no Rust file replaces them): {}", report.prose_unmapped.len());
        for p in &report.prose_unmapped {
            println!("  left {p}");
        }
        let changed = new_text != text;
        if changed && !check_only {
            std::fs::write(&path, &new_text).map_err(|e| format!("{}: {e}", path.display()))?;
        }
        println!("{}", if !changed { "unchanged" } else if check_only { "would change" } else { "written" });
        Ok(changed)
    };
    match run() {
        Ok(changed) if changed && check_only => ExitCode::from(1),
        Ok(_) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("migrate_dag_to_rust_checks: {e}");
            ExitCode::from(1)
        }
    }
}
