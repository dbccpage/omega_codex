//! Sovereign CLI gate for DAG v2 (`dag_v2_gate`).

use checks_g03::dag_v2::{
    quarantined_load_failure, verify_proposal, verify_store, FsStoreReader, GateReceipt,
    GateStatus, ProposalV2, TargetKind, VerifyMode, VerifyOptions,
};
use std::path::PathBuf;
use std::process::ExitCode;

struct CliConfig {
    root: PathBuf,
    repo_root: PathBuf,
    mode: VerifyMode,
    proposal: Option<PathBuf>,
    target_node: Option<String>,
    target_edge: Option<String>,
    receipt_out: Option<PathBuf>,
    json: bool,
    run_checks: bool,
    fail_on_skips: bool,
    require_explicit_correspondence: bool,
}

fn print_usage() {
    eprintln!(
        "Usage: dag_v2_gate verify --root <dag/v2> [--repo-root <path>] [--mode strict|migrated-baseline] \
         [--proposal <proposal.json>] [--target-node <id>] [--target-edge <id>] \
         [--receipt-out <path>] [--json] [--run-checks] [--fail-on-skips] [--require-explicit-correspondence]"
    );
}

fn parse_args() -> Result<CliConfig, String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() || args[0] != "verify" {
        return Err("Expected subcommand 'verify'".to_string());
    }
    let repo_default = codex_check_common::repo_root();
    let mut root: Option<PathBuf> = None;
    let mut repo_root: Option<PathBuf> = None;
    let mut mode = VerifyMode::Strict;
    let mut proposal: Option<PathBuf> = None;
    let mut target_node: Option<String> = None;
    let mut target_edge: Option<String> = None;
    let mut receipt_out: Option<PathBuf> = None;
    let mut json = false;
    let mut run_checks = false;
    let mut fail_on_skips = false;
    let mut require_explicit_correspondence = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--root" => {
                i += 1;
                let v = args.get(i).ok_or_else(|| "Missing value for --root".to_string())?;
                root = Some(PathBuf::from(v));
            }
            "--repo-root" => {
                i += 1;
                let v = args.get(i).ok_or_else(|| "Missing value for --repo-root".to_string())?;
                repo_root = Some(PathBuf::from(v));
            }
            "--mode" => {
                i += 1;
                let v = args.get(i).ok_or_else(|| "Missing value for --mode".to_string())?;
                mode = match v.as_str() {
                    "strict" => VerifyMode::Strict,
                    "migrated-baseline" => VerifyMode::MigratedBaseline,
                    other => return Err(format!("Invalid --mode '{other}' (expected strict or migrated-baseline)")),
                };
            }
            "--proposal" => {
                i += 1;
                let v = args.get(i).ok_or_else(|| "Missing value for --proposal".to_string())?;
                proposal = Some(PathBuf::from(v));
            }
            "--target-node" => {
                i += 1;
                let v = args.get(i).ok_or_else(|| "Missing value for --target-node".to_string())?;
                target_node = Some(v.clone());
            }
            "--target-edge" => {
                i += 1;
                let v = args.get(i).ok_or_else(|| "Missing value for --target-edge".to_string())?;
                target_edge = Some(v.clone());
            }
            "--receipt-out" => {
                i += 1;
                let v = args.get(i).ok_or_else(|| "Missing value for --receipt-out".to_string())?;
                receipt_out = Some(PathBuf::from(v));
            }
            "--json" => json = true,
            "--run-checks" => run_checks = true,
            "--fail-on-skips" => fail_on_skips = true,
            "--require-explicit-correspondence" => require_explicit_correspondence = true,
            "-h" | "--help" => return Err("help".to_string()),
            other => return Err(format!("Unknown argument: {other}")),
        }
        i += 1;
    }

    let resolved_repo = repo_root.unwrap_or(repo_default);
    let raw_root = root.ok_or_else(|| "Missing required --root <dag/v2>".to_string())?;
    let resolved_root = if raw_root.is_absolute() {
        raw_root
    } else {
        resolved_repo.join(raw_root)
    };

    Ok(CliConfig {
        root: resolved_root,
        repo_root: resolved_repo,
        mode,
        proposal,
        target_node,
        target_edge,
        receipt_out,
        json,
        run_checks,
        fail_on_skips,
        require_explicit_correspondence,
    })
}

fn write_receipt_file(path: &PathBuf, receipt: &GateReceipt) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    }
    let mut rendered = serde_json::to_string_pretty(receipt).map_err(|e| e.to_string())?;
    rendered.push('\n');
    std::fs::write(path, rendered.as_bytes()).map_err(|e| format!("{}: {e}", path.display()))
}

fn main() -> ExitCode {
    let cfg = match parse_args() {
        Ok(c) => c,
        Err(msg) => {
            if msg != "help" {
                eprintln!("Error: {msg}");
            }
            print_usage();
            return ExitCode::from(2);
        }
    };

    let reader = FsStoreReader::new(cfg.repo_root.clone(), cfg.root.clone());
    let mut opts = VerifyOptions::new(cfg.repo_root.clone(), cfg.root.clone());
    opts.mode = cfg.mode;
    opts.target_node = cfg.target_node;
    opts.target_edge = cfg.target_edge;
    opts.run_checks = cfg.run_checks;
    opts.fail_on_skips = cfg.fail_on_skips;
    opts.require_explicit_correspondence = cfg.require_explicit_correspondence;

    let receipt = if let Some(prop_path) = &cfg.proposal {
        let abs = if prop_path.is_absolute() {
            prop_path.clone()
        } else {
            cfg.repo_root.join(prop_path)
        };
        let target_id = prop_path
            .file_stem()
            .and_then(|s| s.to_str())
            .filter(|s| !s.is_empty())
            .unwrap_or("proposal")
            .to_string();
        match std::fs::read(&abs) {
            Ok(bytes) => match serde_json::from_slice::<ProposalV2>(&bytes) {
                Ok(proposal) => verify_proposal(&reader, &proposal, &opts),
                Err(e) => {
                    if !cfg.json && cfg.receipt_out.is_none() {
                        eprintln!("Invalid ProposalV2 JSON: {}: {e}", abs.display());
                        return ExitCode::from(1);
                    }
                    quarantined_load_failure(
                        &target_id,
                        TargetKind::Proposal,
                        VerifyMode::Strict,
                        format!("Invalid ProposalV2 JSON ({}): {e}", abs.display()),
                    )
                }
            },
            Err(e) => {
                if !cfg.json && cfg.receipt_out.is_none() {
                    eprintln!("Cannot read proposal file: {}: {e}", abs.display());
                    return ExitCode::from(1);
                }
                quarantined_load_failure(
                    &target_id,
                    TargetKind::Proposal,
                    VerifyMode::Strict,
                    format!("Cannot read proposal file ({}): {e}", abs.display()),
                )
            }
        }
    } else {
        verify_store(&reader, &opts)
    };

    if let Some(out_path) = &cfg.receipt_out {
        if let Err(e) = write_receipt_file(out_path, &receipt) {
            eprintln!("Failed to write receipt: {e}");
            return ExitCode::from(1);
        }
    }

    if cfg.json {
        match serde_json::to_string_pretty(&receipt) {
            Ok(s) => println!("{s}"),
            Err(e) => {
                eprintln!("Failed to serialize receipt: {e}");
                return ExitCode::from(1);
            }
        }
    } else {
        println!(
            "dag_v2_gate status={:?} mode={} target={} receipt_sha256={}",
            receipt.status,
            receipt.mode.as_str(),
            receipt.target_id,
            receipt.receipt_sha256
        );
        for c in &receipt.checks {
            println!(
                "  [{status}] {id:?} (failures={}, warnings={})",
                c.failures.len(),
                c.warnings.len(),
                status = c.status,
                id = c.id
            );
            for f in c.failures.iter().take(5) {
                println!("    FAIL: {f}");
            }
        }
    }

    match receipt.status {
        GateStatus::Pass => ExitCode::from(0),
        GateStatus::Blocked | GateStatus::Quarantined => ExitCode::from(1),
    }
}
