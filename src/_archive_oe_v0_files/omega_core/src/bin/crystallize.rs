//! CLI entry point for the Omega Engine Crystallizer.
//!
//! Usage:
//!   cargo run --bin crystallize
//!   cargo run --bin crystallize -- --config omega_engine.yaml --project-root .
//!   cargo run --bin crystallize -- --dry-run
//!
//! This is how you "turn the key." After a reasoning run produces traces,
//! you run this binary. It reads the traces, finds recurring failure patterns,
//! generates Lean proofs and Rust lambdas, and integrates them into the Tower.

use std::path::PathBuf;

fn main() {
    let args: Vec<String> = std::env::args().collect();

    let mut config_path = PathBuf::from("omega_engine.yaml");
    let mut project_root = PathBuf::from(".");
    let mut dry_run = false;

    // Simple arg parsing (no clap dependency needed for this)
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--config" => {
                i += 1;
                if i < args.len() {
                    config_path = PathBuf::from(&args[i]);
                }
            }
            "--project-root" => {
                i += 1;
                if i < args.len() {
                    project_root = PathBuf::from(&args[i]);
                }
            }
            "--dry-run" => {
                dry_run = true;
            }
            "--help" | "-h" => {
                print_help();
                return;
            }
            other => {
                eprintln!("Unknown argument: {}", other);
                print_help();
                std::process::exit(1);
            }
        }
        i += 1;
    }

    println!("=== OMEGA ENGINE CRYSTALLIZER ===");
    println!("Config:       {}", config_path.display());
    println!("Project root: {}", project_root.display());
    println!("Dry run:      {}", dry_run);
    println!();

    // Load config
    let config = match anomalon_core::omega_engine::config::OmegaConfig::load(&config_path) {
        Ok(c) => c,
        Err(e) => {
            eprintln!(
                "Failed to load config from {}: {}",
                config_path.display(),
                e
            );
            std::process::exit(1);
        }
    };

    // Validate config
    let errors = config.validate();
    if !errors.is_empty() {
        eprintln!("Config validation failed:");
        for err in &errors {
            eprintln!("  - {}", err);
        }
        std::process::exit(1);
    }

    if dry_run {
        // In dry-run mode, just mine motifs and report them without forging anything
        println!("[DRY RUN] Mining motifs only...\n");
        let miner = anomalon_core::omega_engine::omega_engine_motifs::MotifMiner::new(
            project_root
                .join("unified_oe_trace.jsonl")
                .to_str()
                .unwrap_or(""),
        );
        match miner.top_motifs(10) {
            Ok(motifs) => {
                if motifs.is_empty() {
                    println!("No obstruction motifs found. Trace database may be empty.");
                } else {
                    println!("Top {} motifs:", motifs.len());
                    for (i, m) in motifs.iter().enumerate() {
                        println!(
                            "  {}. [score={:.2}] {} (freq={}, trap={})",
                            i + 1,
                            m.motif_score,
                            m.subgraph_signature,
                            m.frequency,
                            m.primary_trap_detector
                        );
                    }
                }
            }
            Err(e) => {
                eprintln!("MotifMiner failed: {}", e);
                eprintln!("(Is there a unified_oe_trace.jsonl in your project root?)");
            }
        }
        return;
    }

    // Run the crystallization cycle
    let mut crystallizer =
        anomalon_core::omega_engine::omega_engine_crystallizer::Crystallizer::new(
            &config,
            &project_root,
        );

    let (events, injection) = crystallizer.run_cycle();

    // Summary
    println!("\n=== CRYSTALLIZATION SUMMARY ===");
    let succeeded = events.iter().filter(|e| e.tower_integrated).count();
    let failed = events.len() - succeeded;
    println!("Total motifs processed: {}", events.len());
    println!("Successfully crystallized: {}", succeeded);
    println!("Failed/vetoed: {}", failed);

    for event in &events {
        let icon = if event.tower_integrated { "✓" } else { "✗" };
        println!(
            "  {} [L{:03}] {} — {}",
            icon,
            event.lambda_id.unwrap_or(0),
            event.motif_signature,
            event.summary
        );
    }

    // QUIP Injection summary
    if let Some(ref inj) = injection {
        println!("\n=== QUIP INJECTION ===");
        println!(
            "Rank: {} / {} fragments",
            inj.rank,
            inj.fragment_labels.len()
        );
        for (i, (label, &eigenval)) in inj
            .fragment_labels
            .iter()
            .zip(inj.eigenvalues.iter())
            .enumerate()
            .take(5)
        {
            println!("  λ{} = {:.4}  ({})", i, eigenval, label);
        }
    }

    if succeeded > 0 {
        println!("\n🏗️  Tower updated. Run `cargo check` to verify.");
    }
}

fn print_help() {
    println!("Omega Engine Crystallizer — Autopoietic Lambda Synthesis");
    println!();
    println!("USAGE:");
    println!("  cargo run --bin crystallize [OPTIONS]");
    println!();
    println!("OPTIONS:");
    println!("  --config <FILE>        Path to omega_engine.yaml (default: omega_engine.yaml)");
    println!("  --project-root <DIR>   Project root directory (default: .)");
    println!("  --dry-run              Mine motifs only, don't forge anything");
    println!("  -h, --help             Show this help");
}
