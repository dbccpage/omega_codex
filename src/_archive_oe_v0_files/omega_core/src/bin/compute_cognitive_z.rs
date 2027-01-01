//! # Cognitive Partition Function Z(UGT) — Free Energy of the Reasoning Space
//!
//! Reads `unified_oe_trace.jsonl` and computes the partition function of the
//! Omega Engine's reasoning space by treating each trace as a Feynman history.
//!
//! ## Mathematical Foundation
//!
//! The action S[s] of a reasoning path s is its topological defect:
//!     S[s] = ||delta_sigma||_1
//!
//! The partition function sums over all recorded histories:
//!     Z = sum_traces exp(-beta * S[trace])
//!
//! The Free Energy is:
//!     F = -ln(Z)
//!
//! ## Interpretation
//!
//! - High F (increasing): "Narrative Hallucination Phase" — reasoning paths
//!   traverse highly curved spaces, local assertions fail to glue globally.
//! - Low F (stabilized): epistemic phase transition achieved — engine finds
//!   flat connections where Omega(Omega) = Omega.
//!
//! ## Usage
//!
//!     cargo run --bin compute_cognitive_z -- [path_to_trace.jsonl] [--beta N]

use std::fs;

fn main() {
    let args: Vec<String> = std::env::args().collect();

    let trace_path = if args.len() > 1 && !args[1].starts_with("--") {
        args[1].clone()
    } else {
        // Default: look relative to omega_core (binary lives in omega_core/src/bin/)
        let candidates = [
            "../.intelligence/.knowledge/unified_oe_trace.jsonl",
            "anomalon_kernel/.intelligence/.knowledge/unified_oe_trace.jsonl",
            ".intelligence/.knowledge/unified_oe_trace.jsonl",
        ];
        candidates
            .iter()
            .find(|p| std::path::Path::new(p).exists())
            .map(|s| s.to_string())
            .unwrap_or_else(|| {
                eprintln!("ERROR: unified_oe_trace.jsonl not found. Provide path as argument.");
                eprintln!("Usage: compute_cognitive_z [path] [--beta N]");
                std::process::exit(1);
            })
    };

    // Parse --beta flag.
    let beta: f64 = args
        .windows(2)
        .find(|w| w[0] == "--beta")
        .and_then(|w| w[1].parse().ok())
        .unwrap_or(1.0);

    println!("=== Cognitive Partition Function Z(UGT) ===");
    println!("Trace file: {}", trace_path);
    println!("Inverse temperature beta: {:.4}", beta);
    println!();

    let content = match fs::read_to_string(&trace_path) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("ERROR: Failed to read {}: {}", trace_path, e);
            std::process::exit(1);
        }
    };

    let mut n_traces: usize = 0;
    let mut n_skipped: usize = 0;
    let mut actions: Vec<f64> = Vec::new();
    let mut log_weights: Vec<f64> = Vec::new();

    for line in content.lines() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }

        let parsed: serde_json::Value = match serde_json::from_str(line) {
            Ok(v) => v,
            Err(_) => {
                n_skipped += 1;
                continue;
            }
        };

        // Extract the action (coherence defect) from the trace.
        // Priority: perception.entropy > perception.coherence > verdict.epistemic_value
        let action = extract_action(&parsed);
        if action.is_nan() || action.is_infinite() {
            n_skipped += 1;
            continue;
        }

        let log_w = -beta * action;
        actions.push(action);
        log_weights.push(log_w);
        n_traces += 1;
    }

    if n_traces == 0 {
        println!("No valid traces found.");
        std::process::exit(0);
    }

    // Compute Z via log-sum-exp for numerical stability.
    //   Z = sum exp(log_w_i) = exp(max) * sum exp(log_w_i - max)
    let max_log_w = log_weights
        .iter()
        .copied()
        .fold(f64::NEG_INFINITY, f64::max);
    let z: f64 = log_weights.iter().map(|&lw| (lw - max_log_w).exp()).sum();
    let log_z = max_log_w + z.ln();
    let free_energy = -log_z;

    // Statistics.
    let mean_action: f64 = actions.iter().sum::<f64>() / n_traces as f64;
    let min_action = actions.iter().copied().fold(f64::INFINITY, f64::min);
    let max_action = actions.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    let variance: f64 = actions
        .iter()
        .map(|a| (a - mean_action).powi(2))
        .sum::<f64>()
        / n_traces as f64;
    let std_action = variance.sqrt();

    // Count Diamond vs Goo.
    let n_diamond = actions.iter().filter(|&&a| a < 0.1).count();
    let n_goo = actions.iter().filter(|&&a| a > 0.5).count();

    println!("--- Results ---");
    println!("Traces analyzed:    {}", n_traces);
    println!("Traces skipped:     {}", n_skipped);
    println!();
    println!("Z(UGT)            = {:.6e}", log_z.exp());
    println!("ln Z(UGT)         = {:.6}", log_z);
    println!("Free Energy F     = {:.6}", free_energy);
    println!();
    println!("--- Action Statistics ---");
    println!("Mean S             = {:.6}", mean_action);
    println!("Std S              = {:.6}", std_action);
    println!("Min S              = {:.6}", min_action);
    println!("Max S              = {:.6}", max_action);
    println!();
    println!("--- Phase Classification ---");
    println!(
        "Diamond (S < 0.1): {} ({:.1}%)",
        n_diamond,
        100.0 * n_diamond as f64 / n_traces as f64
    );
    println!(
        "Goo (S > 0.5):     {} ({:.1}%)",
        n_goo,
        100.0 * n_goo as f64 / n_traces as f64
    );

    if free_energy > 0.0 && mean_action > 0.3 {
        println!();
        println!("PHASE: NARRATIVE HALLUCINATION");
        println!("  High free energy + high mean action = reasoning paths fail to glue.");
        println!("  System needs more Abadonna mutations or topological descent.");
    } else if free_energy < 0.0 || mean_action < 0.1 {
        println!();
        println!("PHASE: EPISTEMIC CONVERGENCE");
        println!("  Low free energy = system finding flat connections.");
        println!("  Autopoietic loop closing: Omega(Omega) = Omega.");
    } else {
        println!();
        println!("PHASE: TRANSITION");
        println!("  System at phase boundary. Monitor F over successive runs.");
    }

    // Output JSON for pipeline integration.
    let output = serde_json::json!({
        "z_ugt": log_z.exp(),
        "log_z": log_z,
        "free_energy": free_energy,
        "beta": beta,
        "n_traces": n_traces,
        "mean_action": mean_action,
        "std_action": std_action,
        "n_diamond": n_diamond,
        "n_goo": n_goo,
        "phase": if free_energy > 0.0 && mean_action > 0.3 {
            "narrative_hallucination"
        } else if free_energy < 0.0 || mean_action < 0.1 {
            "epistemic_convergence"
        } else {
            "transition"
        }
    });
    println!();
    println!("--- JSON ---");
    println!("{}", serde_json::to_string_pretty(&output).unwrap());
}

/// Extract the action (coherence defect / coboundary norm) from a trace entry.
///
/// Searches for the action in priority order:
/// 1. `perception.entropy` — direct coboundary defect
/// 2. `1 - perception.coherence` — complement of coherence
/// 3. `1 - verdict.epistemic_value` — complement of epistemic value
/// 4. `perception.l1_norm` — direct L1 norm
/// 5. Default: 0.5 (uncertain)
fn extract_action(entry: &serde_json::Value) -> f64 {
    // Direct entropy field (from run_omega.py perception).
    if let Some(e) = entry
        .get("perception")
        .and_then(|p| p.get("entropy"))
        .and_then(|v| v.as_f64())
    {
        return e;
    }

    // Coherence complement.
    if let Some(c) = entry
        .get("perception")
        .and_then(|p| p.get("coherence"))
        .and_then(|v| v.as_f64())
    {
        return 1.0 - c;
    }

    // Epistemic value complement.
    if let Some(ev) = entry
        .get("verdict")
        .and_then(|v| v.get("epistemic_value"))
        .and_then(|v| v.as_f64())
    {
        return 1.0 - ev;
    }

    // Direct L1 norm.
    if let Some(l1) = entry
        .get("perception")
        .and_then(|p| p.get("l1_norm"))
        .and_then(|v| v.as_f64())
    {
        return l1;
    }

    // Fallback.
    0.5
}
