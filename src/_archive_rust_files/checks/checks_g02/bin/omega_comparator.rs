//! Native Omega Codex Lean 4 Comparator & TIER_1 Spec Audit CLI.

use checks_g02::comparator::{
    parse_comparator_config, run_builtin_selftest_json, run_lean_comparator, scan_lean_bypass_hazards,
    verify_double_run_deterministic_json,
};
use checks_g02::pyjson::J;
use codex_check_common::repo_path;
use std::path::Path;

struct Tier1Target<'a> {
    id: &'a str,
    challenge_rel: &'a str,
    config_rel: Option<&'a str>,
    is_external_math: bool,
    recommended_track: &'a str,
}

fn spotcheck_tier1() -> Result<String, String> {
    let math_root_buf = std::env::var_os("OMEGA_MATH_LEAN_ROOT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| std::path::PathBuf::from(r"C:\Users\a343o\source\repos\math\lean"));
    let math_root = math_root_buf.as_path();
    let threesum_root_opt = std::env::var_os("OMEGA_THREESUM_ROOT").map(std::path::PathBuf::from);
    let targets = [
        Tier1Target {
            id: "243_ChoicelessPolynomialTime",
            challenge_rel: "ComparatorChallenges/ChoicelessPolynomialTime.lean",
            config_rel: Some("ComparatorChallenges/ChoicelessPolynomialTime.json"),
            is_external_math: true,
            recommended_track: "Track_A_witnessed_choice_finite_core__Track_B_HF_Mathlib",
        },
        Tier1Target {
            id: "243_WitnessedChoice",
            challenge_rel: "ComparatorChallenges/WitnessedChoice.lean",
            config_rel: Some("ComparatorChallenges/WitnessedChoice.json"),
            is_external_math: true,
            recommended_track: "Track_A_witnessed_choice_finite_core__Track_B_HF_Mathlib",
        },
        Tier1Target {
            id: "103_LogspaceEquality",
            challenge_rel: "ComparatorChallenges/LogspaceEquality.lean",
            config_rel: Some("ComparatorChallenges/LogspaceEquality.json"),
            is_external_math: true,
            recommended_track: "Track_A_Machine_qwh_LogSpace_spec__Track_B_Umbra_quarantine",
        },
        Tier1Target {
            id: "380_LinearProgramming",
            challenge_rel: "ComparatorChallenges/LinearProgramming.lean",
            config_rel: Some("ComparatorChallenges/LinearProgramming.json"),
            is_external_math: true,
            recommended_track: "Track_A_RAM_ratBits_Farkas_spec__Track_B_opt_quarantine",
        },
        Tier1Target {
            id: "279_ExactQuantumFactoring",
            challenge_rel: "ComparatorChallenges/ExactQuantumFactoring.lean",
            config_rel: Some("ComparatorChallenges/ExactQuantumFactoring.json"),
            is_external_math: true,
            recommended_track: "Track_A_20gate_syntax_to_CyclotomicQFT__Track_B_Complex_tree",
        },
        Tier1Target {
            id: "3sum_apsp_EndStatement",
            challenge_rel: "experiments/anthropic_math_ideas/3sum-apsp/EndStatement.lean",
            config_rel: Some("experiments/anthropic_math_ideas/3sum-apsp/comparator-endstatement.json"),
            is_external_math: false,
            recommended_track: "Track_A_zero_Mathlib_WordRAM_and_Footprint_bridge",
        },
        Tier1Target {
            id: "omega_StandardTapeClasses",
            challenge_rel: "fm/lean/Math/Computation/StandardTapeClasses.lean",
            config_rel: None,
            is_external_math: false,
            recommended_track: "Omega_Core_DER_16233_baseline",
        },
    ];

    let mut rows = Vec::new();
    let mut all_core_clean = true;
    for t in &targets {
        let resolve_path = |rel: &str| {
            if t.is_external_math {
                math_root.join(rel)
            } else if t.id == "3sum_apsp_EndStatement" {
                if let Some(ref ts_root) = threesum_root_opt {
                    let prefix = "experiments/anthropic_math_ideas/3sum-apsp/";
                    ts_root.join(rel.strip_prefix(prefix).unwrap_or(rel))
                } else {
                    repo_path(rel)
                }
            } else {
                repo_path(rel)
            }
        };
        let ch_path = resolve_path(t.challenge_rel);
        let src = std::fs::read_to_string(&ch_path)
            .map_err(|e| format!("missing target {}: {e}", ch_path.display()))?;
        let scan = scan_lean_bypass_hazards(&src, false);
        all_core_clean &= scan.is_core_clean();

        let (enable_nanoda, permits_choice) = if let Some(cfg_rel) = t.config_rel {
            let cfg_path = resolve_path(cfg_rel);
            let cfg_raw = std::fs::read_to_string(&cfg_path)
                .map_err(|e| format!("missing comparator json {}: {e}", cfg_path.display()))?;
            let cfg = parse_comparator_config(&cfg_raw)?;
            (cfg.enable_nanoda, cfg.permitted_axioms.contains("Classical.choice"))
        } else {
            (false, false)
        };

        rows.push(J::Obj(vec![
            ("id".into(), J::str(t.id)),
            ("bytes".into(), J::Int(src.len() as i64)),
            ("enable_nanoda".into(), J::Bool(enable_nanoda)),
            ("permits_classical_choice".into(), J::Bool(permits_choice)),
            ("core_clean_challenge".into(), J::Bool(scan.is_core_clean())),
            ("classical_markers".into(), J::Int(scan.classical_markers as i64)),
            ("noncomputable_markers".into(), J::Int(scan.noncomputable_markers as i64)),
            ("hard_hazards".into(), J::Int(scan.hazards.len() as i64)),
            ("recommended_track".into(), J::str(t.recommended_track)),
        ]));
    }

    let report = J::Obj(vec![
        ("schema".into(), J::str("omega_comparator_tier1_spotcheck_v1")),
        ("targets".into(), J::Arr(rows)),
        ("status".into(), J::str(if all_core_clean { "PASS" } else { "FAIL" })),
    ]);
    Ok(report.dumps_indent2() + "\n")
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("selftest") => {
            let (sha, bytes) = verify_double_run_deterministic_json(run_builtin_selftest_json)?;
            let out = run_builtin_selftest_json()?;
            print!("{out}");
            eprintln!("selftest verified double-run sha256={sha} bytes={bytes}");
            Ok(())
        }
        Some("spotcheck-tier1") => {
            let (sha, bytes) = verify_double_run_deterministic_json(spotcheck_tier1)?;
            let out = spotcheck_tier1()?;
            print!("{out}");
            eprintln!("spotcheck-tier1 verified double-run sha256={sha} bytes={bytes}");
            Ok(())
        }
        Some("verify-config") => {
            let cfg_arg = args.get(1).ok_or("usage: omega_comparator verify-config <path.json> [--run-lean <workspace>]")?;
            let raw = std::fs::read_to_string(cfg_arg).map_err(|e| format!("{cfg_arg}: {e}"))?;
            let cfg = parse_comparator_config(&raw)?;
            if args.get(2).map(String::as_str) == Some("--run-lean") {
                let ws = args.get(3).ok_or("--run-lean requires <workspace> directory")?;
                let report = run_lean_comparator(Path::new(ws), &cfg)?;
                println!("PASS: verified {} theorems ({})", report.matched_theorems.len(), cfg.solution_module);
            } else {
                println!(
                    "VALID_CONFIG: challenge={} solution={} theorems={} enable_nanoda={}",
                    cfg.challenge_module,
                    cfg.solution_module,
                    cfg.theorem_names.len(),
                    cfg.enable_nanoda
                );
            }
            Ok(())
        }
        _ => Err("usage: omega_comparator <selftest | spotcheck-tier1 | verify-config <path.json> [--run-lean <workspace>]>".into()),
    }
}
