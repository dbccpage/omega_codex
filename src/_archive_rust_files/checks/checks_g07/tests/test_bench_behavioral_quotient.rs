use std::path::PathBuf;
use std::process::Command;

use serde_json::Value;

fn workspace_root() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .and_then(|p| p.parent())
        .and_then(|p| p.parent())
        .and_then(|p| p.parent())
        .expect("resolve omega_codex workspace root")
        .to_path_buf()
}

#[allow(clippy::too_many_arguments)]
fn assert_dynamic_and_controls(
    parsed: &Value,
    expected_rows: usize,
    expected_updates: u64,
    expected_batched_rows: usize,
    expected_batches: u64,
    expected_cfg_rows: usize,
    expected_cfg_steps: u64,
    require_5x_tail: bool,
) {
    let controls = parsed["controls"].as_array().expect("controls array");
    assert_eq!(controls.len(), 13, "expected 13 adversarial controls");
    for required_ctrl in [
        "falsification:dynamic_global_cone_saturation",
        "repair:adaptive_tier2_direct_hopcroft_switch",
        "falsification:hub_fanin_outgoing_edit_triggers_direct_hopcroft",
        "refusal:non_closed_tail_shrink_refused_atomically",
    ] {
        let ctrl = controls
            .iter()
            .find(|c| c["name"].as_str() == Some(required_ctrl))
            .unwrap_or_else(|| panic!("{required_ctrl} missing from controls"));
        assert_eq!(
            ctrl["passed"].as_bool(),
            Some(true),
            "{required_ctrl} must pass"
        );
    }

    assert_eq!(parsed["summary"]["dynamic_zero_alloc"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["dynamic_oracle_matched"].as_bool(), Some(true));
    assert_eq!(
        parsed["summary"]["batched_dynamic_zero_alloc"].as_bool(),
        Some(true)
    );
    assert_eq!(
        parsed["summary"]["batched_dynamic_oracle_matched"].as_bool(),
        Some(true)
    );
    assert_eq!(parsed["summary"]["cfg_zero_alloc"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["cfg_oracle_matched"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["lifecycle_zero_alloc"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["lifecycle_oracle_matched"].as_bool(), Some(true));

    let dyn_rows = parsed["dynamic_transition_updates"]
        .as_array()
        .expect("dynamic_transition_updates array");
    assert_eq!(dyn_rows.len(), expected_rows);
    for row in dyn_rows {
        assert_eq!(row["dyn_max_allocs"].as_u64(), Some(0));
        assert_eq!(row["all_oracle_matched"].as_bool(), Some(true));
        assert_eq!(row["updates"].as_u64(), Some(expected_updates));
        assert!(row["tier0_count"].as_u64().unwrap() > 0);
        assert!(row["tier1_count"].as_u64().unwrap() > 0);
        assert!(row["tier2_count"].as_u64().unwrap() > 0);
    }

    let r256 = dyn_rows
        .iter()
        .find(|r| r["n"].as_u64() == Some(256))
        .expect("N=256 dynamic row");
    assert!(
        r256["dyn_ops_total"].as_u64().unwrap() * 2
            < r256["scratch_hopcroft_ops_total"].as_u64().unwrap(),
        "N=256 expected dyn_ops_total*2 < scratch_hopcroft_ops_total"
    );

    let batch_rows = parsed["batched_dynamic_updates"]
        .as_array()
        .expect("batched_dynamic_updates array");
    assert_eq!(batch_rows.len(), expected_batched_rows);
    for row in batch_rows {
        assert_eq!(row["dyn_max_allocs"].as_u64(), Some(0));
        assert_eq!(row["all_oracle_matched"].as_bool(), Some(true));
        assert_eq!(row["batches"].as_u64(), Some(expected_batches));
        assert_eq!(row["batch_size"].as_u64(), Some(4));
        assert_eq!(row["total_edits"].as_u64(), Some(expected_batches * 4));
        assert!(row["tier0_count"].as_u64().unwrap() > 0);
        assert!(row["tier1_count"].as_u64().unwrap() > 0);
        assert!(row["tier2_count"].as_u64().unwrap() > 0);
    }
    for target_n in [256u64, 512u64] {
        let row = batch_rows
            .iter()
            .find(|r| r["n"].as_u64() == Some(target_n))
            .expect("batched target N row");
        assert!(
            row["dyn_ops_total"].as_u64().unwrap() * 2
                < row["scratch_hopcroft_ops_total"].as_u64().unwrap(),
            "Batched N={target_n} expected dyn_ops_total*2 < scratch_hopcroft_ops_total"
        );
    }

    if require_5x_tail {
        for target_n in [512u64, 1024u64] {
            let row = dyn_rows
                .iter()
                .find(|r| r["n"].as_u64() == Some(target_n))
                .expect("target N dynamic row");
            let dyn_ops = row["dyn_ops_total"].as_u64().unwrap();
            let hop_ops = row["scratch_hopcroft_ops_total"].as_u64().unwrap();
            assert!(
                dyn_ops * 5 < hop_ops,
                "Dynamic N={target_n}: expected dyn_ops*5 ({}) < scratch_hopcroft_ops ({hop_ops})",
                dyn_ops * 5
            );
        }
        for target_n in [1024u64, 2048u64, 4096u64] {
            let row = batch_rows
                .iter()
                .find(|r| r["n"].as_u64() == Some(target_n))
                .expect("target N batched dynamic row");
            let dyn_ops = row["dyn_ops_total"].as_u64().unwrap();
            let hop_ops = row["scratch_hopcroft_ops_total"].as_u64().unwrap();
            assert!(
                dyn_ops * 5 < hop_ops,
                "Batched N={target_n}: expected dyn_ops*5 ({}) < scratch_hopcroft_ops ({hop_ops})",
                dyn_ops * 5
            );
        }
    }

    let cfg_rows = parsed["cfg_heterogeneous_updates"]
        .as_array()
        .expect("cfg_heterogeneous_updates array");
    assert_eq!(cfg_rows.len(), expected_cfg_rows);
    for row in cfg_rows {
        let n_init = row["n_init"].as_u64().unwrap();
        let n_final = row["n_final"].as_u64().unwrap();
        let added = row["added_states"].as_u64().unwrap();
        let dyn_ops = row["dyn_ops_total"].as_u64().unwrap();
        let hop_ops = row["scratch_hopcroft_ops_total"].as_u64().unwrap();
        assert_eq!(row["dyn_max_allocs"].as_u64(), Some(0));
        assert_eq!(row["all_oracle_matched"].as_bool(), Some(true));
        assert_eq!(row["steps"].as_u64(), Some(expected_cfg_steps));
        assert!(n_final > n_init);
        assert_eq!(added, n_final - n_init);
        assert!(row["tier0_count"].as_u64().unwrap() > 0);
        assert!(row["tier1_count"].as_u64().unwrap() > 0);
        assert!(row["tier2_count"].as_u64().unwrap() > 0);
        if n_final >= 1024 {
            assert!(
                dyn_ops * 5 < hop_ops,
                "CFG N_final={n_final}: expected dyn_ops*5 ({}) < scratch_hopcroft_ops ({hop_ops})",
                dyn_ops * 5
            );
        } else if n_final >= 512 {
            assert!(
                dyn_ops * 2 < hop_ops,
                "CFG N_final={n_final}: expected dyn_ops*2 ({}) < scratch_hopcroft_ops ({hop_ops})",
                dyn_ops * 2
            );
        }
    }
}

fn assert_cfg_lifecycle(
    parsed: &Value,
    expected_len: usize,
    expected_steps: u64,
    full_grid: bool,
) {
    let lifecycle = parsed["cfg_lifecycle_16k_updates"]
        .as_array()
        .expect("cfg_lifecycle_16k_updates array");
    assert_eq!(lifecycle.len(), expected_len);
    for row in lifecycle {
        assert_eq!(row["steps"].as_u64(), Some(expected_steps));
        assert_eq!(row["all_oracle_matched"].as_bool(), Some(true));
        assert_eq!(row["dyn_max_allocs"].as_u64(), Some(0));
        let n_init = row["n_init"].as_u64().unwrap();
        let added = row["added_states"].as_u64().unwrap();
        let compacted = row["compacted_states"].as_u64().unwrap();
        let n_final = row["n_final"].as_u64().unwrap();
        assert!(compacted > 0);
        assert!(row["shrink_steps"].as_u64().unwrap() > 0);
        assert_eq!(n_final, n_init + added - compacted);
        let dyn_ops = row["dyn_ops_total"].as_u64().unwrap();
        let scratch_ops = row["scratch_hopcroft_ops_total"].as_u64().unwrap();
        assert!(
            dyn_ops * 2 < scratch_ops,
            "CFG lifecycle n_peak={}: expected dyn_ops ({dyn_ops}) * 2 < scratch_hopcroft_ops ({scratch_ops})",
            row["n_peak"]
        );
    }
    if full_grid {
        assert_eq!(
            parsed["summary"]["lifecycle_steps_per_size"].as_u64(),
            Some(32)
        );
        let peak_sizes: Vec<u64> = parsed["summary"]["lifecycle_peak_sizes"]
            .as_array()
            .expect("lifecycle_peak_sizes array")
            .iter()
            .map(|v| v.as_u64().unwrap())
            .collect();
        assert_eq!(peak_sizes, vec![1024, 2048, 4096, 8192, 16384]);
        let last = lifecycle.last().expect("16k lifecycle row");
        assert_eq!(last["n_peak"].as_u64(), Some(16384));
        assert_eq!(last["compacted_states"].as_u64(), Some(4096));
        assert!(last["ratio_bps"].as_u64().unwrap() < 600);
    }
}

#[test]
fn bench_behavioral_quotient_quick_json_passes() {
    let bin = env!("CARGO_BIN_EXE_bench_behavioral_quotient");
    let out = Command::new(bin)
        .args(["--quick", "--json"])
        .current_dir(workspace_root())
        .output()
        .expect("run bench_behavioral_quotient --quick --json");
    assert!(
        out.status.success(),
        "bench_behavioral_quotient --quick --json failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: Value =
        serde_json::from_slice(&out.stdout).expect("parse bench_behavioral_quotient JSON");
    assert_eq!(parsed["ok"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_controls_passed"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_zero_alloc"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_oracle_matched"].as_bool(), Some(true));

    let grid = parsed["scaling_grid"]
        .as_array()
        .expect("scaling_grid array");
    assert_eq!(grid.len(), 4);
    let r128 = grid
        .iter()
        .find(|r| r["n"].as_u64() == Some(128))
        .expect("N=128 row present");
    assert!(
        r128["refiner_ops"].as_u64().unwrap() < r128["bfs_ops"].as_u64().unwrap(),
        "expected N=128 signature refiner ops < product BFS ops"
    );
    assert!(
        r128["depth1_classes"].as_u64().unwrap() < r128["true_classes"].as_u64().unwrap(),
        "expected depth-1 aliasing to strictly under-separate vs true behavioral quotient at N=128"
    );

    let hc = &parsed["hopcroft_comparison"];
    assert_eq!(hc["all_zero_alloc"].as_bool(), Some(true));
    assert_eq!(hc["all_oracle_matched"].as_bool(), Some(true));
    assert!(hc["family_b_hopcroft_crossover_n"].as_u64().is_some());
    for fam in ["aliased_bursty_k16", "deep_chain_splitter"] {
        let rows = hc[fam].as_array().expect("hopcroft family array");
        assert_eq!(rows.len(), 4);
        for row in rows {
            assert_eq!(row["radix_allocs"].as_u64(), Some(0));
            assert_eq!(row["hopcroft_allocs"].as_u64(), Some(0));
            assert_eq!(row["oracle_matched"].as_bool(), Some(true));
            assert_eq!(row["c"].as_u64(), Some(8));
        }
    }
    let fb_128 = hc["deep_chain_splitter"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["n"].as_u64() == Some(128))
        .expect("Family B N=128");
    assert!(
        fb_128["hopcroft_ops"].as_u64().unwrap() * 5 < fb_128["radix_ops"].as_u64().unwrap(),
        "Family B N=128 expected hopcroft_ops*5 < radix_ops"
    );
    assert_dynamic_and_controls(&parsed, 3, 16, 3, 8, 3, 16, false);
    assert_cfg_lifecycle(&parsed, 3, 16, false);
}

#[test]
#[ignore = "runs full scaling grid up to N=1024, batched grid up to N=4096, and heterogeneous CFG growth up to N_final=8192; invoke with --include-ignored"]
fn bench_behavioral_quotient_full_grid_json_passes() {
    let bin = env!("CARGO_BIN_EXE_bench_behavioral_quotient");
    let out = Command::new(bin)
        .args(["--json"])
        .current_dir(workspace_root())
        .output()
        .expect("run bench_behavioral_quotient --json");
    assert!(
        out.status.success(),
        "bench_behavioral_quotient --json failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: Value = serde_json::from_slice(&out.stdout).expect("parse full JSON");
    assert_eq!(parsed["ok"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_controls_passed"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_zero_alloc"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_oracle_matched"].as_bool(), Some(true));

    let hc = &parsed["hopcroft_comparison"];
    assert_eq!(hc["all_zero_alloc"].as_bool(), Some(true));
    assert_eq!(hc["all_oracle_matched"].as_bool(), Some(true));
    for fam in ["aliased_bursty_k16", "deep_chain_splitter"] {
        let rows = hc[fam].as_array().expect("hopcroft family array");
        assert_eq!(rows.len(), 7);
        for row in rows {
            assert_eq!(row["radix_allocs"].as_u64(), Some(0));
            assert_eq!(row["hopcroft_allocs"].as_u64(), Some(0));
            assert_eq!(row["oracle_matched"].as_bool(), Some(true));
        }
    }
    let fb = hc["deep_chain_splitter"].as_array().unwrap();
    for target_n in [512u64, 1024u64] {
        let row = fb
            .iter()
            .find(|r| r["n"].as_u64() == Some(target_n))
            .expect("target N row");
        let hop = row["hopcroft_ops"].as_u64().unwrap();
        let rad = row["radix_ops"].as_u64().unwrap();
        assert!(
            hop * 5 < rad,
            "Family B N={target_n}: expected hopcroft_ops*5 ({}) < radix_ops ({rad})",
            hop * 5
        );
    }
    assert_dynamic_and_controls(&parsed, 5, 64, 5, 32, 5, 32, true);
    assert_cfg_lifecycle(&parsed, 5, 32, true);
}

#[test]
fn committed_hyp_b1_report_json_satisfies_hopcroft_invariants() {
    let path = workspace_root().join("dag/derivations/integration/benchmarks/2026-11-14_hyp_b1_quotient/wave6-report.json");
    let raw = std::fs::read_to_string(&path).expect("read dag/derivations/integration/benchmarks/2026-11-14_hyp_b1_quotient/wave6-report.json");
    let parsed: Value = serde_json::from_str(&raw).expect("parse committed HYP-B1 report.json");
    assert_eq!(parsed["ok"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_zero_alloc"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_oracle_matched"].as_bool(), Some(true));
    let hc = &parsed["hopcroft_comparison"];
    assert_eq!(hc["all_zero_alloc"].as_bool(), Some(true));
    assert_eq!(hc["all_oracle_matched"].as_bool(), Some(true));
    let fb = hc["deep_chain_splitter"].as_array().unwrap();
    assert_eq!(fb.len(), 7);
    for target_n in [512u64, 1024u64] {
        let row = fb
            .iter()
            .find(|r| r["n"].as_u64() == Some(target_n))
            .expect("target N row in committed report.json");
        assert!(row["hopcroft_ops"].as_u64().unwrap() * 5 < row["radix_ops"].as_u64().unwrap());
    }
    assert_dynamic_and_controls(&parsed, 5, 64, 5, 32, 5, 32, true);
    assert_cfg_lifecycle(&parsed, 5, 32, true);
}

#[test]
fn cli_help_and_unknown_argument_handling() {
    let bin = env!("CARGO_BIN_EXE_bench_behavioral_quotient");
    let help = Command::new(bin)
        .arg("--help")
        .output()
        .expect("run --help");
    assert_eq!(help.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&help.stdout).contains("Usage:"));

    let bad = Command::new(bin)
        .arg("--unknown-flag-xyz")
        .output()
        .expect("run unknown flag");
    assert_eq!(bad.status.code(), Some(2));
}

fn strip_lean_comments(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut block_depth: usize = 0;
    while i < chars.len() {
        if block_depth > 0 {
            if i + 1 < chars.len() && chars[i] == '/' && chars[i + 1] == '-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < chars.len() && chars[i] == '-' && chars[i + 1] == '/' {
                block_depth -= 1;
                i += 2;
            } else {
                if chars[i] == '\n' {
                    out.push('\n');
                }
                i += 1;
            }
        } else if i + 1 < chars.len() && chars[i] == '/' && chars[i + 1] == '-' {
            block_depth = 1;
            i += 2;
        } else if i + 1 < chars.len() && chars[i] == '-' && chars[i + 1] == '-' {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            if i < chars.len() {
                out.push('\n');
                i += 1;
            }
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out
}

fn is_lean_ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '\''
}

fn contains_lean_anchor(haystack: &str, needle: &str) -> bool {
    let mut offset = 0usize;
    while let Some(rel) = haystack[offset..].find(needle) {
        let start = offset + rel;
        let end = start + needle.len();
        let left_ok = haystack[..start]
            .chars()
            .next_back()
            .is_none_or(|c| !is_lean_ident_char(c));
        let right_ok = haystack[end..]
            .chars()
            .next()
            .is_none_or(|c| !is_lean_ident_char(c));
        if left_ok && right_ok {
            return true;
        }
        let step = haystack[start..].chars().next().map_or(1, char::len_utf8);
        offset = start + step;
    }
    false
}

fn has_forbidden_lean_axiom_or_unsafe(code: &str) -> bool {
    code.lines().any(|line| {
        let mut tokens = line.split_whitespace();
        let Some(first) = tokens.next() else {
            return false;
        };
        if matches!(first, "axiom" | "unsafe") {
            return true;
        }
        matches!(first, "private" | "protected" | "noncomputable")
            && matches!(tokens.next(), Some("axiom" | "unsafe"))
    })
}

#[test]
fn watched_hyp_b1_report_and_witnessed_package_composition_lean_anchors() {
    let probe = strip_lean_comments("theorem u : ∀ n, n → n := by /- sorry -/ admit -- x\n");
    assert!(probe.contains("∀") && probe.contains("→"));
    assert!(!contains_lean_anchor(&probe, "sorry"));
    assert!(contains_lean_anchor(&probe, "admit"));
    assert!(!contains_lean_anchor(
        "theorem compose_preserves_same_fake : True",
        "theorem compose_preserves_same"
    ));

    let root = workspace_root();
    let report_raw = std::fs::read_to_string(
        root.join("dag/derivations/integration/benchmarks/2026-11-14_hyp_b1_quotient/report.json"),
    )
    .expect("read dag/derivations/integration/benchmarks/2026-11-14_hyp_b1_quotient/report.json");
    let report: Value = serde_json::from_str(&report_raw).expect("parse HYP-B1 report.json");
    assert_eq!(report["ok"].as_bool(), Some(true));
    assert_eq!(report["summary"]["all_zero_alloc"].as_bool(), Some(true));
    assert_eq!(report["summary"]["all_oracle_matched"].as_bool(), Some(true));
    assert_eq!(report["summary"]["all_controls_passed"].as_bool(), Some(true));

    let lean_src = std::fs::read_to_string(
        root.join("fm/lean/OmegaCodex/WitnessedPackageComposition.lean"),
    )
    .expect("read fm/lean/OmegaCodex/WitnessedPackageComposition.lean");
    let lean_code = strip_lean_comments(&lean_src);
    assert!(!contains_lean_anchor(&lean_code, "sorry"), "WitnessedPackageComposition.lean must be sorry-free");
    assert!(!contains_lean_anchor(&lean_code, "admit"), "WitnessedPackageComposition.lean must be admit-free");
    assert!(!lean_code.contains("sorryAx"), "WitnessedPackageComposition.lean must not reference sorryAx");
    assert!(!lean_code.contains("@[implemented_by"), "WitnessedPackageComposition.lean must not use @[implemented_by]");
    assert!(!lean_code.contains("@[extern"), "WitnessedPackageComposition.lean must not use @[extern]");
    assert!(!lean_code.contains("Mathlib"), "WitnessedPackageComposition.lean must be core-only");
    assert!(
        !lean_code.contains("Classical.choice"),
        "WitnessedPackageComposition.lean must avoid Classical.choice"
    );
    assert!(
        !has_forbidden_lean_axiom_or_unsafe(&lean_code),
        "WitnessedPackageComposition.lean must introduce no custom axioms or unsafe declarations"
    );
    for required in [
        "import OmegaCodex.Presentation",
        "import Computation.ReachCertificate",
        "import ProjectionObstruction.DualWitness.GeneralCertificate",
        "import Computation.CircuitCounting",
        "structure WitnessedPackage",
        "def compose",
        "theorem compose_preserves_same",
        "theorem admission_cannot_vanish",
        "inductive PkgChain",
        "def collapse",
        "structure ReachCertPkg",
        "def seq",
        "theorem swapComposed_reach",
        "structure DistinguishingWitness",
        "theorem transport_via_packages",
        "theorem workCost_mono_left",
        "theorem total_certSteps_le_workCost",
        "theorem obstruction_of_decideSame_false",
        "theorem fin_package_transport_obstruction",
        "def pentachoronEdges",
        "def pentachoronCoboundary",
        "def pentachoronSystem",
        "def pentachoronCocycle",
        "def pentachoronCertificate",
        "theorem pentachoron_certificate_optimal",
        "def pentachoronShiftedSystem",
        "def pentachoronGaugeStar",
        "theorem pentachoron_shifted_certificate_optimal",
        "theorem pentachoron_zero_gauge_suboptimal",
        "theorem pentachoron_bottleneck_breaks_naive_cocycle",
        "def pentachoronReroutedCertificate",
        "theorem pentachoron_rerouted_certificate_optimal",
        "theorem count_5_4_and_5_6",
        "theorem five_input_fn_needs_six",
        "def boolFnPointed",
        "theorem five_input_package_obstruction",
        "def updateTransition",
        "def ReachesState",
        "theorem behavioralEq_iff_obs_and_succ",
        "theorem withinClassUpdate_behavioralEq_iff",
        "theorem outsideCone_behavioralEq_iff",
        "theorem crossClassUpdate_splits_and_merges",
        "theorem cleanTM0_cannot_decide_allTrue",
        "structure BlankCleanTM0",
        "def seqBlankCleanTM0",
        "def blankCleanTm0CostModel",
        "theorem blankCleanTm0_no_const_budget_decides_allTrue",
        "def allTrueBlankCleanTM0",
        "theorem allTrue_inP_blankCleanTm0",
        "structure PolySimulation",
        "theorem inP_of_polySimulation",
        "theorem no_polySimulation_blankClean_to_clean",
        "structure StepOnlySimulation",
        "theorem no_stepOnlySimulation_fnModel_to_blankCleanTm0",
        "theorem batchedWithinClass_behavioralEq_iff",
        "def ReachesEdited",
        "theorem batchedOutsideCone_behavioralEq_iff",
        "structure MultiTapeTM0",
        "def multiTapeTm0CostModel",
        "theorem multiTape_no_const_budget_decides_allTrue",
        "theorem no_stepOnlySimulation_fnModel_to_multiTape",
        "def blankCleanToMultiTapePolySimulation",
        "def fstMultiTapeTM0",
        "theorem fstMultiTapeTM0_out",
        "theorem fstMultiTapeTM0_steps_le",
        "def multiTapeProjection",
        "theorem multiTape_p_sub_np",
        "theorem multiTape_verifier_poly_in_x",
        "def ClosedCarrier",
        "theorem closedCarrier_behavioralEq_iff",
        "theorem sumLeftClosed_behavioralEq_iff",
        "theorem freshState_merges_into_existing_class",
        "theorem guardMultiTapeTM0_out",
        "theorem multiTape_np_preimage",
        "theorem expClockMultiTapeTM0_steps_ge",
        "theorem expClockMultiTapeTM0_not_polyProg",
        "theorem closedSubcarrier_shrink_behavioralEq_iff",
        "theorem nonClosedShrink_breaks_behavioralEq",
    ] {
        assert!(
            contains_lean_anchor(&lean_code, required),
            "WitnessedPackageComposition.lean missing required declaration `{required}`"
        );
    }
}

const PENTACHORON_EDGES: [(usize, usize); 10] = [
    (0, 1),
    (0, 2),
    (0, 3),
    (0, 4),
    (1, 2),
    (1, 3),
    (1, 4),
    (2, 3),
    (2, 4),
    (3, 4),
];

fn pentachoron_coboundary(gamma: &[i64; 5]) -> [i64; 10] {
    let mut out = [0i64; 10];
    for (idx, &(u, v)) in PENTACHORON_EDGES.iter().enumerate() {
        out[idx] = gamma[v] - gamma[u];
    }
    out
}

fn pentachoron_primal(weights: &[i64; 10], k: &[i64; 10], gamma: &[i64; 5]) -> i64 {
    let d0 = pentachoron_coboundary(gamma);
    (0..10).map(|e| weights[e] * (k[e] - d0[e]).abs()).sum()
}

fn pentachoron_dual(y: &[i64; 10], k: &[i64; 10]) -> i64 {
    (0..10).map(|e| y[e] * k[e]).sum()
}

fn pentachoron_is_cocycle(y: &[i64; 10]) -> bool {
    let mut div = [0i64; 5];
    for (idx, &(u, v)) in PENTACHORON_EDGES.iter().enumerate() {
        div[v] += y[idx];
        div[u] -= y[idx];
    }
    div.iter().all(|&d| d == 0)
}

fn sweep_bounded_gauge<F>(mut f: F)
where
    F: FnMut([i64; 5]),
{
    for g1 in -6..=6 {
        for g2 in -6..=6 {
            for g3 in -6..=6 {
                for g4 in -6..=6 {
                    f([0, g1, g2, g3, g4]);
                }
            }
        }
    }
}

#[test]
fn pentachoron_k5_non_unit_l1_dual_witness_and_countermodel() {
    let weights: [i64; 10] = [2, 3, 1, 4, 2, 2, 3, 2, 1, 1];
    let k_base: [i64; 10] = [2, -4, 3, 0, 1, 0, 0, 0, -2, 2];
    let y_base: [i64; 10] = [2, -3, 1, 0, 2, 0, 0, 0, -1, 1];

    // Exact cycle cocycle + non-unit box feasibility check.
    assert!(pentachoron_is_cocycle(&y_base), "y_base must annihilate coboundaries");
    for e in 0..10 {
        assert!(y_base[e].abs() <= weights[e], "y_base violates box bound on edge {e}");
    }
    let zero_gauge = [0i64; 5];
    let p_star = pentachoron_primal(&weights, &k_base, &zero_gauge);
    let d_star = pentachoron_dual(&y_base, &k_base);
    assert_eq!(p_star, 25);
    assert_eq!(d_star, 25);

    // Exhaustive bounded gauge sweep: gamma in {0} x [-6, 6]^4.
    let mut min_base = i64::MAX;
    let mut swept = 0usize;
    sweep_bounded_gauge(|g| {
        let p = pentachoron_primal(&weights, &k_base, &g);
        assert!(p >= d_star, "weak duality failed on base system at {g:?}: {p} < {d_star}");
        min_base = min_base.min(p);
        swept += 1;
    });
    assert_eq!(swept, 13usize.pow(4));
    assert_eq!(min_base, 25);

    // Gauge-shifted K5 system with non-zero optimal gaugeStar = [0, 2, -1, 3, -2].
    let gamma_star: [i64; 5] = [0, 2, -1, 3, -2];
    let shift = pentachoron_coboundary(&gamma_star);
    let mut k_shifted = [0i64; 10];
    for e in 0..10 {
        k_shifted[e] = k_base[e] + shift[e];
    }
    let p_shifted_star = pentachoron_primal(&weights, &k_shifted, &gamma_star);
    let p_shifted_zero = pentachoron_primal(&weights, &k_shifted, &zero_gauge);
    let d_shifted = pentachoron_dual(&y_base, &k_shifted);
    assert_eq!(d_shifted, 25, "cocycle dual objective must remain invariant under coboundary shift");
    assert_eq!(p_shifted_star, 25);
    assert!(
        p_shifted_zero > p_shifted_star,
        "zero gauge must be strictly suboptimal after coboundary shift ({p_shifted_zero} vs {p_shifted_star})"
    );
    let mut min_shifted = i64::MAX;
    sweep_bounded_gauge(|g| {
        let p = pentachoron_primal(&weights, &k_shifted, &g);
        assert!(p >= d_shifted, "weak duality failed on shifted system at {g:?}: {p} < {d_shifted}");
        min_shifted = min_shifted.min(p);
    });
    assert_eq!(min_shifted, 25);

    // Bottleneck countermodel: shrinking capacity on edge 0 breaks y_base box feasibility
    // and requires rerouting dual flow along 0 -> 4 -> 1.
    let mut w_bottleneck = weights;
    w_bottleneck[0] = 1;
    assert!(
        y_base[0].abs() > w_bottleneck[0],
        "bottleneck must reject naive cocycle y_base on edge 0"
    );
    let y_rerouted: [i64; 10] = [1, -3, 1, 1, 2, 0, -1, 0, -1, 1];
    assert!(pentachoron_is_cocycle(&y_rerouted), "rerouted witness must be a cocycle");
    for e in 0..10 {
        assert!(
            y_rerouted[e].abs() <= w_bottleneck[e],
            "rerouted cocycle violates bottleneck box on edge {e}"
        );
    }
    let p_bottle_star = pentachoron_primal(&w_bottleneck, &k_base, &zero_gauge);
    let d_bottle_star = pentachoron_dual(&y_rerouted, &k_base);
    assert_eq!(p_bottle_star, 23);
    assert_eq!(d_bottle_star, 23);
    let mut min_bottle = i64::MAX;
    sweep_bounded_gauge(|g| {
        let p = pentachoron_primal(&w_bottleneck, &k_base, &g);
        assert!(p >= d_bottle_star, "weak duality failed on bottleneck system at {g:?}: {p} < {d_bottle_star}");
        min_bottle = min_bottle.min(p);
    });
    assert_eq!(min_bottle, 23);
}
