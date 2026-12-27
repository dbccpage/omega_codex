use aleph::{
    auth, dual,
    fence::{self, AuthorityEffect, Encoding, ALL_ENCODINGS, MIN_EXPOSURE},
    finite_models::{self, HistoryEvent},
    mark, minus_one::{self, Polarity, Port, Role},
    obstruction, refinement, relation, wire,
};
use serde_json::Value;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn lean_binary_path() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let exe_name = if cfg!(windows) {
        "aleph-lean-check.exe"
    } else {
        "aleph-lean-check"
    };
    manifest_dir
        .join("../../atlas/ANA-000-ALEPH/lean4/.lake/build/bin")
        .join(exe_name)
}

fn run_binary_jsonl(bin: &std::path::Path, input: &str) -> Vec<Value> {
    assert!(
        bin.is_file(),
        "required binary missing at {} (build it before running differential tests)",
        bin.display()
    );
    let mut child = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("failed to spawn {}: {e}", bin.display()));
    let mut stdin = child.stdin.take().expect("stdin pipe");
    let input_owned = input.to_string();
    let writer = std::thread::spawn(move || {
        let _ = stdin.write_all(input_owned.as_bytes());
        let _ = stdin.flush();
    });
    let output = child.wait_with_output().expect("wait output");
    writer.join().expect("stdin writer thread panicked");
    assert!(
        output.status.success(),
        "binary {} failed (status={:?}):\nstderr={}",
        bin.display(),
        output.status.code(),
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).expect("utf8 stdout");
    stdout
        .lines()
        .map(|l| l.trim())
        .filter(|l| !l.is_empty())
        .map(|l| {
            serde_json::from_str::<Value>(l)
                .unwrap_or_else(|e| panic!("invalid JSON line from {}: {e}\nline={l}", bin.display()))
        })
        .collect()
}

fn assert_outputs_match(lean_vals: &[Value], rust_vals: &[Value]) -> Result<(), String> {
    if lean_vals.len() != rust_vals.len() {
        return Err(format!(
            "line count mismatch: lean={} rust={}",
            lean_vals.len(),
            rust_vals.len()
        ));
    }
    for (i, (lv, rv)) in lean_vals.iter().zip(rust_vals.iter()).enumerate() {
        if lv != rv {
            return Err(format!("mismatch at case index {i}:\n  lean={lv}\n  rust={rv}"));
        }
    }
    Ok(())
}

#[test]
fn unit_core_invariants() {
    for enc in ALL_ENCODINGS {
        assert!(fence::exposed(enc).len() >= MIN_EXPOSURE);
    }
    assert_eq!(fence::exposed(Encoding::NumeralOne).len(), MIN_EXPOSURE);

    // PreMark Yoneda / noAnonymousChoice on Bool
    let slot0 = [false, true, false, true];
    let slot1 = [false, false, true, true];
    assert_eq!(mark::find_yoneda_slot(2, &slot0), Some(0));
    assert_eq!(mark::find_yoneda_slot(2, &slot1), Some(1));
    assert_eq!(mark::no_anonymous_choice_bool(&slot0), Some(true));
    assert_eq!(mark::no_anonymous_choice_bool(&slot1), Some(true));
    assert_eq!(mark::find_yoneda_slot(2, &[true, true, true, true]), None);

    // MinusOne g3System
    let g3 = minus_one::check_confrontation(
        &[Polarity::Miss, Polarity::Miss, Polarity::Hit],
        &[
            (Port { tok: 0, role: Role::Adm }, Port { tok: 2, role: Role::Adm }),
            (Port { tok: 0, role: Role::Dem }, Port { tok: 1, role: Role::Adm }),
            (Port { tok: 1, role: Role::Dem }, Port { tok: 2, role: Role::Dem }),
        ],
    )
    .expect("g3 valid");
    assert!(!g3.unlinked);
    assert!(!g3.role_preserving);
    assert!(g3.irrefl_hit);
    assert!(g3.coherent);
    assert_eq!(g3.num_loci, 3);

    // Relation WIR
    let wir = relation::check_wir(&[vec![false, true], vec![false, false]], Some(0), Some(1))
        .expect("wir valid");
    assert!(wir.irrefl && !wir.symm && wir.witness_valid && wir.endpoints_distinct);

    // Obstruction & Joint
    let obs = obstruction::check_obstruction(&[0, 0], &[0, 1]).expect("obs");
    assert!(obs.has_obstruction && !obs.fiber_constant && !obs.push_need_apart_irrefl);
    let joint = refinement::check_joint(&[0, 0], &[0, 1]).expect("joint");
    assert!(joint.joint_refines_pi && joint.joint_refines_need && joint.joint_idempotent && joint.strictly_separates_cert);

    // AuthIncompleteness
    let auth_v = auth::check_auth(&[0, 0], &[false, true], Some(&[[0, 1]])).expect("auth");
    assert!(!auth_v.adequate && auth_v.factors_through_authorizer == Some(false));

    // Dual Words & Cycle
    assert_eq!(dual::words_norm(&[dual::Op::Down, dual::Op::Up]), (0, 0));
    assert_eq!(dual::words_norm(&[dual::Op::Up, dual::Op::Down]), (1, 1));
    let receipt = dual::certify_gluing([1, 0, 0]);
    assert_eq!(receipt.global_boundary, 1);
    assert!(!receipt.globally_green);
    assert_eq!(receipt.authority, AuthorityEffect::None);

    // Finite models controls
    assert!(finite_models::near(10, 11) && finite_models::near(11, 12) && finite_models::separated(10, 12));
    assert_eq!(
        finite_models::memory_report(&[false, true, true], 0),
        finite_models::memory_report(&[true, false, true], 1)
    );
    let h = vec![
        HistoryEvent::Admit { expression: String::new() },
        HistoryEvent::Withdraw { expression: String::new() },
        HistoryEvent::Admit { expression: String::new() },
    ];
    assert!(finite_models::available(&h, ""));
    assert!(!finite_models::available_after_any_withdrawal(&h, ""));

    // Wire error handling
    let bad = wire::handle_jsonl_line(r#"{"id":"x","op":"no_such_op","payload":{}}"#).unwrap();
    let bad_v: Value = serde_json::from_str(&bad).unwrap();
    assert_eq!(bad_v["ok"], Value::Bool(false));
    assert_eq!(bad_v["authority_effect"], Value::String("none".to_string()));
}

#[test]
fn lean_and_rust_binaries_match_fixture_corpus() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let fixtures = std::fs::read_to_string(manifest_dir.join("fixtures/differential_cases.jsonl"))
        .expect("read fixtures");
    let rust_bin = PathBuf::from(env!("CARGO_BIN_EXE_aleph-check"));
    let lean_bin = lean_binary_path();

    let rust_vals = run_binary_jsonl(&rust_bin, &fixtures);
    let lean_vals = run_binary_jsonl(&lean_bin, &fixtures);

    assert!(rust_vals.len() >= 50, "expected >= 50 fixture cases, got {}", rust_vals.len());
    assert_outputs_match(&lean_vals, &rust_vals).expect("Lean and Rust fixture outputs must match");
    for v in &rust_vals {
        assert_eq!(v["ok"], Value::Bool(true), "unexpected failure in fixture: {v}");
        assert_eq!(v["authority_effect"], Value::String("none".to_string()));
    }
}

#[test]
fn differential_detects_perturbed_verdict() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let fixtures = std::fs::read_to_string(manifest_dir.join("fixtures/differential_cases.jsonl"))
        .expect("read fixtures");
    let rust_bin = PathBuf::from(env!("CARGO_BIN_EXE_aleph-check"));
    let lean_bin = lean_binary_path();

    let rust_vals = run_binary_jsonl(&rust_bin, &fixtures);
    let mut perturbed = run_binary_jsonl(&lean_bin, &fixtures);
    let target = perturbed
        .iter_mut()
        .find(|v| v["id"] == "cycle-twisted")
        .expect("cycle-twisted case present");
    target["result"]["receipt"]["globally_green"] = Value::Bool(true);

    let err = assert_outputs_match(&perturbed, &rust_vals)
        .expect_err("differential comparator must fail on perturbed verdict");
    assert!(err.contains("mismatch"), "unexpected error text: {err}");
}

#[test]
fn lean_and_rust_match_seeded_random_cases() {
    let mut state: u64 = 0x5EED_A1EF_2026_1226;
    let mut next_u64 = || -> u64 {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        state
    };

    let mut lines = Vec::new();
    for i in 0..20 {
        let len = (next_u64() % 12) as usize;
        let ops: Vec<&str> = (0..len)
            .map(|_| if (next_u64() & 1) == 0 { "up" } else { "down" })
            .collect();
        lines.push(
            serde_json::json!({
                "id": format!("rand-word-{i}"),
                "op": "words_norm",
                "payload": { "ops": ops }
            })
            .to_string(),
        );
    }
    for i in 0..20 {
        let n = 1 + (next_u64() % 6) as usize;
        let pi: Vec<i64> = (0..n).map(|_| (next_u64() % 3) as i64).collect();
        let need: Vec<i64> = (0..n).map(|_| (next_u64() % 3) as i64).collect();
        lines.push(
            serde_json::json!({
                "id": format!("rand-obs-{i}"),
                "op": "obstruction_check",
                "payload": { "pi": pi, "need": need }
            })
            .to_string(),
        );
    }
    for i in 0..10 {
        let g = [
            ((next_u64() % 9) as i64) - 4,
            ((next_u64() % 9) as i64) - 4,
            ((next_u64() % 9) as i64) - 4,
        ];
        let f = [
            ((next_u64() % 7) as i64) - 3,
            ((next_u64() % 7) as i64) - 3,
            ((next_u64() % 7) as i64) - 3,
        ];
        lines.push(
            serde_json::json!({
                "id": format!("rand-cycle-{i}"),
                "op": "cycle_certify_gluing",
                "payload": { "g": g, "f": f }
            })
            .to_string(),
        );
    }
    let input = lines.join("\n") + "\n";

    let rust_bin = PathBuf::from(env!("CARGO_BIN_EXE_aleph-check"));
    let lean_bin = lean_binary_path();
    let rust_vals = run_binary_jsonl(&rust_bin, &input);
    let lean_vals = run_binary_jsonl(&lean_bin, &input);

    assert_eq!(rust_vals.len(), 50);
    assert_outputs_match(&lean_vals, &rust_vals)
        .expect("Lean and Rust seeded random outputs must match");
}

#[test]
fn lean_and_rust_match_large_carrier_fuzz() {
    let mut state: u64 = 0xA1EF_F022_C0DE_0064;
    let mut next_u64 = || -> u64 {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        state
    };

    let mut lines = Vec::with_capacity(125);

    // 1. words_norm: 20 cases with lengths 24..=64
    for i in 0..20 {
        let len = 24 + (next_u64() % 41) as usize;
        let ops: Vec<&str> = (0..len)
            .map(|_| if (next_u64() & 1) == 0 { "up" } else { "down" })
            .collect();
        lines.push(
            serde_json::json!({
                "id": format!("lc-word-{i}"),
                "op": "words_norm",
                "payload": { "ops": ops }
            })
            .to_string(),
        );
    }

    // 2. obstruction_check: 20 cases with n in 16..=64 (incl. 3 explicit fiber-constant controls at n=32,48,64)
    for i in 0..20 {
        let (pi, need): (Vec<i64>, Vec<i64>) = if i < 3 {
            let n = [32usize, 48, 64][i];
            let p: Vec<i64> = (0..n).map(|_| (next_u64() % 8) as i64).collect();
            let q: Vec<i64> = p.iter().map(|&v| v * 3 + 1).collect();
            (p, q)
        } else {
            let n = 16 + (next_u64() % 49) as usize;
            let p: Vec<i64> = (0..n).map(|_| (next_u64() % 8) as i64).collect();
            let q: Vec<i64> = (0..n).map(|_| (next_u64() % 8) as i64).collect();
            (p, q)
        };
        lines.push(
            serde_json::json!({
                "id": format!("lc-obs-{i}"),
                "op": "obstruction_check",
                "payload": { "pi": pi, "need": need }
            })
            .to_string(),
        );
    }

    // 3. fin_decode: 20 cases with n in 16..=64 (start, mid, end, dup, absent)
    for i in 0..20 {
        let n = 16 + (next_u64() % 49) as usize;
        let c: Vec<i64> = (0..n).map(|_| (next_u64() % 20) as i64).collect();
        let d: Vec<bool> = (0..n).map(|_| (next_u64() & 1) == 1).collect();
        let y = match i % 5 {
            0 => c[0],
            1 => c[n / 2],
            2 => c[n - 1],
            3 => c[(next_u64() as usize) % n],
            _ => 999,
        };
        lines.push(
            serde_json::json!({
                "id": format!("lc-dec-{i}"),
                "op": "fin_decode",
                "payload": { "c": c, "d": d, "y": y }
            })
            .to_string(),
        );
    }

    // 4. refinement_joint: 15 cases with n in 16..=48
    for i in 0..15 {
        let n = 16 + (next_u64() % 33) as usize;
        let pi: Vec<i64> = (0..n).map(|_| (next_u64() % 6) as i64).collect();
        let need: Vec<i64> = (0..n).map(|_| (next_u64() % 6) as i64).collect();
        lines.push(
            serde_json::json!({
                "id": format!("lc-ref-{i}"),
                "op": "refinement_joint",
                "payload": { "pi": pi, "need": need }
            })
            .to_string(),
        );
    }

    // 5. auth_check: 15 cases with n in 16..=48
    for i in 0..15 {
        let n = 16 + (next_u64() % 33) as usize;
        let report: Vec<i64> = (0..n).map(|_| (next_u64() % 8) as i64).collect();
        let valid: Vec<bool> = if i % 3 == 0 {
            report.iter().map(|&r| (r & 1) == 0).collect()
        } else {
            (0..n).map(|_| (next_u64() & 1) == 1).collect()
        };
        let auth_map = if i % 2 == 0 {
            let entries: Vec<[i64; 2]> = (0..8)
                .map(|k| [k, if i % 3 == 0 { 1 - (k & 1) } else { (next_u64() & 1) as i64 }])
                .collect();
            serde_json::json!(entries)
        } else {
            serde_json::Value::Null
        };
        lines.push(
            serde_json::json!({
                "id": format!("lc-auth-{i}"),
                "op": "auth_check",
                "payload": { "report": report, "valid": valid, "authorize_map": auth_map }
            })
            .to_string(),
        );
    }

    // 6. minus_one_check: 15 cases with num_toks in 10..=32 and glue edges 0..=48
    for i in 0..15 {
        let n = 10 + (next_u64() % 23) as usize;
        let verdicts: Vec<&str> = (0..n)
            .map(|_| if (next_u64() & 1) == 0 { "hit" } else { "miss" })
            .collect();
        let edge_count = (next_u64() % 49) as usize;
        let glue: Vec<serde_json::Value> = (0..edge_count)
            .map(|_| {
                let t1 = (next_u64() as usize) % n;
                let t2 = (next_u64() as usize) % n;
                let r1 = if i % 4 == 0 {
                    if (next_u64() & 1) == 0 { "adm" } else { "dem" }
                } else if (next_u64() & 1) == 0 {
                    "adm"
                } else {
                    "dem"
                };
                let r2 = if i % 4 == 0 {
                    r1
                } else if (next_u64() & 1) == 0 {
                    "adm"
                } else {
                    "dem"
                };
                serde_json::json!([
                    { "tok": t1, "role": r1 },
                    { "tok": t2, "role": r2 }
                ])
            })
            .collect();
        lines.push(
            serde_json::json!({
                "id": format!("lc-m1-{i}"),
                "op": "minus_one_check",
                "payload": { "verdicts": verdicts, "glue": glue }
            })
            .to_string(),
        );
    }

    // 7. relation_wir: 10 cases with square matrices n in 12..=32
    for i in 0..10 {
        let n = 12 + (next_u64() % 21) as usize;
        let force_irrefl = i % 2 == 0;
        let rel: Vec<Vec<bool>> = (0..n)
            .map(|r| {
                (0..n)
                    .map(|c| {
                        if force_irrefl && r == c {
                            false
                        } else {
                            (next_u64() % 5) == 0
                        }
                    })
                    .collect()
            })
            .collect();
        let left = (next_u64() as usize) % n;
        let right = (next_u64() as usize) % n;
        lines.push(
            serde_json::json!({
                "id": format!("lc-wir-{i}"),
                "op": "relation_wir",
                "payload": { "rel": rel, "left": left, "right": right }
            })
            .to_string(),
        );
    }

    // 8. cycle_certify_gluing: 5 cases with large signed ints in [-100_000, 100_000]
    for i in 0..5 {
        let f = [
            ((next_u64() % 200_001) as i64) - 100_000,
            ((next_u64() % 200_001) as i64) - 100_000,
            ((next_u64() % 200_001) as i64) - 100_000,
        ];
        let g = if i < 2 {
            [f[1] - f[0], f[2] - f[1], f[0] - f[2]]
        } else {
            [
                ((next_u64() % 200_001) as i64) - 100_000,
                ((next_u64() % 200_001) as i64) - 100_000,
                ((next_u64() % 200_001) as i64) - 100_000,
            ]
        };
        lines.push(
            serde_json::json!({
                "id": format!("lc-cycle-{i}"),
                "op": "cycle_certify_gluing",
                "payload": { "g": g, "f": f }
            })
            .to_string(),
        );
    }

    // 9. finite_models_control: 5 cases with large u64, mem_values 24..=48, history 20..=40
    for i in 0..5 {
        let left = next_u64() % 10_000_000;
        let right = if i % 2 == 0 {
            left + (next_u64() % 2)
        } else {
            left.saturating_add(2 + (next_u64() % 50))
        };
        let mem_len = 24 + (next_u64() % 25) as usize;
        let mem_values: Vec<bool> = (0..mem_len).map(|_| (next_u64() & 1) == 1).collect();
        let removed_index = (next_u64() as usize) % mem_len;
        let hist_len = 20 + (next_u64() % 21) as usize;
        let exprs = ["e0", "e1", "e2"];
        let history: Vec<serde_json::Value> = (0..hist_len)
            .map(|_| match next_u64() % 3 {
                0 => serde_json::json!({
                    "kind": "admit",
                    "expression": exprs[(next_u64() as usize) % exprs.len()]
                }),
                1 => serde_json::json!({
                    "kind": "withdraw",
                    "expression": exprs[(next_u64() as usize) % exprs.len()]
                }),
                _ => serde_json::json!({ "kind": "other" }),
            })
            .collect();
        lines.push(
            serde_json::json!({
                "id": format!("lc-fm-{i}"),
                "op": "finite_models_control",
                "payload": {
                    "left": left,
                    "right": right,
                    "mem_values": mem_values,
                    "removed_index": removed_index,
                    "history": history,
                    "target": "e0"
                }
            })
            .to_string(),
        );
    }

    assert_eq!(lines.len(), 125);
    let input = lines.join("\n") + "\n";

    let rust_bin = PathBuf::from(env!("CARGO_BIN_EXE_aleph-check"));
    let lean_bin = lean_binary_path();

    let t_rust = std::time::Instant::now();
    let rust_vals = run_binary_jsonl(&rust_bin, &input);
    let rust_ms = t_rust.elapsed().as_millis();

    let t_lean = std::time::Instant::now();
    let lean_vals = run_binary_jsonl(&lean_bin, &input);
    let lean_ms = t_lean.elapsed().as_millis();

    assert_eq!(rust_vals.len(), 125);
    assert_outputs_match(&lean_vals, &rust_vals)
        .expect("Lean and Rust large-carrier fuzz outputs must match");
    for v in &rust_vals {
        assert_eq!(v["ok"], Value::Bool(true), "unexpected failure in fuzz case: {v}");
        assert_eq!(v["authority_effect"], Value::String("none".to_string()));
    }

    // Negative control on large-carrier output stream
    let mut perturbed = lean_vals.clone();
    perturbed[0]["result"]["up"] = Value::from(perturbed[0]["result"]["up"].as_u64().unwrap() + 1);
    assert!(
        assert_outputs_match(&perturbed, &rust_vals).is_err(),
        "large-carrier comparator must reject perturbed output"
    );

    println!(
        "large_carrier_fuzz: 125/125 matched (max n=64, rust={}ms, lean={}ms)",
        rust_ms, lean_ms
    );
}

