use codex_check_common::recorded_path;
use checks_g09::lggr_synthetic_figures::*;
use serde_json::{json, Value};
use std::{fs, path::PathBuf};
fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../..")
}
fn capture() -> (Value, Vec<u8>) {
    let p =
        root().join("dag/derivations/09_information/lggr_i_p2_synthetic_figures/original_capture");
    (
        serde_json::from_slice(&fs::read(p.join("original_execution.json")).unwrap()).unwrap(),
        fs::read(p.join("original_arrays.bin")).unwrap(),
    )
}
#[test]
fn all_original_tables_and_model_arrays() {
    let (capture, bytes) = capture();
    let r = produce();
    let s = verify(&r, &capture, &bytes).unwrap();
    println!(
        "P2 keys={} numbers={} exact_atoms={} bit_differences={} max_abs={:e}",
        r.values.len(),
        s.scalar_numbers,
        s.exact_atoms,
        s.float_bit_differences,
        s.max_absolute_difference
    );
}
fn corrupt(v: &mut Value) -> bool {
    match v {
        Value::Number(_) => {
            *v = json!(v.as_f64().unwrap() + 0.125);
            true
        }
        Value::Bool(b) => {
            *b = !*b;
            true
        }
        Value::String(s) => {
            s.push_str(" MUTANT");
            true
        }
        Value::Array(a) => {
            if a.is_empty() {
                a.push(json!(0));
                true
            } else {
                a.iter_mut().any(corrupt)
            }
        }
        Value::Object(o) => o.values_mut().any(corrupt),
        Value::Null => {
            *v = json!(0);
            true
        }
    }
}
#[test]
fn each_output_rejects_a_semantic_change() {
    let (c, b) = capture();
    let r = produce();
    verify(&r, &c, &b).expect("unmutated baseline");
    let mut killed = 0;
    for k in r.values.keys() {
        let mut mutant = r.clone();
        assert!(corrupt(mutant.values.get_mut(k).unwrap()));
        assert!(verify(&mutant, &c, &b).is_err(), "survived {k}");
        killed += 1;
    }
    println!("semantic output controls rejected={killed}");
}
#[test]
fn reference_custody_and_coverage_fail_closed() {
    let (c, b) = capture();
    let r = produce();
    verify(&r, &c, &b).expect("unmutated baseline");
    let mut bad = b.clone();
    bad[0] ^= 1;
    assert!(verify(&r, &c, &bad).is_err());
    let mut bad = c.clone();
    bad["notebooks"][0]["cells"][0]["status"] = json!("FAIL");
    assert!(verify(&r, &bad, &b).is_err());
    let mut bad = c.clone();
    bad["notebooks"].as_array_mut().unwrap().pop();
    assert!(verify(&r, &bad, &b).is_err());
    let mut bad = c.clone();
    bad["figures"].as_array_mut().unwrap().pop();
    assert!(verify(&r, &bad, &b).is_err());
    let mut bad = c.clone();
    bad["publication_namespace"]["alphas"]["shape"] = json!([199]);
    assert!(verify(&r, &bad, &b).is_err());
    let mut bad = c.clone();
    bad["publication_namespace"]["alphas"]["offset"] = json!(b.len());
    assert!(verify(&r, &bad, &b).is_err());
    let mut bad = c.clone();
    bad["publication_namespace"]["alphas"]["sha256"] = json!("bad");
    assert!(verify(&r, &bad, &b).is_err());
}
#[test]
fn fixture_invariants_and_negative_boundaries() {
    let r = produce();
    let m = metric(&phone());
    assert_eq!(m["sample_size"], 5);
    assert_eq!(m["delta_sum"], -2);
    assert_eq!(r.values["publication.best_idx"], 51);
    assert_eq!(r.values["nb05.opt_idx"], 111);
    let a = &r.values["nb02.metrics_a"];
    let b = &r.values["nb02.metrics_b"];
    assert_eq!(a["lpr"], b["lpr"]);
    assert_eq!(a["gpr"], b["gpr"]);
    assert_ne!(a["egd"], b["egd"]);
    assert!(g1(&[(0, 1, 0), (0, 1, 1)], &[(1, 2, 0)], &[(0, 0), (1, 0)]));
    assert!(!g1(
        &[(0, 1, 0), (0, 1, 1)],
        &[(1, 2, 0)],
        &[(0, 0), (0, 0)]
    ));
    assert!(!g1(&[(0, 1, 0)], &[(1, 2, 0)], &[]));
    assert!(!g1(&[(0, 1, 0)], &[(2, 3, 0)], &[(0, 0)]));
    for e1 in 0..2 {
        for e2 in 0..2 {
            for eg in 0..2 {
                let m = metric(&[[e1, e2, eg]]);
                assert_eq!(
                    m["delta_sum"].as_i64().unwrap(),
                    eg as i64 - (e1 * e2) as i64
                );
                assert_eq!(
                    m["ngd_count"].as_u64().unwrap()
                        + m["pgd_count"].as_u64().unwrap()
                        + m["zdr_count"].as_u64().unwrap(),
                    1
                );
            }
        }
    }
    assert_eq!(
        flags(&phone(), Cut::Absent),
        vec!["NO_LISTED_DEGENERACY_OBSERVED"]
    );
    assert_ne!(
        flags(&phone(), Cut::TerminalSingleton),
        flags(&phone(), Cut::UnassessedSingleton)
    );
    assert_eq!(four_term(0., 1., 2., 3., 1., 5.), 11.);
    assert_eq!(composition_error(1., 2.), (1., 1. / (1. + 1e-12)));
}

fn check_walk(text: &str, r: &Reproduction) -> Result<(), String> {
    let mut expected = std::collections::BTreeMap::new();
    for (name, key) in [
        ("phone", "nb00.report"),
        ("system_a", "nb02.metrics_a"),
        ("system_b", "nb02.metrics_b"),
        ("cancellation", "nb06.report"),
        ("clean", "nb07.r_clean"),
        ("lggr", "nb07.r_lggr"),
    ] {
        expected.insert(name.to_string(), r.values[key].clone());
    }
    for a in 0..2 {
        for b in 0..2 {
            for g in 0..2 {
                expected.insert(format!("bool_{a}{b}{g}"), metric(&[[a, b, g]]));
            }
        }
    }
    let mut seen = std::collections::BTreeSet::new();
    for line in text.lines().filter(|l| l.starts_with("P2,")) {
        let parts: Vec<_> = line.trim().split(',').collect();
        if parts.len() != 10 {
            return Err("row width".into());
        }
        let m = expected.get(parts[1]).ok_or("unexpected fixture")?;
        if !seen.insert(parts[1].to_string()) {
            return Err("duplicate fixture".into());
        }
        let actual = parts[2..]
            .iter()
            .map(|s| s.parse::<i64>().map_err(|e| e.to_string()))
            .collect::<Result<Vec<_>, _>>()?;
        let mut wanted: Vec<_> = [
            "sample_size",
            "local_pass_count",
            "global_pass_count",
            "delta_sum",
            "ngd_count",
            "pgd_count",
            "zdr_count",
        ]
        .iter()
        .map(|k| m[k].as_i64().unwrap())
        .collect();
        wanted.push(m["ngd_count"].as_i64().unwrap() + m["pgd_count"].as_i64().unwrap());
        if actual != wanted {
            return Err(format!("{}: counts mismatch", parts[1]));
        }
    }
    if seen.len() != 14 {
        return Err("fixture coverage".into());
    }
    Ok(())
}
#[test]
fn actual_lean_reuse_and_count_comparison() {
    use sha2::{Digest, Sha256};
    use std::process::Command;
    let root = root();
    let reuse: Value =
        serde_json::from_slice(
            &fs::read(root.join(
                "dag/derivations/09_information/lggr_i_p2_synthetic_figures/proof_reuse.json",
            ))
            .unwrap(),
        )
        .unwrap();
    let records = reuse["reused"].as_array().unwrap();
    assert_eq!(records.len(), 15);
    let mut modules = std::collections::BTreeSet::new();
    for rec in records {
        let src = fs::read(root.join(rec["file"].as_str().unwrap())).unwrap();
        assert_eq!(
            format!("{:x}", Sha256::digest(&src)),
            rec["sha256"].as_str().unwrap()
        );
        modules.insert(rec["module"].as_str().unwrap());
    }
    let build = Command::new("lake")
        .arg("build")
        .args(modules)
        .current_dir(&root)
        .output()
        .expect("installed pinned Lake required");
    assert!(
        build.status.success(),
        "{}{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    println!("{}", String::from_utf8_lossy(&build.stdout));
    let run = Command::new("lake")
        .args([
            "env",
            "lean",
            "--run",
            "fm/lean/ProofChecks/DerivationSources/N09Information/LggrIP2SyntheticFigures/P2Oracle.lean",
        ])
        .current_dir(&root)
        .output()
        .unwrap();
    let text = String::from_utf8(run.stdout).unwrap();
    assert!(
        run.status.success(),
        "{text}{}",
        String::from_utf8_lossy(&run.stderr)
    );
    for rec in records {
        let name = rec["theorem"].as_str().unwrap();
        let lines: Vec<_> = text
            .lines()
            .filter(|l| l.starts_with(&format!("'{name}' ")))
            .collect();
        assert_eq!(lines.len(), 1, "missing axiom report for {name}");
        let line = lines[0];
        if !line.contains("does not depend on any axioms") {
            let ax = line
                .split("depends on axioms: [")
                .nth(1)
                .expect("axiom format")
                .trim_end_matches(']');
            assert!(
                ax.split(", ")
                    .all(|x| ["propext", "Quot.sound"].contains(&x)),
                "{line}"
            );
        }
    }
    let r = produce();
    check_walk(&text, &r).unwrap();
    let rows: Vec<_> = text.lines().filter(|l| l.starts_with("P2,")).collect();
    for i in 0..rows.len() {
        let mut mutant = rows.clone();
        let mut row = mutant[i].split(',').map(str::to_string).collect::<Vec<_>>();
        row[2] = "99".into();
        let changed = row.join(",");
        mutant[i] = &changed;
        assert!(check_walk(&mutant.join("\n"), &r).is_err());
    }
    assert!(check_walk(&rows[1..].join("\n"), &r).is_err());
    assert!(check_walk(&(text.clone() + rows[0] + "\n"), &r).is_err());
    println!("{text}\nLean: 15 existing proofs checked; 14 exact rows matched; 16 altered/missing/duplicate controls rejected.");
}
#[test]
fn renderer_covers_all_nine_producers_and_changes_with_data() {
    let r = produce();
    let renders = checks_g09::lggr_synthetic_render::render_all(&r);
    assert_eq!(renders.len(), 9);
    for (key, data) in [
        ("publication.svg", "publication.cap"),
        ("notebook_00.svg", "nb00.report"),
        ("notebook_01.svg", "nb01.rates"),
        ("notebook_02.svg", "nb02.Delta_grid"),
        ("notebook_03.svg", "nb03.pos"),
        ("notebook_04.svg", "nb04.status_matrix"),
        ("notebook_05.svg", "nb05.C"),
        ("notebook_06.svg", "nb06.report"),
        ("notebook_07.svg", "nb07.e1"),
    ] {
        let mut changed = r.clone();
        let v = changed.values.get_mut(data).unwrap();
        if data.ends_with(".report") {
            v["mean_delta_e"] = json!(0.125)
        } else if data.ends_with(".pos") {
            v["map"][0][1][0] = json!(0.2)
        } else if data.ends_with("status_matrix") {
            v[0][0] = json!(0)
        } else {
            assert!(corrupt(v));
        }
        let next = checks_g09::lggr_synthetic_render::render_all(&changed);
        assert_ne!(renders[key], next[key], "renderer ignores {data}");
        assert!(renders[key].starts_with("<svg "));
        assert!(renders[key].ends_with("</svg>\n"));
    }
    assert_eq!(renders, checks_g09::lggr_synthetic_render::render_all(&r));
}

#[test]
fn preserved_sources_and_capture_bytes_match_custody() {
    use sha2::{Digest, Sha256};
    let root = root();
    let dir = "dag/derivations/09_information/lggr_i_p2_synthetic_figures/";
    let custody: Value =
        serde_json::from_slice(&fs::read(root.join("anomalon/omega_engine/operations/operations/cicd/receipts/hypothesis_h_review/lggr_relocation/synthetic_source_custody.json")).unwrap())
            .unwrap();
    assert_eq!(custody["lggr_deletion_eligible"], false);
    for item in custody["files"].as_array().unwrap() {
        let b = fs::read(recorded_path(&root, item["path"].as_str().unwrap())).unwrap();
        assert_eq!(b.len() as u64, item["bytes"].as_u64().unwrap());
        assert_eq!(
            format!("{:x}", Sha256::digest(&b)),
            item["sha256"].as_str().unwrap()
        );
    }
    let inv: Value = serde_json::from_slice(
        &fs::read(root.join(format!("{dir}producer_inventory.json"))).unwrap(),
    )
    .unwrap();
    let (capture, _) = capture();
    assert_eq!(inv["notebooks"].as_array().unwrap().len(), 8);
    for (inventory, executed) in inv["notebooks"]
        .as_array()
        .unwrap()
        .iter()
        .zip(capture["notebooks"].as_array().unwrap())
    {
        assert_eq!(inventory["sha256"], executed["sha256"]);
        for (a, b) in inventory["code_cells"]
            .as_array()
            .unwrap()
            .iter()
            .zip(executed["cells"].as_array().unwrap())
        {
            assert_eq!(a["index"], b["index"]);
            assert_eq!(a["sha256_lf"], b["source_sha256_lf"]);
        }
        assert_eq!(
            inventory["code_cells"].as_array().unwrap().len(),
            executed["cells"].as_array().unwrap().len()
        );
    }
}

#[test]
fn committed_export_and_cell_coverage_are_current() {
    use sha2::{Digest, Sha256};
    let root = root();
    let d = root.join("dag/derivations/09_information/lggr_i_p2_synthetic_figures");
    let output = root.join("anomalon/omega_engine/operations/operations/cicd/receipts/hypothesis_h_review/lggr_relocation/synthetic_figures");
    let receipt: Value =
        serde_json::from_slice(&fs::read(output.join("receipt.json")).unwrap()).unwrap();
    let r = produce();
    let render = checks_g09::lggr_synthetic_render::render_all(&r);
    for (name, svg) in render {
        assert_eq!(fs::read(output.join(name)).unwrap(), svg.as_bytes());
    }
    let data: Value = serde_json::from_slice(&fs::read(output.join("data.json")).unwrap()).unwrap();
    let expected_bytes=serde_json::to_vec_pretty(&json!({"schema":"omega_codex.lggr_p2_rust_output/1","values":r.values,"reference":r.reference,"empirical":false,"continuous_optimum_proved":false})).unwrap();
    let saved_bytes = fs::read(output.join("data.json")).unwrap();
    // Compare the canonical producer bytes. serde_json without float_roundtrip
    // can parse shortest decimals one ULP away; parsing is not an exact-byte test.
    assert_eq!(
        format!("{:x}", Sha256::digest(&saved_bytes)),
        format!("{:x}", Sha256::digest(&expected_bytes)),
        "stale canonical numeric export"
    );
    assert_eq!(data["reference"], json!(r.reference));
    for f in receipt["outputs"].as_array().unwrap() {
        let b = fs::read(output.join(f["path"].as_str().unwrap())).unwrap();
        assert_eq!(b.len() as u64, f["bytes"].as_u64().unwrap());
        assert_eq!(
            format!("{:x}", Sha256::digest(&b)),
            f["sha256"].as_str().unwrap()
        );
    }
    for f in receipt["implementation_inputs"].as_array().unwrap() {
        let b = fs::read(recorded_path(&root, f["path"].as_str().unwrap())).unwrap();
        assert_eq!(
            format!("{:x}", Sha256::digest(&b)),
            f["sha256"].as_str().unwrap()
        );
    }
    let coverage: Value =
        serde_json::from_slice(&fs::read(d.join("cell_correspondence.json")).unwrap()).unwrap();
    let inventory: Value =
        serde_json::from_slice(&fs::read(d.join("producer_inventory.json")).unwrap()).unwrap();
    let mut wanted = std::collections::BTreeSet::new();
    for nb in inventory["notebooks"].as_array().unwrap() {
        for cell in nb["code_cells"].as_array().unwrap() {
            wanted.insert((
                nb["path"].as_str().unwrap().to_string(),
                cell["index"].as_u64().unwrap(),
            ));
        }
    }
    let mut actual = std::collections::BTreeSet::new();
    for cell in coverage["cells"].as_array().unwrap() {
        assert!(actual.insert((
            cell["notebook"].as_str().unwrap().to_string(),
            cell["code_cell"].as_u64().unwrap()
        )));
        for key in cell["outputs"].as_array().unwrap() {
            let key = key.as_str().unwrap();
            if key.starts_with("nb") {
                assert!(r.values.contains_key(key), "unbound output {key}");
            } else if key.ends_with(".svg") {
                assert!(output.join(key).is_file());
            }
        }
    }
    assert_eq!(actual, wanted);
    assert_eq!(actual.len(), 37);
}
