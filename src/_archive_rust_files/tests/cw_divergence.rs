//! Independent checks for the perception-divergence nodes.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M10 node id leaves the allowed bands.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|p| p.join("lakefile.toml").is_file())
        .expect("repository root containing lakefile.toml")
        .to_path_buf()
}

fn word_has(needle: &str, text: &str) -> bool {
    let bytes = text.as_bytes();
    let n = needle.as_bytes();
    if n.is_empty() || bytes.len() < n.len() {
        return false;
    }
    let mut i = 0usize;
    while i + n.len() <= bytes.len() {
        if &bytes[i..i + n.len()] == n {
            let before_ok = i == 0 || !bytes[i - 1].is_ascii_alphanumeric() && bytes[i - 1] != b'_';
            let after = i + n.len();
            let after_ok = after == bytes.len() || !bytes[after].is_ascii_alphanumeric() && bytes[after] != b'_';
            if before_ok && after_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn id_in_band(id: &str) -> bool {
    if let Some(rest) = id.strip_prefix("DER-") {
        if let Ok(n) = rest.parse::<u32>() {
            return (10500..=10999).contains(&n);
        }
    }
    if let Some(rest) = id.strip_prefix("OWE-") {
        if let Ok(n) = rest.parse::<u32>() {
            return (8000..=8999).contains(&n);
        }
    }
    false
}

fn belief(s: i64) -> i64 {
    5 - s
}

fn reclass(theta: i64, s: i64) -> i64 {
    if s < theta { 0 } else { s }
}

fn step(theta: i64, o: i64) -> i64 {
    theta.max(o + 1)
}

fn theta_of(theta0: i64, hist: &[i64]) -> i64 {
    hist.iter().fold(theta0, |th, o| step(th, *o))
}

fn pool_max(a: i64, b: i64, c: i64) -> i64 {
    a.max(b.max(c))
}

fn top_report(th: i64, a: i64, b: i64, c: i64) -> i64 {
    reclass(th, reclass(th, pool_max(a, b, c)))
}

fn gap(th: i64, a: i64, b: i64, c: i64) -> i64 {
    belief(top_report(th, a, b, c)) - belief(pool_max(a, b, c))
}

fn dist(a: i64, b: i64) -> i64 {
    if a <= b { b - a } else { a - b }
}

fn shade(s: i64) -> i64 {
    match s {
        0 | 1 => 0,
        2 | 3 => 2,
        _ => panic!("level out of range"),
    }
}

fn kstep(tau: &[u32], d: u32) -> u32 {
    tau.iter().filter(|t| **t <= d).count() as u32
}

fn cascade(tau: &[u32]) -> u32 {
    let mut d = 0u32;
    for _ in 0..tau.len() {
        d = kstep(tau, d);
    }
    d
}

fn cascade_index(idx: i64, x: i64) -> i64 {
    if idx <= -2 || 2 <= idx { idx } else { idx + x }
}

fn cascade_action(idx: i64, x: i64) -> i64 {
    if idx <= -2 || 2 <= idx {
        if 0 <= idx { 1 } else { -1 }
    } else {
        let v = idx + x;
        if v == 0 { x } else if 0 < v { 1 } else { -1 }
    }
}

#[test]
fn threshold_drift_and_identity_channel() {
    let flights = [1, 2, 3];
    assert_eq!(theta_of(1, &[]), 1);
    assert_eq!(theta_of(1, &[1]), 2);
    assert_eq!(theta_of(1, &[1, 2]), 3);
    assert_eq!(theta_of(1, &flights), 4);
    assert!(step(1, 3) >= 1);
    assert!(theta_of(1, &flights) >= theta_of(1, &[1, 2]));
    let records: [&[i64]; 4] = [&[], &[1], &[1, 2], &flights];
    let gaps = [0, 0, 0, 3];
    for (hist, expected) in records.iter().zip(gaps) {
        assert_eq!(gap(theta_of(1, hist), 3, 3, 0), expected);
    }
    assert!(0 <= 1 && 1 <= 2 && 2 <= 3);
    assert!(0 <= 0 && 1 <= 1 && 2 <= 2 && 3 <= 3);
}

#[test]
fn residuals_collisions_and_local_mismatch() {
    let flights = [1, 2, 3];
    assert_eq!(gap(theta_of(1, &flights), 3, 3, 0), 3);
    assert_eq!(gap(1, 3, 3, 0), 0);
    assert_eq!(gap(4, 3, 3, 0), 3);
    assert_eq!(belief(top_report(4, 3, 3, 0)), 5);
    assert_eq!(belief(pool_max(3, 3, 0)), 2);
    for a in 0..4 {
        for b in 0..4 {
            for c in 0..4 {
                assert_eq!(gap(1, a, b, c), 0);
                for th in 0..6 {
                    assert!(gap(th, a, b, c) >= 0);
                }
                assert_eq!(reclass(4, pool_max(a, b, c)), 0);
            }
        }
    }
    assert_eq!(theta_of(1, &flights), 4);
    for s in 0..4 {
        assert_eq!(reclass(4, reclass(4, s)), reclass(4, s));
    }
    assert_eq!(reclass(4, 0), reclass(4, 3));
    assert_ne!(belief(0), belief(3));
    for s in 0..4 {
        for t in 0..4 {
            assert!(dist(belief(s), belief(t)) <= 3);
        }
    }
    assert_eq!(dist(belief(0), belief(3)), 3);
    assert_eq!((3 + 1) / 2, 2);
    assert_eq!(reclass(4, pool_max(0, 0, 0)), 0);
    assert_eq!(reclass(4, pool_max(1, 0, 0)), 0);
    assert_eq!(belief(pool_max(0, 0, 0)), 5);
    assert_eq!(belief(pool_max(1, 0, 0)), 4);
    assert_ne!(5, 4);
    assert_eq!(theta_of(1, &[]), 1);
    assert_eq!(theta_of(1, &flights), 4);
    assert_ne!(3, 4);
    assert_eq!(3 + 1 + 1 + 1, 6);
    assert_eq!(belief(shade(3)) - belief(3), 1);
    assert_eq!(shade(0), 0);
    assert_eq!(shade(1), 0);
    assert_eq!(shade(2), 2);
    assert_eq!(shade(3), 2);
    assert_eq!(belief(0) - belief(1), 1);
    assert_eq!(belief(2) - belief(3), 1);
    assert_eq!((1 + 1) / 2, 1);
    assert!(4u32.pow(3) <= 2u32.pow(22));
    assert!(2u32.pow(22) < 4u32.pow(12));
    assert_eq!(4 + 1, 5);
    assert_eq!(5 + 1, 6);
    assert_ne!(6, 4);
}

#[test]
fn threshold_counts_and_hidden_signals() {
    let room = [0u32, 0, 3, 3, 4];
    assert!(kstep(&room, 0) <= kstep(&room, 2));
    assert!(kstep(&room, 2) <= kstep(&room, 4));
    assert!(kstep(&room, 4) <= room.len() as u32);
    assert_eq!(cascade(&room), 2);
    assert_eq!(kstep(&room, 2), 2);
    let tipped = [2u32, 0, 0, 3, 3, 4];
    assert_eq!(cascade(&tipped), 6);
    assert_eq!(room.len() as u32 - cascade(&room), 3);
    assert_ne!(cascade(&room), room.len() as u32);
    let prefixed = [0u32, 0, 0, 3, 3, 4];
    assert_eq!(cascade(&prefixed), 6);
    assert_eq!(prefixed.len(), 6);
    assert_eq!(cascade_index(0, 1), 1);
    assert_eq!(cascade_action(0, 1), 1);
    assert_eq!(cascade_index(1, 1), 2);
    assert_eq!(cascade_action(1, 1), 1);
    assert_eq!(cascade_index(2, -1), 2);
    assert_eq!(cascade_action(2, -1), 1);
    assert_eq!((1 + 1 + -1 + -1 + -1 + -1) - 2, -4);
}

#[test]
fn perception_divergence_axioms_and_node_ids() {
    let root = repo_root();
    let lean_rel = Path::new("fm/lean/CognitiveWarfare/PerceptionDivergence.lean");
    let source = fs::read_to_string(root.join(lean_rel)).expect("lean source");
    for bad in ["sorry", "Classical.choice", "omega", "native_decide", "sorryAx"] {
        assert!(!word_has(bad, &source), "forbidden token {bad}");
    }
    let mut names = Vec::new();
    for line in source.lines() {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix("theorem ") {
            let name = rest
                .split(|c: char| c.is_whitespace() || c == '(' || c == '{' || c == ':')
                .next()
                .unwrap();
            names.push(name.to_string());
        }
    }
    assert_eq!(names.len(), 28);

    let dag_text = fs::read_to_string(root.join("dag/derivation_dag.json")).expect("dag");
    let mut found = Vec::new();
    let marker = "\"code\": \"CW-M10-";
    let mut search_from = 0usize;
    while let Some(rel) = dag_text[search_from..].find(marker) {
        let at = search_from + rel;
        let prior = &dag_text[..at];
        let id_key = prior.rfind("\"id\": \"").expect("id before code");
        let id_start = id_key + "\"id\": \"".len();
        let id_end = dag_text[id_start..].find('"').expect("id end") + id_start;
        let id = &dag_text[id_start..id_end];
        assert!(id_in_band(id), "id {id} outside the allowed band");
        found.push(id.to_string());
        search_from = at + marker.len();
    }
    found.sort();
    assert_eq!(
        found,
        vec!["DER-10542", "DER-10543", "DER-10544", "OWE-8025",]
    );

    let tmp = std::env::temp_dir().join("cw_divergence_axioms.lean");
    let mut script = String::from("import CognitiveWarfare.PerceptionDivergence\n");
    for name in &names {
        script.push_str(&format!("#print axioms PerceptionDivergence.{name}\n"));
    }
    fs::write(&tmp, script).expect("temp lean");
    let output = Command::new("lake")
        .args(["env", "lean", tmp.to_str().expect("tmp path")])
        .current_dir(&root)
        .output()
        .expect("lake env lean");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "axiom print failed\n{stdout}\n{stderr}");
    for line in stdout.lines() {
        if let Some(rest) = line.split("depends on axioms:").nth(1) {
            let inside = rest.trim().trim_start_matches('[').trim_end_matches(']');
            for axiom in inside.split(',') {
                let axiom = axiom.trim();
                if axiom.is_empty() {
                    continue;
                }
                assert!(
                    axiom == "propext" || axiom == "Quot.sound",
                    "bad axiom {axiom} in {line}"
                );
            }
        } else {
            assert!(
                line.contains("does not depend on any axioms"),
                "unexpected axiom line: {line}"
            );
        }
    }
}
