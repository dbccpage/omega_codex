//! Independent checks for the atlas-spine nodes.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M08 node id leaves the allowed bands.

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

fn sgn(bit: bool) -> i32 {
    if bit { 1 } else { -1 }
}

fn chsh_score(a0: bool, a1: bool, b0: bool, b1: bool) -> i32 {
    sgn(a0) * (sgn(b0) + sgn(b1)) + sgn(a1) * (sgn(b0) - sgn(b1))
}

fn joint_code(i: u32) -> u32 {
    if i < 6 { i } else { 0 }
}

#[test]
fn fibre_and_authorization_fixtures() {
    let report = |_s: bool| true;
    let answer = |s: bool| s;
    assert_eq!(report(false), report(true));
    assert_ne!(answer(false), answer(true));
    let flip = |b: bool| !b;
    assert_eq!(flip(report(false)), flip(report(true)));
    assert!(3u32 > 2);
    assert!(!(3u32 > 4));
    let authorized = |e: bool, m: bool| e && m;
    assert!(!authorized(true, false));
    assert!(authorized(true, true));
    let in_a = |n: u32| n == 0 || n == 1;
    let in_b = |n: u32| n == 1 || n == 2;
    let in_c = |n: u32| n == 0 || n == 2;
    assert!(in_a(1) && in_b(1));
    assert!(in_b(2) && in_c(2));
    assert!(in_c(0) && in_a(0));
    for n in 0..=2 {
        assert!(!(in_a(n) && in_b(n) && in_c(n)));
    }
    let fibre_accept = |reported: bool, ok: bool| !reported || ok;
    assert!(!fibre_accept(true, false));
    assert!(fibre_accept(false, true) && fibre_accept(false, false));
}

#[test]
fn chsh_and_click_numerals() {
    for bits in 0..16 {
        let a0 = bits & 1 == 1;
        let a1 = bits & 2 == 2;
        let b0 = bits & 4 == 4;
        let b1 = bits & 8 == 8;
        let s = chsh_score(a0, a1, b0, b1);
        assert!(s == 2 || s == -2, "score {s}");
    }
    assert!(344u32 > 2 * 125);
    assert!(14u32 > 2 * 5);
    assert_eq!((4 * 125 - 344) / 2, 78);
    assert_eq!(125 - 78, 47);
    assert_eq!(2 * 47, 94);
    assert_eq!((4 * 5 - 14) / 2, 3);
    assert_eq!(5 - 3, 2);
    assert_eq!(2 * 2, 4);
    assert_eq!(9u32, 2 * 4 + 1);
    assert_eq!(9 - 2 * 4, 1);
    assert_eq!(9 - 2 * 3, 3);
    assert_ne!(9u32, 2 * 0);
    assert_ne!(9u32, 2 * 1);
    assert_ne!(9u32, 2 * 2);
    assert_ne!(9u32, 2 * 3);
    assert_ne!(9u32, 2 * 4);
    assert!(2 * 5 > 9);
    assert_eq!(9 % 2, 1);
    assert_eq!(18u32, 2 * 9);
    assert_ne!(2u32, 0);
}

#[test]
fn ranking_stopping_and_cochain_numerals() {
    let cycle = |e01: bool, e12: bool, e20: bool| e01 && e12 && e20;
    assert!(!cycle(true, true, false));
    assert!(!cycle(true, false, true));
    assert!(!cycle(false, true, true));
    assert!(cycle(true, true, true));
    assert!(3u32 < 4 && 0 < 1 && 1 < 2 && 2 < 3 && 3 > 2);
    for i in 0..6 {
        assert_eq!(joint_code(i), i);
    }
    assert_eq!(joint_code(6), joint_code(0));
    assert_eq!(2u32 * 3, 6);
    assert!(7u32 > 6);
    let alt = |t: u32| t % 2;
    assert_eq!(alt(0), alt(2));
    assert_eq!(alt(1), alt(3));
    assert_ne!(alt(0), alt(1));
    assert!(3u32 + 2 <= 5);
    assert_eq!(4 + 1, 3 + 2);
    assert_eq!(2 * (1 + 1), 4);
    assert_eq!(3 * 3, 9);
    assert_eq!(4u32.min(2), 2);
    let telescope = |a: i64, b: i64, c: i64| (b - a) + (c - b) + (a - c);
    assert_eq!(telescope(-2, 8, -4), 0);
    assert_eq!(telescope(0, 0, 0), 0);
    assert_eq!((5i64 - 3) + (3 - 1), 5 - 1);
    assert_eq!((5i64 - 3) + (3 - 5), 0);
    assert_eq!(0i64 + 0 + 0, 0);
    assert_ne!(1i64, 0);
    assert_eq!(1i64 + -1, 0);
}

#[test]
fn ledger_status_numerals() {
    let sum = 1816u32
        + 4582
        + 1394
        + 1296
        + 1347
        + 49
        + 166
        + 599
        + 725
        + 1043
        + 330
        + 229
        + 27109
        + 95
        + 1;
    assert_eq!(sum, 40781);
    assert_ne!(27109u32, 40781);
    assert_ne!(1u32, 40781);
    assert_eq!(599u32 + 725, 1324);
    assert_ne!(111u32, 40781);
    assert_eq!(2u32.pow(16), 65536);
    assert!(2u32 < 3);
}

#[test]
fn atlas_spine_axioms_and_node_ids() {
    let root = repo_root();
    let lean_rel = Path::new("fm/lean/CognitiveWarfare/AtlasSpineLinks.lean");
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
    assert_eq!(names.len(), 43);

    let dag_text = fs::read_to_string(root.join("dag/derivation_dag.json")).expect("dag");
    let mut found = Vec::new();
    let marker = "\"code\": \"CW-M08-";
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
        vec![
            "DER-10535",
            "DER-10536",
            "DER-10537",
            "DER-10538",
            "OWE-8021",
            "OWE-8022",
            "OWE-8023",
        ]
    );

    let tmp = std::env::temp_dir().join("cw_atlas_spine_axioms.lean");
    let mut script = String::from("import CognitiveWarfare.AtlasSpineLinks\n");
    for name in &names {
        script.push_str(&format!("#print axioms AtlasSpineLinks.{name}\n"));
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
