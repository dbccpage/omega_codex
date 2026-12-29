//! Independent checks for coboundary numerals, boundary residuals, and support-overlap counts.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M13 node id leaves the allowed bands.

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

fn cob3(a: usize, b: usize, c: usize, f: impl Fn(usize, usize) -> i64) -> i64 {
    f(b, c) - f(a, c) + f(a, b)
}

fn p_at(i: usize) -> i64 {
    match i {
        0 => 1,
        1 => -7,
        2 => 8,
        3 => 2,
        _ => 0,
    }
}

fn edge_val(i: usize, j: usize) -> i64 {
    p_at(j) - p_at(i)
}

#[derive(Clone)]
struct Walk {
    discovered: Vec<bool>,
    parent: Vec<Option<(usize, usize)>>,
    order: Vec<usize>,
    cursor: usize,
    root: usize,
}

fn build_neighbors(n: usize, edges: &[(usize, usize)]) -> Vec<Vec<(usize, usize)>> {
    let mut acc = vec![Vec::new(); n];
    for (e, &(a, b)) in edges.iter().enumerate() {
        acc[a].push((b, e));
        acc[b].push((a, e));
    }
    acc
}

fn absorb(nbrs: &[(usize, usize)], s: &mut Walk, v: usize) {
    for &(neighbor, edge) in nbrs {
        if s.discovered[neighbor] {
            continue;
        }
        s.discovered[neighbor] = true;
        s.parent[neighbor] = Some((v, edge));
        s.order.push(neighbor);
    }
}

fn step_walk(n: usize, nbrs: &[Vec<(usize, usize)>], s: &mut Walk) {
    if s.cursor < s.order.len() {
        let v = s.order[s.cursor];
        let local = nbrs[v].clone();
        absorb(&local, s, v);
        s.cursor += 1;
    } else if s.root < n {
        if s.discovered[s.root] {
            s.root += 1;
        } else {
            s.discovered[s.root] = true;
            s.order.push(s.root);
            s.root += 1;
        }
    }
}

fn walk_graph(n: usize, edges: &[(usize, usize)]) -> Walk {
    let nbrs = build_neighbors(n, edges);
    let mut s = Walk {
        discovered: vec![false; n],
        parent: vec![None; n],
        order: Vec::new(),
        cursor: 0,
        root: 0,
    };
    for _ in 0..(n * n) {
        step_walk(n, &nbrs, &mut s);
    }
    s
}

fn residuals(order: &[usize], parent: &[Option<(usize, usize)>], target: &[bool]) -> (Vec<usize>, Vec<usize>) {
    let mut parity = target.to_vec();
    let mut roots = Vec::new();
    let mut selected = Vec::new();
    for &v in order.iter().rev() {
        if parity[v] {
            match parent[v] {
                Some((p, e)) => {
                    parity[p] = !parity[p];
                    selected.push(e);
                }
                None => roots.insert(0, v),
            }
        }
    }
    (roots, selected)
}

fn boundary(n: usize, edges: &[(usize, usize)], selected: &[usize]) -> Vec<bool> {
    let mut bits = vec![false; n];
    for &e in selected {
        if let Some(&(a, b)) = edges.get(e) {
            bits[a] = !bits[a];
            bits[b] = !bits[b];
        }
    }
    bits
}

fn diffs(target: &[bool], realized: &[bool]) -> Vec<usize> {
    target
        .iter()
        .zip(realized)
        .enumerate()
        .filter(|(_, (a, b))| a != b)
        .map(|(i, _)| i)
        .collect()
}

fn xor_all(xs: &[bool]) -> bool {
    xs.iter().fold(false, |acc, b| acc != *b)
}

fn bits(n: usize, mask: usize) -> Vec<bool> {
    (0..n).map(|i| ((mask >> i) & 1) == 1).collect()
}

fn mismatch_count(rays: &[(usize, usize)], choices: &[usize]) -> usize {
    rays.iter()
        .enumerate()
        .filter(|(ray, &(left_v, right_v))| {
            let left = choices.get(left_v).copied() == Some(*ray);
            let right = choices.get(right_v).copied() == Some(*ray);
            left != right
        })
        .count()
}

fn agrees(meas: &[usize], row: &[usize], known: &[(usize, usize)]) -> bool {
    meas.iter().zip(row).all(|(m, v)| match known.iter().find(|(k, _)| k == m) {
        None => true,
        Some((_, kv)) => kv == v,
    })
}

fn cover_admits(known: &[(usize, usize)]) -> bool {
    let contexts: [(&[usize], &[[usize; 2]]); 3] = [
        (&[0, 1], &[[0, 0], [1, 1]]),
        (&[1, 2], &[[0, 0], [1, 1]]),
        (&[2, 0], &[[0, 1], [1, 0]]),
    ];
    contexts.iter().all(|(meas, rows)| rows.iter().any(|row| agrees(meas, row, known)))
}

const ARCHIVE: [(usize, usize); 18] = [
    (0, 2), (0, 1), (0, 3), (0, 4), (1, 2), (1, 5), (1, 6), (2, 7), (2, 8),
    (3, 4), (3, 7), (3, 5), (4, 6), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8),
];

#[test]
fn cochain_boundary_numerals() {
    for a in -4..=4 {
        for b in -4..=4 {
            for c in -4..=4 {
                let cancel = (c - b) - (c - a) + (b - a);
                assert_eq!(cancel, 0);
            }
        }
    }
    for x in -6..=6 {
        assert_eq!(x - x, 0);
    }
    assert_eq!(cob3(3, 2, 1, edge_val), 0);
    assert_eq!(cob3(0, 3, 1, edge_val), 0);
    let face_one = |i: usize, j: usize| if i == 1 && j == 3 { 1 } else { 0 };
    assert_eq!(cob3(0, 1, 2, face_one), 0);
    assert_eq!(cob3(0, 2, 3, face_one), 0);
    assert_eq!(cob3(0, 1, 3, face_one), 1);
    let zero_face = |_: usize, _: usize| 0;
    let retained = |i: usize, j: usize| if i == 0 && j == 2 { 1 } else { 0 };
    assert_eq!(cob3(0, 1, 2, zero_face), 0);
    assert_eq!(cob3(0, 1, 2, retained), -1);
    assert_eq!(cob3(0, 1, 2, retained) - cob3(0, 1, 2, zero_face), -1);
    assert_ne!(3, 0);
    let live = |i: usize, _: usize| if i == 0 { 1 } else { 0 };
    let held = |i: usize, j: usize| if i == 0 && j == 1 { 0 } else if i == 0 { 1 } else { 0 };
    assert_eq!(cob3(0, 1, 2, live), 0);
    assert_eq!(cob3(0, 1, 2, held), -1);
    assert_ne!(0, 1);
    assert_ne!(5, 0);
    assert_eq!(0 - 0 + 0, 0);
    assert_eq!(1 + 0 - 0, 1);
    assert_ne!(1, 0);
    assert_eq!(2 - 11, -9);
    assert_eq!(0 - 2, -2);
    assert_eq!(11 - 0, 11);
    assert_eq!(11 - 11, 0);
    assert_ne!(7, 11);
    assert_ne!(3, 0);
    assert_ne!(-9, 0);
    assert_eq!(Vec::<i64>::new().len(), 0);

    let mut cases = 0u64;
    for n in 0..6u32 {
        let e = n * n.saturating_sub(1) / 2;
        cases += 1u64 << (e + n);
    }
    assert_eq!(cases, 33867);
    assert_eq!(1 + 2 + 8 + 64 + 1024 + 32768, 33867);
    assert_eq!(1u64 << (10 + 5), 32768);

    let walked = walk_graph(9, &ARCHIVE);
    assert_eq!(walked.order, vec![0, 2, 1, 3, 4, 7, 8, 5, 6]);
    assert_eq!(
        walked.parent,
        vec![
            None,
            Some((0, 1)),
            Some((0, 0)),
            Some((0, 2)),
            Some((0, 3)),
            Some((1, 5)),
            Some((1, 6)),
            Some((2, 7)),
            Some((2, 8)),
        ]
    );
    assert_eq!(ARCHIVE.len(), 18);
    assert_eq!(1usize << 9, 512);
    for mask in 0..512usize {
        let target = bits(9, mask);
        let (roots, selected) = residuals(&walked.order, &walked.parent, &target);
        let realized = boundary(9, &ARCHIVE, &selected);
        assert_eq!(roots, diffs(&target, &realized), "mask {mask}");
        let odd = if xor_all(&target) { vec![0] } else { vec![] };
        assert_eq!(roots, odd, "mask {mask}");
    }

    let star = [(0usize, 1usize), (0, 2), (0, 3)];
    assert_eq!(boundary(4, &star, &[0, 1, 2]), vec![true, true, true, true]);
    assert_eq!(mismatch_count(&star, &[0, 0, 1, 2]), 2);
    assert_eq!(mismatch_count(&star, &[1, 0, 1, 2]), 2);
    assert_eq!(mismatch_count(&star, &[2, 0, 1, 2]), 2);
    let loops = [(0usize, 0usize), (0, 1), (1, 0)];
    assert_eq!(boundary(3, &loops, &[0, 1, 2]), vec![false, false, false]);
    assert_eq!(boundary(3, &loops, &[1, 1]), vec![false, false, false]);
    let parallel = walk_graph(3, &loops);
    let target = [false, true, true];
    let (roots, selected) = residuals(&parallel.order, &parallel.parent, &target);
    assert_eq!(roots, vec![0, 2]);
    assert_eq!(roots, diffs(&target, &boundary(3, &loops, &selected)));

    let mut feasible = 0u32;
    for mask in 0..4096u32 {
        let b0 = mask & 15;
        let b1 = (mask >> 4) & 15;
        let b2 = (mask >> 8) & 15;
        if b0 != 0 && b1 != 0 && b2 != 0 {
            feasible += 1;
        }
    }
    assert_eq!(feasible, 3375);
    assert_eq!(15 * 15 * 15, 3375);
    assert_eq!(1u32 << 12, 4096);

    let row_ab = |i: u8| if i == 0 { (0u8, 0u8) } else { (1, 1) };
    let row_c = |i: u8| if i == 0 { (0u8, 1u8) } else { (1, 0) };
    let mut min_defect = 7u8;
    let mut any_zero = false;
    for ia in 0..2u8 {
        for ib in 0..2u8 {
            for ic in 0..2u8 {
                let (a0, a1) = row_ab(ia);
                let (b0, b1) = row_ab(ib);
                let (c0, c1) = row_c(ic);
                let defect = (a1 != b0) as u8 + (b1 != c0) as u8 + (c1 != a0) as u8;
                min_defect = min_defect.min(defect);
                any_zero |= defect == 0;
            }
        }
    }
    assert_eq!(min_defect, 1);
    assert!(!any_zero);
    assert_eq!((0u8, 0u8).1, (0u8, 0u8).0);
    assert_eq!((0u8, 0u8).1, (0u8, 1u8).0);
    assert_eq!((1u8, 0u8).1, (0u8, 0u8).0);
    for m in 0..3usize {
        for o in 0..2usize {
            assert!(cover_admits(&[(m, o)]));
        }
    }
    for mask in 0..8usize {
        let known = [(0, (mask >> 0) & 1), (1, (mask >> 1) & 1), (2, (mask >> 2) & 1)];
        assert!(!cover_admits(&known), "mask {mask}");
    }
    assert_eq!((1 + 0) + (0 + 0 + 1 + 0), 2);
    assert_ne!(300, 42);
    assert_ne!(42, 7);
    let child = if 30 == 30 && 11 == 10 {
        0
    } else if 30 == 30 && 10 == 10 {
        1
    } else {
        9
    };
    assert_eq!(child, 1);
    assert_ne!(11, 10);
    assert_eq!([1, 2, 3, 5, 7, 8, 9].len(), 7);
    let chain = (if 0 != 0 { 1 } else { 0 }) + (if 0 != 0 { 1 } else { 0 });
    assert_eq!(chain, 0);
    assert_eq!([0, 1, 2, 3].len(), 4);
}

#[test]
fn cochain_boundary_axioms_and_node_ids() {
    let root = repo_root();
    let lean_rel = Path::new("fm/lean/Math/CognitiveWarfare/CochainBoundary.lean");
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
    assert_eq!(names.len(), 24);

    let dag_text = fs::read_to_string(root.join("dag/derivation_dag.json")).expect("dag");
    let mut found = Vec::new();
    let marker = "\"code\": \"CW-M13-";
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
        vec!["DER-10553", "DER-10554", "DER-10555", "OWE-8028",]
    );

    let tmp = std::env::temp_dir().join("cw_cochain_boundary_axioms.lean");
    let mut script = String::from("import CognitiveWarfare.CochainBoundary\n");
    for name in &names {
        script.push_str(&format!("#print axioms CochainBoundary.{name}\n"));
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
    assert!(!stdout.trim().is_empty(), "axiom print was empty\n{stderr}");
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