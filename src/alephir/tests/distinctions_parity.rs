//! Exact finite check of the MUSE-IR-004 distinctions characterization
//! (ported from `atlas/ANA-000-ALEPH/code/aleph_ir_distinctions_check.py`).
//!
//! Exercises `aleph_ir::domain::compress::refine_partition_indexed` and
//! `compress_under_demand` over the full 113,540-system finite exhaustive class:
//! `(|X|=1, |A|=1)`, `(|X|=2, |A|=1..=3)`, `(|X|=3, |A|=2)`, `(|X|=4, |A|=1)`.
//!
//! `AuthorityEffect: None`.

use aleph_ir::domain::compress::{
    compress_under_demand, refine_partition_indexed, CompressInput,
};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

fn nerode_partition(
    n: usize,
    alphabet_size: usize,
    delta: &[usize],
    readout: &[u8],
    probe_mask: usize,
) -> BTreeSet<BTreeSet<usize>> {
    let in_probe = |x: usize| ((probe_mask >> x) & 1) == 1;
    let mut dist = vec![vec![false; n]; n];
    for x in 0..n {
        for y in (x + 1)..n {
            if readout[x] != readout[y] || in_probe(x) != in_probe(y) {
                dist[x][y] = true;
            }
        }
    }

    loop {
        let mut changed = false;
        for x in 0..n {
            for y in (x + 1)..n {
                if dist[x][y] {
                    continue;
                }
                for a in 0..alphabet_size {
                    let u = delta[x * alphabet_size + a];
                    let v = delta[y * alphabet_size + a];
                    if u != v {
                        let (lo, hi) = if u < v { (u, v) } else { (v, u) };
                        if dist[lo][hi] {
                            dist[x][y] = true;
                            changed = true;
                            break;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut parent: Vec<usize> = (0..n).collect();
    fn find(parent: &mut [usize], mut z: usize) -> usize {
        while parent[z] != z {
            parent[z] = parent[parent[z]];
            z = parent[z];
        }
        z
    }
    for (x, row) in dist.iter().enumerate().take(n) {
        for (y, &is_dist) in row.iter().enumerate().take(n).skip(x + 1) {
            if !is_dist {
                let rx = find(&mut parent, x);
                let ry = find(&mut parent, y);
                if rx != ry {
                    parent[rx] = ry;
                }
            }
        }
    }

    let mut groups: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    for x in 0..n {
        let root = find(&mut parent, x);
        groups.entry(root).or_default().insert(x);
    }
    groups.into_values().collect()
}

fn quotient_sound(
    n: usize,
    alphabet_size: usize,
    delta: &[usize],
    readout: &[u8],
    probe_mask: usize,
    part: &BTreeSet<BTreeSet<usize>>,
    max_word: usize,
) -> bool {
    let in_probe = |x: usize| ((probe_mask >> x) & 1) == 1;
    let mut block_of = vec![0usize; n];
    for (i, block) in part.iter().enumerate() {
        for &x in block {
            block_of[x] = i;
        }
    }

    for x in 0..n {
        for y in (x + 1)..n {
            if block_of[x] != block_of[y] {
                continue;
            }
            if readout[x] != readout[y] || in_probe(x) != in_probe(y) {
                return false;
            }
            let mut frontier = vec![(x, y)];
            let mut seen = BTreeSet::new();
            seen.insert((x, y));
            for _step in 0..max_word {
                let mut next = Vec::new();
                for &(u, v) in &frontier {
                    for a in 0..alphabet_size {
                        let un = delta[u * alphabet_size + a];
                        let vn = delta[v * alphabet_size + a];
                        if readout[un] != readout[vn] || in_probe(un) != in_probe(vn) {
                            return false;
                        }
                        if seen.insert((un, vn)) {
                            next.push((un, vn));
                        }
                    }
                }
                if next.is_empty() {
                    break;
                }
                frontier = next;
            }
        }
    }
    true
}

fn check_scope(n: usize, alphabet_size: usize) -> usize {
    let carrier: Vec<Value> = (0..n).map(|x| Value::from(x as u64)).collect();
    let transition_names: Vec<String> = (0..alphabet_size).map(|a| format!("a{a}")).collect();
    let mut delta = vec![0usize; n * alphabet_size];
    let total_delta = n.pow((n * alphabet_size) as u32);
    let mut count = 0usize;

    for d_idx in 0..total_delta {
        let mut tmp = d_idx;
        for slot in delta.iter_mut().rev() {
            *slot = tmp % n;
            tmp /= n;
        }
        let mut transitions = vec![vec![0usize; n]; alphabet_size];
        for x in 0..n {
            for a in 0..alphabet_size {
                transitions[a][x] = delta[x * alphabet_size + a];
            }
        }

        for r_mask in 0..(1usize << n) {
            let readout_bits: Vec<u8> = (0..n).map(|x| ((r_mask >> x) & 1) as u8).collect();
            let readout_vals: Vec<Value> = readout_bits.iter().map(|&b| Value::from(b)).collect();
            for probe_mask in 0..(1usize << n) {
                let probe_vals: Vec<Value> = (0..n)
                    .map(|x| Value::Bool(((probe_mask >> x) & 1) == 1))
                    .collect();

                let ref_res = refine_partition_indexed(
                    &carrier,
                    &[readout_vals.clone(), probe_vals],
                    &transition_names,
                    &transitions,
                    BTreeMap::new(),
                )
                .expect("refine_partition_indexed must succeed on total finite system");

                let b0 = ref_res.initial_partition.len();
                assert!(ref_res.strict_passes <= n.saturating_sub(b0));
                assert_eq!(ref_res.bound, n.saturating_sub(b0));
                assert!(ref_res.stable);

                let m_set: BTreeSet<BTreeSet<usize>> = ref_res
                    .partition
                    .iter()
                    .map(|b| b.iter().copied().collect())
                    .collect();
                let ner_set = nerode_partition(n, alphabet_size, &delta, &readout_bits, probe_mask);
                assert_eq!(
                    m_set, ner_set,
                    "M != N for n={n}, |A|={alphabet_size}, delta={delta:?}"
                );
                assert!(quotient_sound(
                    n,
                    alphabet_size,
                    &delta,
                    &readout_bits,
                    probe_mask,
                    &m_set,
                    n
                ));
                count += 1;
            }
        }
    }
    count
}

#[test]
fn exhaustive_marked_partition_matches_nerode_over_113540_systems() {
    let scopes = [(1, 1), (2, 1), (2, 2), (2, 3), (3, 2), (4, 1)];
    let mut total = 0usize;
    for (n, a) in scopes {
        total += check_scope(n, a);
    }
    assert_eq!(total, 113_540);
}

#[test]
fn compress_under_demand_respects_probe_and_transition_obstructions() {
    // 3-state system where readout merges 0 and 1, probe separates 1, and transition shifts 0 -> 1 -> 2.
    let input = CompressInput {
        carrier: vec![json!("s0"), json!("s1"), json!("s2")],
        report: json!({ "s0": 0, "s1": 0, "s2": 1 }),
        demands: BTreeMap::from([(
            "probe".to_string(),
            json!({ "s0": false, "s1": true, "s2": false }),
        )]),
        transitions: Some(BTreeMap::from([(
            "step".to_string(),
            json!({ "s0": "s1", "s1": "s2", "s2": "s2" }),
        )])),
        allow_repair: true,
        cost_budget: None,
        missing_policy: "reject".to_string(),
    };

    let receipt = compress_under_demand(&input).expect("compress_under_demand succeeds");
    assert_eq!(receipt.authority_effect, "None");
    assert!(!receipt.uniqueness_claimed);
    assert_eq!(receipt.retained_classes, 3);
    assert_eq!(receipt.outcome, "REPAIRED_WITH_RESIDUAL");
}
