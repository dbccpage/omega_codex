//! Replay the four finite readouts against the recovered source records.
use codex_check_common::sha256_hex;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

#[allow(dead_code)]
#[path = "../../../math/finite_probability/pfp_chain_retraction.rs"]
mod retraction;

fn inputs() -> Value {
    serde_json::from_str(include_str!(
        "../../../../../dag/derivations/integration/grade_two_agent_5/finite_inputs.json"
    ))
    .unwrap()
}

#[test]
fn identification_floors_and_histograms() {
    let data = inputs();
    let rows = data["probes"].as_array().unwrap();
    assert_eq!(rows.len(), 38);
    for measure in ["mu1", "mu2"] {
        let mut seen = BTreeSet::new();
        let mut histogram = BTreeMap::new();
        for row in rows.iter().filter(|row| row["measure"] == measure) {
            assert!(seen.insert(row["genesis"].as_str().unwrap().to_owned()));
            let mut costs = Vec::new();
            let mut pairs = BTreeSet::new();
            for probe in row["pairs"].as_array().unwrap() {
                let pair: [u64; 2] = serde_json::from_value(probe["pair"].clone()).unwrap();
                assert!(pair[0] < pair[1] && pairs.insert(pair));
                let cost = probe["items"].as_u64().unwrap();
                costs.push(cost);
                *histogram.entry(cost).or_insert(0) += 1;
            }
            assert_eq!(costs.iter().min(), Some(&1));
        }
        assert_eq!(seen, (0..19).map(|i| format!("g{i:02}")).collect());
        assert_eq!(histogram, BTreeMap::from([(1, 43), (2, 8)]));
    }
}

#[test]
fn four_costs_fail_on_pure_squares() {
    let data = inputs();
    let graph = &data["target7"];
    assert_eq!(
        (&graph["vertices"], &graph["edges"], &graph["pure"]),
        (&Value::from(262), &Value::from(638), &Value::from(146))
    );
    let mut costs = BTreeSet::new();
    for w in graph["witnesses"].as_array().unwrap() {
        assert!(costs.insert(w["cost"].as_str().unwrap()));
        let [[a, b], [c, d], [e, f], [g, h]]: [[u64; 2]; 4] =
            serde_json::from_value(w["vertices"].clone()).unwrap();
        assert_eq!((a, b, f, d), (e, c, g, h));
        assert!(a != b && b != d && e != f && g != h && b != f);
        let [left, next, right, last]: [i64; 4] =
            serde_json::from_value(w["weights"].clone()).unwrap();
        assert_eq!(left + next - right - last, 1);
    }
    assert_eq!(
        costs,
        BTreeSet::from([
            "rule_span",
            "width_at_admission",
            "empty_admission",
            "mention_deficit"
        ])
    );
}

// Reproduce the catalogue's mixed-radix enumeration. The S3 factor uses
// a rotation mod 3 and a reflection bit acting by inversion.
fn product_entry(a: usize, b: usize, factors: &[usize], dihedral: bool) -> u8 {
    let mut offset = 1;
    let mut index = 0;
    for (i, &factor) in factors.iter().rev().enumerate() {
        let mut x = (a / offset) % factor;
        let y = (b / offset) % factor;
        if dihedral && i == 1 && b / 9 == 1 {
            x = (factor - x) % factor;
        }
        index += offset * ((x + y) % factor);
        offset *= factor;
    }
    index as u8
}

#[test]
fn catalog_tables_and_identifiers() {
    let data = inputs();
    let tables = data["tables"].as_array().unwrap();
    assert_eq!(tables.len(), 4);
    for (row, (name, order, printed, small, factors)) in tables.iter().zip([
        ("S3xC3", 18, 4, 3, &[2, 3, 3][..]),
        ("C8xC4", 32, 21, 3, &[8, 4]),
        ("C4xC4xC2", 32, 45, 21, &[4, 4, 2]),
        ("C4^3", 64, 182, 55, &[4, 4, 4]),
    ]) {
        assert_eq!(row["name"], name);
        assert_eq!(row["printed"], serde_json::json!([order, printed]));
        assert_eq!(row["small_group"], serde_json::json!([order, small]));
        let table: Vec<u8> = (0..order)
            .flat_map(|a| (0..order).map(move |b| product_entry(a, b, factors, name == "S3xC3")))
            .collect();
        assert_eq!(row["table_sha256"], sha256_hex(&table));
    }
}

fn wire_failures(tuples: &Value) -> BTreeSet<&'static str> {
    let mut facts: BTreeMap<&str, Vec<Vec<u64>>> = BTreeMap::new();
    for row in tuples.as_array().unwrap() {
        facts
            .entry(row[0].as_str().unwrap())
            .or_default()
            .push(serde_json::from_value(row[1].clone()).unwrap());
    }
    let mut failures = BTreeSet::new();
    let mut owners = BTreeMap::new();
    let mut types = BTreeMap::new();
    for (key, map, label) in [
        ("port_of", &mut owners, "one_owner"),
        ("carries", &mut types, "one_type"),
    ] {
        for r in facts.get(key).into_iter().flatten() {
            if map.insert(r[0], r[1]).is_some_and(|old| old != r[1]) {
                failures.insert(label);
            }
        }
    }
    let ports = |key| {
        facts
            .get(key)
            .into_iter()
            .flatten()
            .map(|r| r[0])
            .collect::<BTreeSet<_>>()
    };
    let sends = ports("sends");
    let receives = ports("receives");
    if !sends.is_disjoint(&receives) {
        failures.insert("one_way_per_port");
    }
    let mut decoded = BTreeSet::new();
    let mut used = BTreeSet::new();
    let mut flows = BTreeSet::new();
    for wire in facts.get("joins").into_iter().flatten() {
        let (a, b) = (wire[1], wire[2]);
        for (p, label) in [(a, "first_end_declared"), (b, "second_end_declared")] {
            if !used.insert(p) {
                decoded.insert("wired_once");
            }
            if !owners.contains_key(&p) {
                failures.insert(label);
            }
        }
        if sends.contains(&a) && sends.contains(&b) {
            failures.insert("not_two_outputs");
        }
        if receives.contains(&a) && receives.contains(&b) {
            failures.insert("not_two_inputs");
        }
        if types.contains_key(&a) && types.get(&a) != types.get(&b) {
            failures.insert("same_type");
        }
        if let (Some(&ca), Some(&cb)) = (owners.get(&a), owners.get(&b)) {
            if sends.contains(&a) != sends.contains(&b) {
                flows.insert(if sends.contains(&a) {
                    (ca, cb)
                } else {
                    (cb, ca)
                });
            }
        }
    }
    if !failures.is_empty() {
        return failures;
    }
    if flows.iter().any(|&(a, b)| !flows.contains(&(b, a))) {
        decoded.insert("both_directions");
    }
    decoded
}

#[test]
fn source_handshakes_and_unwired_ports() {
    let data = inputs();
    let fixtures = data["wires"].as_object().unwrap();
    assert_eq!(fixtures.len(), 8);
    for (id, row) in fixtures {
        let failures = wire_failures(&row["tuples"]);
        let result = if failures.is_empty() {
            "ACCEPT".into()
        } else {
            format!(
                "FAILS:{}",
                failures.into_iter().collect::<Vec<_>>().join(",")
            )
        };
        assert_eq!(row["verdict"], result, "{id}");
    }
    let positive = fixtures["pos"]["tuples"].as_array().unwrap();
    for unused in [4, 7] {
        assert!(positive
            .iter()
            .any(|r| r[0] == "port_of" && r[1][0] == unused));
        assert!(positive
            .iter()
            .filter(|r| r[0] == "joins")
            .all(|r| r[1][1] != unused && r[1][2] != unused));
    }
}

#[test]
fn missing_polarity_and_type_escape_the_source_clauses() {
    let tuples = serde_json::json!([
        ["port_of", [2, 0]],
        ["port_of", [3, 1]],
        ["joins", [4, 2, 3]]
    ]);
    assert!(wire_failures(&tuples).is_empty());
}
