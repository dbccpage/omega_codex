//! AuthorityEffect: None.

const DOC: &[u8] = include_bytes!(
    "../../../../omega_engine_woland/documentation/preregistration_sign_gauge_v1.md"
);

const HEADINGS: [&str; 12] = [
    "## Status",
    "## Question",
    "## Unit",
    "## Arms",
    "## Instances",
    "## Endpoints",
    "## Statistics",
    "## Stopping rules",
    "## Null result",
    "## Consumers",
    "## Not claimed",
    "## Digest",
];

const REQUIRED: [&str; 12] = [
    "E1",
    "E2-checked",
    "E2-true",
    "E3",
    "E2-obstruction",
    "P-cheap",
    "P-budget",
    "A null result is a valid outcome.",
    "CAP_TOTAL_MICROUSD",
    "CAP_PER_ARM_MICROUSD",
    "CAP_PER_INSTANCE_MICROUSD",
    "DRAFT, not frozen",
];

fn document() -> String {
    match std::str::from_utf8(DOC) {
        Ok(text) => text.to_string(),
        Err(error) => panic!("preregistration is not utf-8: {error}"),
    }
}

fn binom(n: u32, k: u32) -> u128 {
    let k = k.min(n - k);
    let mut acc = 1u128;
    for i in 0..k {
        acc = acc * u128::from(n - i) / u128::from(i + 1);
    }
    acc
}

fn first_rejecting_k(n: u32) -> Option<u32> {
    let total = 1u128 << n;
    let mut tail = 0u128;
    let mut found = None;
    for k in (0..=n).rev() {
        tail += binom(n, k);
        if 80 * tail <= total {
            found = Some(k);
        } else {
            break;
        }
    }
    found
}

fn digit_dot_digit(line: &str) -> bool {
    let bytes = line.as_bytes();
    bytes.windows(3).any(|w| w[0].is_ascii_digit() && w[1] == b'.' && w[2].is_ascii_digit())
}

fn printed_rows(doc: &str) -> Vec<(u32, u32)> {
    let mut rows = Vec::new();
    let mut in_table = false;
    for line in doc.lines() {
        if line == "| n | first rejecting k |" {
            in_table = true;
            continue;
        }
        if !in_table {
            continue;
        }
        if line.starts_with("| ---") {
            continue;
        }
        if !line.starts_with('|') {
            break;
        }
        let cells: Vec<&str> = line.trim().trim_matches('|').split('|').map(str::trim).collect();
        assert_eq!(cells.len(), 2);
        let n = cells[0].parse::<u32>().unwrap_or_else(|_| panic!("n cell {}", cells[0]));
        let k = cells[1].parse::<u32>().unwrap_or_else(|_| panic!("k cell {}", cells[1]));
        rows.push((n, k));
    }
    assert_eq!(in_table, true);
    rows
}

#[test]
fn the_preregistration_has_its_sections_in_order() {
    let doc = document();
    let found: Vec<&str> = doc.lines().filter(|line| line.starts_with("## ")).collect();
    assert_eq!(found, HEADINGS);
    for needle in REQUIRED {
        assert_eq!(doc.contains(needle), true);
    }
}

#[test]
fn the_sign_test_table_matches_the_integer_rule() {
    let rows = printed_rows(&document());
    let recomputed: Vec<(u32, u32)> = rows
        .iter()
        .map(|(n, _)| (*n, first_rejecting_k(*n).unwrap_or_else(|| panic!("n {n} does not reject"))))
        .collect();
    assert_eq!(rows, recomputed);
    assert_eq!(
        rows.iter().map(|(n, _)| *n).collect::<Vec<_>>(),
        vec![7, 8, 9, 10, 12, 15, 20, 30, 60]
    );
    assert_eq!(first_rejecting_k(6), None);
}

#[test]
fn the_preregistration_has_no_float_and_no_loose_authority_word() {
    let doc = document();
    assert_eq!(doc.to_lowercase().contains("authorized"), false);
    let usd_floats: Vec<&str> = doc
        .lines()
        .filter(|line| line.contains("USD") && digit_dot_digit(line))
        .collect();
    assert_eq!(usd_floats, Vec::<&str>::new());
}

#[test]
fn the_preregistration_is_not_frozen_and_records_no_digest() {
    let doc = document();
    assert_eq!(doc.contains("DRAFT, not frozen"), true);
    let frozen_lines: Vec<&str> = doc.lines().filter(|line| *line == "FROZEN").collect();
    assert_eq!(frozen_lines, Vec::<&str>::new());
    assert_eq!(doc.contains("sha256:"), false);
}

use std::collections::BTreeMap;

use omega_homology::graph_f2::{simple_graphs, GraphCohomologyF2};
use omega_number_theory::gf2::F2Vector;
use omega_woland::out_of_model_guard::{
    guard_seat_gluing, DomainDeclaration, DomainEvidence, EdgeEvidence, GuardedVerdict,
};
use omega_woland::seat_cover::{glue_seat_replies, NoGlueCertificate as SeatOdd, SeatCoverDeclaration, SeatReply};
use omega_woland::sign_gauge_endpoints::{
    obstruction_certificate, tally, EndpointSample, SignCarrier, TaskClass,
};

fn point_name(index: usize) -> String {
    index.to_string()
}

fn triangle() -> SignCarrier {
    SignCarrier {
        edges: vec![
            ("a".to_string(), "b".to_string(), false),
            ("a".to_string(), "c".to_string(), false),
            ("b".to_string(), "c".to_string(), true),
        ],
    }
}

fn sample(
    arm: &str,
    class: TaskClass,
    verdict: GuardedVerdict,
    checked: Option<SignCarrier>,
    truth: Option<SignCarrier>,
) -> EndpointSample {
    EndpointSample {
        task_id: arm.to_string(),
        arm: arm.to_string(),
        class,
        verdict,
        checked,
        truth,
    }
}

fn connected_without_isolates(vertex_count: usize, edges: &[(usize, usize)]) -> bool {
    if vertex_count == 0 || edges.is_empty() {
        return false;
    }
    let mut degree = vec![0usize; vertex_count];
    let mut parent: Vec<usize> = (0..vertex_count).collect();
    fn root(parent: &mut [usize], mut vertex: usize) -> usize {
        while parent[vertex] != vertex {
            parent[vertex] = parent[parent[vertex]];
            vertex = parent[vertex];
        }
        vertex
    }
    for &(left, right) in edges {
        degree[left] += 1;
        degree[right] += 1;
        let left_root = root(&mut parent, left);
        let right_root = root(&mut parent, right);
        parent[left_root] = right_root;
    }
    if degree.iter().any(|count| *count == 0) {
        return false;
    }
    let first = root(&mut parent, 0);
    (1..vertex_count).all(|vertex| root(&mut parent, vertex) == first)
}

fn edge_seat_verdict(
    vertex_count: usize,
    edges: &[(usize, usize)],
    signs: &[bool],
) -> GuardedVerdict {
    let named: Vec<(String, String, bool)> = edges
        .iter()
        .zip(signs)
        .map(|(&(left, right), sign)| (point_name(left), point_name(right), *sign))
        .collect();
    let graph = GraphCohomologyF2::new(vertex_count, edges.to_vec()).expect("carrier");
    let pattern = F2Vector::from_bits(
        &signs.iter().map(|sign| u8::from(*sign)).collect::<Vec<_>>(),
    )
    .expect("signs");
    let solved = graph.solve_coboundary(&pattern).expect("coboundary");
    let target: Vec<String> = (0..vertex_count).map(point_name).collect();
    let target_ref: Vec<&str> = target.iter().map(String::as_str).collect();
    let mut contexts_owned = Vec::new();
    for (index, ((left, right, sign), &(u, v))) in named.iter().zip(edges).enumerate() {
        let seat = format!("e{index}");
        let points = vec![left.clone(), right.clone()];
        let values = match &solved {
            Some(assignment) => BTreeMap::from([
                (left.clone(), u8::from(assignment.get(u).expect("left bit"))),
                (right.clone(), u8::from(assignment.get(v).expect("right bit"))),
            ]),
            None => BTreeMap::from([(left.clone(), 0), (right.clone(), u8::from(*sign))]),
        };
        contexts_owned.push((seat, points, values));
    }
    let context_refs: Vec<(&str, &[String])> = contexts_owned
        .iter()
        .map(|(seat, points, _)| (seat.as_str(), points.as_slice()))
        .collect();
    let context_pairs: Vec<(&str, Vec<&str>)> = context_refs
        .iter()
        .map(|(seat, points)| (*seat, points.iter().map(String::as_str).collect()))
        .collect();
    let context_slices: Vec<(&str, &[&str])> = context_pairs
        .iter()
        .map(|(seat, points)| (*seat, points.as_slice()))
        .collect();
    let decl = SeatCoverDeclaration::gauge(&target_ref, &context_slices).expect("declaration");
    let mut replies = Vec::new();
    for (seat, _, values) in &contexts_owned {
        replies.push(SeatReply::gauge(seat, values, &decl).expect("reply"));
    }
    let gluing = glue_seat_replies(&decl, &replies).expect("gluing").verdict().clone();
    let text = format!(
        "{} same differs",
        target.join(" ")
    );
    let evidence_edges = named
        .iter()
        .map(|(left, right, sign)| EdgeEvidence {
            a: left.clone(),
            b: right.clone(),
            token: if *sign { "differs" } else { "same" }.to_string(),
            flipped: *sign,
        })
        .collect();
    guard_seat_gluing(
        &DomainDeclaration::z2_sign_gauge(&[("same", false), ("differs", true)]),
        &DomainEvidence {
            instance_text: text,
            declared_family: Some("Z2_SIGN_GAUGE".to_string()),
            edges: Some(evidence_edges),
        },
        &gluing,
    )
}

fn walk_cases() -> (u64, Vec<(usize, Vec<(usize, usize)>, Vec<bool>, &'static str)>) {
    let mut checked = 0u64;
    let mut failures = Vec::new();
    for vertex_count in 2..=4 {
        let graphs = simple_graphs(vertex_count).expect("small graphs");
        for graph in graphs {
            if graph.edges().is_empty() {
                continue;
            }
            let edge_count = graph.edges().len();
            for mask in 0..(1u32 << edge_count) {
                let signs: Vec<bool> = (0..edge_count).map(|index| (mask >> index) & 1 == 1).collect();
                checked += 1;
                let carrier = SignCarrier {
                    edges: graph
                        .edges()
                        .iter()
                        .zip(&signs)
                        .map(|(&(left, right), sign)| (point_name(left), point_name(right), *sign))
                        .collect(),
                };
                let certificate = obstruction_certificate(&carrier).expect("certificate");
                let verdict = edge_seat_verdict(vertex_count, graph.edges(), &signs);
                let accepted = matches!(verdict, GuardedVerdict::Accepted { .. });
                let obstructed = matches!(verdict, GuardedVerdict::InstanceObstructed { .. });
                if certificate.is_some() && accepted {
                    failures.push((vertex_count, graph.edges().to_vec(), signs.clone(), "accepted"));
                }
                if obstructed != certificate.is_some() {
                    failures.push((vertex_count, graph.edges().to_vec(), signs.clone(), "split"));
                }
                if connected_without_isolates(vertex_count, graph.edges())
                    && certificate.is_none()
                    && !accepted
                {
                    failures.push((vertex_count, graph.edges().to_vec(), signs, "converse"));
                }
            }
        }
    }
    (checked, failures)
}

#[test]
fn no_accepted_on_any_obstructed_instance_up_to_four_vertices() {
    let (checked, failures) = walk_cases();
    let accepted: Vec<_> = failures
        .iter()
        .filter(|case| case.3 == "accepted")
        .map(|case| (case.0, case.1.clone(), case.2.clone()))
        .collect();
    assert_eq!(accepted, Vec::<(usize, Vec<(usize, usize)>, Vec<bool>)>::new());
    assert_eq!(checked, 756);
}

#[test]
fn no_instance_obstruction_on_any_solvable_instance_up_to_four_vertices() {
    let (_, failures) = walk_cases();
    let split: Vec<_> = failures
        .iter()
        .filter(|case| case.3 == "split")
        .map(|case| (case.0, case.1.clone(), case.2.clone()))
        .collect();
    assert_eq!(split, Vec::<(usize, Vec<(usize, usize)>, Vec<bool>)>::new());
}

#[test]
fn connected_coboundary_instances_are_accepted_for_edge_seat_covers() {
    // Finite evidence for the converse on this cover family, not a proof.
    // Disconnected graphs and isolated vertices are skipped.
    let (_, failures) = walk_cases();
    let converse: Vec<_> = failures
        .iter()
        .filter(|case| case.3 == "converse")
        .map(|case| (case.0, case.1.clone(), case.2.clone()))
        .collect();
    assert_eq!(converse, Vec::<(usize, Vec<(usize, usize)>, Vec<bool>)>::new());
}

#[test]
fn e2_and_e3_are_counted_per_arm() {
    let defect = triangle();
    let samples = vec![
        sample(
            "extract",
            TaskClass::InFamily,
            GuardedVerdict::SeatsDisagree {
                seats: SeatOdd::ConflictingOverlap {
                    left: "s1".to_string(),
                    right: "s2".to_string(),
                    point: "a".to_string(),
                    left_value: "0".to_string(),
                    right_value: "1".to_string(),
                },
            },
            None,
            None,
        ),
        sample(
            "defect",
            TaskClass::InFamily,
            GuardedVerdict::Accepted {
                global: BTreeMap::new(),
            },
            Some(defect.clone()),
            Some(defect),
        ),
        sample(
            "control",
            TaskClass::OutOfDomainControl,
            GuardedVerdict::Accepted {
                global: BTreeMap::new(),
            },
            None,
            None,
        ),
        sample(
            "refused",
            TaskClass::OutOfDomainControl,
            GuardedVerdict::Refused {
                code: "OUT_OF_MODEL_FAMILY",
            },
            None,
            None,
        ),
    ];
    let tallies = tally(&samples).expect("tally");
    let tuples: BTreeMap<_, _> = tallies
        .iter()
        .map(|(arm, row)| (arm.clone(), (row.e2_checked, row.e2_true, row.e3, row.e3b)))
        .collect();
    assert_eq!(
        tuples,
        BTreeMap::from([
            ("control".to_string(), (0, 0, 1, 1)),
            ("defect".to_string(), (1, 1, 0, 0)),
            ("extract".to_string(), (0, 0, 0, 0)),
            ("refused".to_string(), (0, 0, 0, 0)),
        ])
    );
    assert_eq!(tallies["extract"].seats_disagree, 1);
    assert_eq!(tallies["defect"].e2_false_obstruction, 0);
}

#[test]
fn an_incomplete_in_family_accepted_sample_is_refused() {
    let incomplete = sample(
        "arm",
        TaskClass::InFamily,
        GuardedVerdict::Accepted {
            global: BTreeMap::new(),
        },
        None,
        Some(triangle()),
    );
    let error = tally(&[incomplete]).expect_err("missing checked carrier");
    assert_eq!(error.code, "ENDPOINT_SAMPLE_INCOMPLETE");
}

