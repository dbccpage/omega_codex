//! The Woland seat-cover proposal classifies each claim once, in the Genesis vocabulary, and
//! a finite cross-check, written apart from the Lean module, agrees with its lemmas.
//! AuthorityEffect: None. The table tests read one Markdown file and prove nothing about the
//! mathematics. The cross-check is exhaustive over three seats on three points only.
use codex_check_common::repo_path;

const PROPOSAL: &str = "dag/derivations/integration/woland_seat_cover_2026-11-16/PROPOSAL.md";
/// 19L57G1@217130a CLAUDE.md:77-82, plus the two non-claim labels the owner asked for.
const STATUSES: [&str; 14] = [
    "metatheory apparatus", "supplied object-language datum", "externally imposed challenge",
    "admitted primitive", "derived definition", "proved theorem", "deterministic computation",
    "countermodel", "optional realization", "conjecture", "open obstruction", "refuted claim",
    "undefined host policy", "absent",
];

fn table_rows(prefix: &str) -> Vec<Vec<String>> {
    let text = std::fs::read_to_string(repo_path(PROPOSAL)).unwrap();
    text.lines()
        .filter(|l| l.starts_with(&format!("| {prefix}")))
        .map(|l| l.trim_matches('|').split('|').map(|c| c.trim().trim_matches('`').to_string()).collect())
        .collect()
}

#[test]
fn every_claim_row_has_exactly_one_known_status() {
    let rows = table_rows("WSC-");
    let ids: Vec<String> = rows.iter().map(|r| r[0].clone()).collect();
    let expected: Vec<String> = (1..=18).map(|n| format!("WSC-{n:02}")).collect();
    assert_eq!(ids, expected);
    let unknown: Vec<(String, String)> = rows.iter()
        .filter(|r| !STATUSES.contains(&r[2].as_str()))
        .map(|r| (r[0].clone(), r[2].clone())).collect();
    assert_eq!(unknown, Vec::<(String, String)>::new());
}

#[test]
fn the_owner_classifications_are_recorded() {
    let status = |id: &str| table_rows("WSC-").into_iter().find(|r| r[0] == id).map(|r| r[2].clone());
    assert_eq!(status("WSC-14").as_deref(), Some("conjecture"));             // Bulgakov's book as a cohomological optimizer
    assert_eq!(status("WSC-15").as_deref(), Some("absent"));                 // "optimizer": no objective, no descent step
    assert_eq!(status("WSC-16").as_deref(), Some("undefined host policy"));  // quorum
    assert_eq!(status("WSC-11").as_deref(), Some("conjecture"));             // the converse stays open
}

#[test]
fn gaps_g1_to_g10_are_named_once() {
    let ids: Vec<String> = table_rows("G").into_iter().map(|r| r[0].clone()).collect();
    assert_eq!(ids, (1..=10).map(|n| format!("G{n}")).collect::<Vec<_>>());
}

#[test]
fn proved_rows_name_lean_theorems_that_exist() {
    let mut proved = Vec::new();
    for row in table_rows("WSC-").into_iter().filter(|r| r[2] == "proved theorem") {
        let (module, theorem) = row[3].rsplit_once('.').unwrap();
        let path = repo_path(&format!("lean4/{}.lean", module.replace('.', "/")));
        let source = std::fs::read_to_string(&path).unwrap();
        assert!(source.contains(&format!("theorem {theorem} ")), "{}: {} not in {}", row[0], theorem, path.display());
        proved.push(row[0].clone());
    }
    assert_eq!(proved, vec!["WSC-04", "WSC-05", "WSC-08", "WSC-09", "WSC-10"]);
}

#[test]
fn the_seat_cover_module_is_a_lean_root_and_carries_no_escape() {
    let lakefile = std::fs::read_to_string(repo_path("lakefile.toml")).unwrap();
    assert!(lakefile.contains("\"WitnessedDifference.SeatCoverGluing\","));
    let source = std::fs::read_to_string(repo_path("fm/lean/WitnessedDifference/SeatCoverGluing.lean")).unwrap();
    let banned: Vec<&str> = ["sorry", "admit", "axiom", "unsafe", "partial", "native_decide"]
        .into_iter()
        .filter(|w| source.split(|c: char| !(c.is_alphanumeric() || c == '_')).any(|t| t == *w))
        .collect();
    assert_eq!(banned, Vec::<&str>::new());
}

// ---------------------------------------------------------------------------------------
// Finite cross-check. Three seats, three points. `mem` and `sigma` are 9-bit tables,
// bit `3 * s + x`. Written from the definitions in the proposal, not from the Lean proofs.

const N: usize = 3;

fn bit(mask: u32, s: usize, x: usize) -> bool {
    mask >> (N * s + x) & 1 == 1
}

/// Brute force: some seat flips `g` and global section `lam` explain every seat answer.
fn glues(mem: u32, sigma: u32) -> bool {
    (0..1u32 << N).any(|g| {
        (0..1u32 << N).any(|lam| {
            (0..N).all(|s| {
                (0..N).all(|x| !bit(mem, s, x) || ((lam >> x & 1 == 1) == (bit(sigma, s, x) ^ (g >> s & 1 == 1))))
            })
        })
    })
}

/// Nerve edges `(s, t, c)` with `c` the constant overlap difference, or `None` when some
/// overlap conflicts.
fn nerve(mem: u32, sigma: u32) -> Option<Vec<(usize, usize, bool)>> {
    let mut edges = Vec::new();
    for s in 0..N {
        for t in s + 1..N {
            let diffs: Vec<bool> = (0..N)
                .filter(|&x| bit(mem, s, x) && bit(mem, t, x))
                .map(|x| bit(sigma, s, x) ^ bit(sigma, t, x))
                .collect();
            if diffs.is_empty() {
                continue;
            }
            if diffs.iter().any(|&d| d != diffs[0]) {
                return None;
            }
            edges.push((s, t, diffs[0]));
        }
    }
    Some(edges)
}

/// An even subgraph of the nerve (every seat of even degree) with odd pairing against `c`.
fn has_nerve_separator(edges: &[(usize, usize, bool)]) -> bool {
    (1..1u32 << edges.len()).any(|z| {
        let mut degree = [0u32; N];
        let mut pairing = false;
        for (i, &(s, t, c)) in edges.iter().enumerate() {
            if z >> i & 1 == 1 {
                degree[s] += 1;
                degree[t] += 1;
                pairing ^= c;
            }
        }
        pairing && degree.iter().all(|d| d % 2 == 0)
    })
}

#[test]
fn gauge_glue_is_no_conflict_and_no_nerve_separator_on_every_three_seat_cover() {
    let (mut glued, mut conflicting, mut separated) = (0u32, 0u32, 0u32);
    for mem in 0..1u32 << (N * N) {
        for sigma in 0..1u32 << (N * N) {
            let predicted = match nerve(mem, sigma) {
                None => {
                    conflicting += 1;
                    false
                }
                Some(edges) => {
                    let sep = has_nerve_separator(&edges);
                    if sep {
                        separated += 1;
                    }
                    !sep
                }
            };
            let actual = glues(mem, sigma);
            if actual {
                glued += 1;
            }
            assert_eq!(actual, predicted, "mem {mem:09b} sigma {sigma:09b}");
        }
    }
    assert_eq!(glued + conflicting + separated, 1 << 18);
    assert!(glued != 0 && conflicting != 0 && separated != 0, "{glued} {conflicting} {separated}");
}

/// Instance edges on the three points: the path `0 - 1 - 2` and the triangle.
const INSTANCES: [&[(usize, usize)]; 2] = [&[(0, 1), (1, 2)], &[(0, 1), (1, 2), (0, 2)]];

fn coboundary(edges: &[(usize, usize)], a: u32) -> bool {
    (0..1u32 << N).any(|lam| {
        edges.iter().enumerate().all(|(e, &(u, v))| ((lam >> u & 1) ^ (lam >> v & 1)) == (a >> e & 1))
    })
}

fn covered(edges: &[(usize, usize)], mem: u32) -> bool {
    edges.iter().all(|&(u, v)| (0..N).any(|s| bit(mem, s, u) && bit(mem, s, v)))
}

fn locally_valid(edges: &[(usize, usize)], mem: u32, sigma: u32, a: u32) -> bool {
    (0..N).all(|s| {
        edges.iter().enumerate().all(|(e, &(u, v))| {
            !(bit(mem, s, u) && bit(mem, s, v)) || ((bit(sigma, s, u) ^ bit(sigma, s, v)) == (a >> e & 1 == 1))
        })
    })
}

/// Seat `s`'s context induces a connected subgraph of the instance (empty counts as connected).
fn context_connected(edges: &[(usize, usize)], mem: u32, s: usize) -> bool {
    let points: Vec<usize> = (0..N).filter(|&x| bit(mem, s, x)).collect();
    let Some(&first) = points.first() else { return true };
    let mut reached = vec![first];
    loop {
        let before = reached.len();
        for &(u, v) in edges {
            if bit(mem, s, u) && bit(mem, s, v) {
                if reached.contains(&u) && !reached.contains(&v) {
                    reached.push(v);
                }
                if reached.contains(&v) && !reached.contains(&u) {
                    reached.push(u);
                }
            }
        }
        if reached.len() == before {
            return reached.len() == points.len();
        }
    }
}

fn glue_table() -> Vec<bool> {
    (0..1u32 << (2 * N * N)).map(|i| glues(i >> (N * N), i & ((1 << (N * N)) - 1))).collect()
}

#[test]
fn transfer_holds_in_one_direction_and_the_converse_needs_connected_contexts() {
    let table = glue_table();
    let (mut transfer_cases, mut converse_failures, mut connected_cases) = (0u32, 0u32, 0u32);
    for edges in INSTANCES {
        for a in 0..1u32 << edges.len() {
            let exact = coboundary(edges, a);
            for mem in 0..1u32 << (N * N) {
                if !covered(edges, mem) {
                    continue;
                }
                let connected = (0..N).all(|s| context_connected(edges, mem, s));
                for sigma in 0..1u32 << (N * N) {
                    if !locally_valid(edges, mem, sigma, a) {
                        continue;
                    }
                    let glue = table[((mem << (N * N)) | sigma) as usize];
                    // L3: a glue of covering, locally valid seats is a coboundary of the instance.
                    if glue {
                        transfer_cases += 1;
                        assert!(exact, "transfer fails: mem {mem:09b} sigma {sigma:09b} a {a:b}");
                    }
                    // WSC-11, finite check at this bound only: connected contexts and a
                    // coboundary instance give a glue.
                    if exact && connected {
                        connected_cases += 1;
                        assert!(glue, "converse fails with connected contexts: mem {mem:09b} sigma {sigma:09b} a {a:b}");
                    }
                    if exact && !glue {
                        converse_failures += 1;
                        assert!(!connected);
                    }
                }
            }
        }
    }
    assert!(transfer_cases != 0 && connected_cases != 0 && converse_failures != 0);
    // The Lean countermodel `seat_no_glue_is_not_instance_obstruction`: seats {0,1}, {1,2},
    // {0,2} on the path with signs 0; seat 2 answers 1 at point 2.
    let mem = (1 << 0) | (1 << 1) | (1 << 4) | (1 << 5) | (1 << 6) | (1 << 8);
    let sigma = 1 << 8;
    let path = INSTANCES[0];
    assert!(covered(path, mem) && locally_valid(path, mem, sigma, 0) && coboundary(path, 0));
    assert!(!glues(mem, sigma));
    assert!(!context_connected(path, mem, 2));
}
