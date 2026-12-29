//! Finite computation: telling vertices apart by marked neighbourhoods, against symmetries.
//!
//! What is computed (exact integers and fractions throughout, no floating point).
//!  1. Every graph on n = 1..6 vertices, one representative per relabelling class. For each:
//!     connected or not; whether its only symmetry is the identity (backtracking search for
//!     an adjacency-keeping bijection moving some vertex); whether every two distinct
//!     vertices are told apart at some number of steps m <= n (search for a marked
//!     isomorphism between the induced m-step neighbourhoods, as
//!     fm/lean/Math/WitnessedDifference/LeibnizianGraph.lean defines it). Counts of each, and the
//!     number of graphs where "told apart" and "no symmetry" disagree.
//!  2. For each connected graph with every pair told apart: the relative indifference K_ij
//!     (first m with no marked isomorphism), the absolute indifference R_i = max_j K_ij,
//!     and V' = sum_i 1 / R_i as a fraction. Checked: V' <= n. Reported: the largest V'.
//!  3. Two step-by-step readings of a vertex compared with "told apart": reading A
//!     (neighbour counts, the coarsest equitable partition) and reading B (sizes of the
//!     sets reached by exactly k steps, k = 0..2n).
//!  4. Regression on the path 0 - 1 - 2: the total reading refuses an absolute
//!     indifference to both ends; the partial reading gives each end the value 1.
//!  5. A 12-vertex graph with 3 neighbours at every vertex (`TWELVE`): 18 edges, connected,
//!     identity the only symmetry, every pair told apart; parts under readings A and B.
//!
//! The one minimum (K_ij). Task: tell vertex i from vertex j. Comparison class: all maps
//! between the induced m-step neighbourhoods that send i to j, are one-to-one and onto,
//! and keep adjacency. Cost measure: the least m at which no such map exists.
//!
//! Negative cases, each must be refused: "every connected graph on 6 vertices has every
//! pair told apart"; "an end of the path 0 - 1 - 2 has an absolute indifference";
//! "reading A separates the vertices of the 12-vertex graph"; "V' exceeds n for some
//! graph". Whether some connected graph on 2..5 vertices has every pair told apart is
//! reported as found or not found.
//!
//! Source: new code for the slice "Leibnizian graph"; definitions follow a paraphrase of
//! Barbour and Smolin, arXiv:hep-th/9203041 v1, Section 4. Ported from
//! scripts/check_leibnizian_graph.py.
//!
//! Bound: n <= 6 for the exhaustive part; one graph at n = 12; m <= n.
//! A pass shows only the counts printed, at these bounds.

use crate::pyjson::{obj, Style, J};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet, HashSet};

pub type Adj = Vec<Vec<bool>>;

pub fn adjacency(n: usize, edges: &[(usize, usize)]) -> Adj {
    let mut adj = vec![vec![false; n]; n];
    for &(a, b) in edges {
        adj[a][b] = true;
        adj[b][a] = true;
    }
    adj
}

/// Vertices within m steps of i, as a bitmask.
pub fn ball(adj: &Adj, i: usize, m: usize) -> u32 {
    let n = adj.len();
    let mut seen: u32 = 1 << i;
    for _ in 0..m {
        let mut next = seen;
        for u in 0..n {
            if seen >> u & 1 == 1 {
                for v in 0..n {
                    if adj[u][v] {
                        next |= 1 << v;
                    }
                }
            }
        }
        seen = next;
    }
    seen
}

fn members(mask: u32) -> Vec<usize> {
    (0..32).filter(|v| mask >> v & 1 == 1).collect()
}

/// Is there a one-to-one onto map src -> dst sending i to j and keeping adjacency?
pub fn marked_iso(adj: &Adj, src: u32, dst: u32, i: usize, j: usize) -> bool {
    if src.count_ones() != dst.count_ones() {
        return false;
    }
    let mut order = vec![i];
    order.extend(members(src & !(1 << i)));
    let mut image = vec![usize::MAX; adj.len()];

    fn extend(adj: &Adj, order: &[usize], image: &mut Vec<usize>, dst: u32, j: usize, k: usize, used: u32) -> bool {
        if k == order.len() {
            return true;
        }
        let v = order[k];
        let candidates = if k == 0 { vec![j] } else { members(dst & !used) };
        for w in candidates {
            if order[..k].iter().all(|&u| adj[v][u] == adj[w][image[u]]) {
                image[v] = w;
                if extend(adj, order, image, dst, j, k + 1, used | 1 << w) {
                    return true;
                }
            }
        }
        false
    }

    extend(adj, &order, &mut image, dst, j, 0, 0)
}

pub fn has_symmetry_moving(adj: &Adj, i: usize, j: usize) -> bool {
    let whole = (1u32 << adj.len()) - 1;
    marked_iso(adj, whole, whole, i, j)
}

pub fn asymmetric(adj: &Adj) -> bool {
    let n = adj.len();
    !(0..n).any(|i| (0..n).any(|j| i != j && has_symmetry_moving(adj, i, j)))
}

/// First m <= n with no marked isomorphism of the m-step neighbourhoods, else None.
pub fn relative_indifference(adj: &Adj, i: usize, j: usize) -> Option<usize> {
    (0..=adj.len()).find(|&m| !marked_iso(adj, ball(adj, i, m), ball(adj, j, m), i, j))
}

pub fn connected(adj: &Adj) -> bool {
    adj.is_empty() || ball(adj, 0, adj.len()).count_ones() as usize == adj.len()
}

/// Number of parts of the coarsest partition in which two vertices of one part have the
/// same number of neighbours in every part.
pub fn parts_reading_a(adj: &Adj) -> usize {
    let n = adj.len();
    let mut colour = vec![0usize; n];
    loop {
        let keys: Vec<(usize, Vec<usize>)> = (0..n)
            .map(|v| {
                let mut ns: Vec<usize> = (0..n).filter(|&u| adj[v][u]).map(|u| colour[u]).collect();
                ns.sort();
                (colour[v], ns)
            })
            .collect();
        let distinct: BTreeSet<&(usize, Vec<usize>)> = keys.iter().collect();
        let index: BTreeMap<&(usize, Vec<usize>), usize> = distinct.into_iter().enumerate().map(|(c, k)| (k, c)).collect();
        let new: Vec<usize> = keys.iter().map(|k| index[k]).collect();
        let count = |c: &Vec<usize>| c.iter().collect::<BTreeSet<_>>().len();
        if count(&new) == count(&colour) {
            return count(&new);
        }
        colour = new;
    }
}

/// Number of distinct sequences of sizes of the sets reached by exactly k steps, k = 0..2n.
pub fn parts_reading_b(adj: &Adj) -> usize {
    let n = adj.len();
    let mut profiles = BTreeSet::new();
    for v in 0..n {
        let mut current: u32 = 1 << v;
        let mut sizes = Vec::new();
        for _ in 0..(2 * n + 1) {
            sizes.push(current.count_ones());
            let mut next = 0u32;
            for u in 0..n {
                if current >> u & 1 == 1 {
                    for w in 0..n {
                        if adj[u][w] {
                            next |= 1 << w;
                        }
                    }
                }
            }
            current = next;
        }
        profiles.insert(sizes);
    }
    profiles.len()
}

fn permutations(n: usize) -> Vec<Vec<usize>> {
    fn go(n: usize, cur: &mut Vec<usize>, used: &mut Vec<bool>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == n {
            out.push(cur.clone());
            return;
        }
        for v in 0..n {
            if !used[v] {
                used[v] = true;
                cur.push(v);
                go(n, cur, used, out);
                cur.pop();
                used[v] = false;
            }
        }
    }
    let mut out = Vec::new();
    go(n, &mut Vec::new(), &mut vec![false; n], &mut out);
    out
}

/// One edge list per relabelling class of graphs on n vertices (the least edge mask of
/// each class, in increasing mask order).
pub fn class_representatives(n: usize) -> Vec<Vec<(usize, usize)>> {
    let mut pairs = Vec::new();
    for a in 0..n {
        for b in (a + 1)..n {
            pairs.push((a, b));
        }
    }
    let mut position = vec![vec![0usize; n]; n];
    for (k, &(a, b)) in pairs.iter().enumerate() {
        position[a][b] = k;
        position[b][a] = k;
    }
    let perms = permutations(n);
    let mut seen: HashSet<u32> = HashSet::new();
    let mut reps = Vec::new();
    for mask in 0u32..(1u32 << pairs.len()) {
        if seen.contains(&mask) {
            continue;
        }
        let edges: Vec<(usize, usize)> = (0..pairs.len()).filter(|k| mask >> k & 1 == 1).map(|k| pairs[k]).collect();
        for p in &perms {
            let mut image = 0u32;
            for &(a, b) in &edges {
                image |= 1 << position[p[a]][p[b]];
            }
            seen.insert(image);
        }
        reps.push(edges);
    }
    reps
}

pub const TWELVE: [(usize, usize); 18] = [
    (0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10),
    (10, 11), (11, 0), (0, 7), (1, 11), (2, 10), (3, 5), (4, 9), (6, 8),
];

/// Table of relative indifferences, keyed by ordered pair (i, j), i != j.
pub type KTable = BTreeMap<(usize, usize), Option<usize>>;

pub fn k_table(adj: &Adj) -> KTable {
    let n = adj.len();
    let mut k = KTable::new();
    for i in 0..n {
        for j in 0..n {
            if i != j {
                k.insert((i, j), relative_indifference(adj, i, j));
            }
        }
    }
    k
}

/// R_i from the table of relative indifferences, or None. With `total` every other vertex
/// must have a relative indifference with i; without it the largest of those that exist
/// is taken.
pub fn absolute_indifference(k: &KTable, n: usize, i: usize, total: bool) -> Option<usize> {
    let values: Vec<Option<usize>> = (0..n).filter(|&j| j != i).map(|j| k[&(i, j)]).collect();
    if total && values.iter().any(|v| v.is_none()) {
        return None;
    }
    values.into_iter().flatten().max()
}

#[derive(Clone, Debug, PartialEq)]
pub struct Path3 {
    pub relative_indifferences: BTreeMap<String, Option<usize>>,
    pub total_reading: Vec<Option<usize>>,
    pub partial_reading: Vec<Option<usize>>,
    pub ok: bool,
}

pub fn path3_regression() -> Path3 {
    let n = 3;
    let adj = adjacency(3, &[(0, 1), (1, 2)]);
    let k = k_table(&adj);
    let rel: BTreeMap<String, Option<usize>> = k.iter().map(|(&(i, j), &v)| (format!("{i}{j}"), v)).collect();
    let total: Vec<_> = (0..n).map(|i| absolute_indifference(&k, n, i, true)).collect();
    let partial: Vec<_> = (0..n).map(|i| absolute_indifference(&k, n, i, false)).collect();
    let expected: BTreeMap<String, Option<usize>> = [("01", Some(1)), ("02", None), ("10", Some(1)), ("12", Some(1)), ("20", None), ("21", Some(1))]
        .into_iter()
        .map(|(a, b)| (a.to_string(), b))
        .collect();
    let ok = rel == expected && total[0].is_none() && total[2].is_none() && partial == vec![Some(1), Some(1), Some(1)];
    Path3 { relative_indifferences: rel, total_reading: total, partial_reading: partial, ok }
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Row {
    pub classes: u64,
    pub connected: u64,
    pub connected_asymmetric: u64,
    pub connected_told_apart: u64,
    pub connected_disagreements: u64,
    pub all_disagreements: u64,
    pub reading_a_separates_all: u64,
    pub reading_b_separates_all: u64,
    pub reading_separates_but_symmetric: u64,
    pub told_apart_but_reading_a_does_not_separate: u64,
    pub told_apart_but_reading_b_does_not_separate: u64,
    pub largest_variety: Option<String>,
    pub graphs_at_largest_variety: u64,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Twelve {
    pub edges: usize,
    pub neighbours_each: Vec<usize>,
    pub connected: bool,
    pub asymmetric: bool,
    pub told_apart: bool,
    pub largest_relative_indifference: usize,
    pub parts_reading_a: usize,
    pub parts_reading_b: usize,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Report {
    pub per_n: BTreeMap<String, Row>,
    pub work_units: u64,
    pub twelve_vertex_graph: Twelve,
    pub path3_regression: Path3,
    pub negative_cases: BTreeMap<String, String>,
    pub some_connected_graph_on_2_to_5_told_apart: bool,
    pub verdict: String,
}

/// The sorted set of vertex degrees of a graph.
pub fn degree_set(adj: &Adj) -> Vec<usize> {
    adj.iter().map(|r| r.iter().filter(|&&b| b).count()).collect::<BTreeSet<_>>().into_iter().collect()
}

pub fn run() -> Report {
    let mut per_n = BTreeMap::new();
    let mut work_units = 0u64;
    let mut ok = true;
    // Kept apart from `ok` so the negative case "V' exceeds n" reports that test alone.
    let mut variety_exceeded = false;
    for n in 1..=6usize {
        let mut row = Row::default();
        let mut best: Option<BigRational> = None;
        for edges in class_representatives(n) {
            let adj = adjacency(n, &edges);
            work_units += 1;
            row.classes += 1;
            let asym = asymmetric(&adj);
            let k = k_table(&adj);
            let told = k.values().all(|v| v.is_some());
            if told != asym {
                row.all_disagreements += 1;
            }
            if !connected(&adj) {
                continue;
            }
            row.connected += 1;
            row.connected_asymmetric += asym as u64;
            row.connected_told_apart += told as u64;
            row.connected_disagreements += (told != asym) as u64;
            let sep_a = parts_reading_a(&adj) == n;
            let sep_b = parts_reading_b(&adj) == n;
            row.reading_a_separates_all += sep_a as u64;
            row.reading_b_separates_all += sep_b as u64;
            row.reading_separates_but_symmetric += ((sep_a || sep_b) && !asym) as u64;
            row.told_apart_but_reading_a_does_not_separate += (told && !sep_a) as u64;
            row.told_apart_but_reading_b_does_not_separate += (told && !sep_b) as u64;
            if told && n >= 2 {
                let mut variety = BigRational::zero();
                for i in 0..n {
                    // told => every relative indifference exists; K_ij >= 1 since the
                    // 0-step neighbourhoods {i}, {j} always match.
                    let r = absolute_indifference(&k, n, i, true).expect("told apart");
                    variety += BigRational::new(BigInt::from(1), BigInt::from(r));
                }
                if variety > BigRational::from_integer(BigInt::from(n)) {
                    variety_exceeded = true;
                    ok = false;
                }
                match &best {
                    Some(b) if variety < *b => {}
                    Some(b) if variety == *b => row.graphs_at_largest_variety += 1,
                    _ => {
                        best = Some(variety);
                        row.graphs_at_largest_variety = 1;
                    }
                }
            }
        }
        row.largest_variety = best.map(|b| if b.is_integer() { b.numer().to_string() } else { format!("{}/{}", b.numer(), b.denom()) });
        if row.connected_disagreements != 0 || row.reading_separates_but_symmetric != 0 {
            ok = false;
        }
        per_n.insert(n.to_string(), row);
    }

    let adj = adjacency(12, &TWELVE);
    let k12: Vec<Option<usize>> = k_table(&adj).into_values().collect();
    let twelve = Twelve {
        edges: TWELVE.len(),
        neighbours_each: degree_set(&adj),
        connected: connected(&adj),
        asymmetric: asymmetric(&adj),
        told_apart: k12.iter().all(|v| v.is_some()),
        largest_relative_indifference: k12.iter().flatten().copied().max().expect("some pair is told apart"),
        parts_reading_a: parts_reading_a(&adj),
        parts_reading_b: parts_reading_b(&adj),
    };
    if !(twelve.edges == 18 && twelve.neighbours_each == vec![3] && twelve.connected && twelve.asymmetric && twelve.told_apart) {
        ok = false;
    }

    let path3 = path3_regression();
    if !path3.ok {
        ok = false;
    }

    let six = &per_n["6"];
    let refused = |b: bool| if b { "REFUSED".to_string() } else { "NOT REFUSED".to_string() };
    let mut negative_cases = BTreeMap::new();
    negative_cases.insert("every_connected_graph_on_6_told_apart".to_string(), refused(six.connected_told_apart < six.connected));
    negative_cases.insert("reading_a_separates_the_12_vertex_graph".to_string(), refused(twelve.parts_reading_a < 12));
    negative_cases.insert("variety_exceeds_n".to_string(), refused(!variety_exceeded));
    negative_cases.insert(
        "absolute_indifference_for_an_end_of_the_path_0_1_2".to_string(),
        refused(path3.total_reading[0].is_none() && path3.total_reading[2].is_none()),
    );
    if negative_cases.values().any(|v| v == "NOT REFUSED") {
        ok = false;
    }
    let some = (2..6).any(|n| per_n[&n.to_string()].connected_told_apart != 0);
    Report {
        per_n,
        work_units,
        twelve_vertex_graph: twelve,
        path3_regression: path3,
        negative_cases,
        some_connected_graph_on_2_to_5_told_apart: some,
        verdict: if ok { "PASS" } else { "FAIL" }.to_string(),
    }
}

fn opt(v: &Option<usize>) -> J {
    J::from(*v)
}

impl Report {
    pub fn to_json(&self) -> J {
        let rows: Vec<(String, J)> = self
            .per_n
            .iter()
            .map(|(n, r)| {
                (
                    n.clone(),
                    obj(vec![
                        ("classes", J::from(r.classes)),
                        ("connected", J::from(r.connected)),
                        ("connected_asymmetric", J::from(r.connected_asymmetric)),
                        ("connected_told_apart", J::from(r.connected_told_apart)),
                        ("connected_disagreements", J::from(r.connected_disagreements)),
                        ("all_disagreements", J::from(r.all_disagreements)),
                        ("reading_a_separates_all", J::from(r.reading_a_separates_all)),
                        ("reading_b_separates_all", J::from(r.reading_b_separates_all)),
                        ("reading_separates_but_symmetric", J::from(r.reading_separates_but_symmetric)),
                        ("told_apart_but_reading_a_does_not_separate", J::from(r.told_apart_but_reading_a_does_not_separate)),
                        ("told_apart_but_reading_b_does_not_separate", J::from(r.told_apart_but_reading_b_does_not_separate)),
                        ("largest_variety", J::from(r.largest_variety.clone())),
                        ("graphs_at_largest_variety", J::from(r.graphs_at_largest_variety)),
                    ]),
                )
            })
            .collect();
        let t = &self.twelve_vertex_graph;
        let p = &self.path3_regression;
        obj(vec![
            ("per_n", J::Obj(rows)),
            ("work_units", J::from(self.work_units)),
            (
                "twelve_vertex_graph",
                obj(vec![
                    ("edges", J::from(t.edges)),
                    ("neighbours_each", J::from(t.neighbours_each.clone())),
                    ("connected", J::from(t.connected)),
                    ("asymmetric", J::from(t.asymmetric)),
                    ("told_apart", J::from(t.told_apart)),
                    ("largest_relative_indifference", J::from(t.largest_relative_indifference)),
                    ("parts_reading_a", J::from(t.parts_reading_a)),
                    ("parts_reading_b", J::from(t.parts_reading_b)),
                ]),
            ),
            (
                "path3_regression",
                obj(vec![
                    ("relative_indifferences", J::Obj(p.relative_indifferences.iter().map(|(k, v)| (k.clone(), opt(v))).collect())),
                    ("total_reading", J::Arr(p.total_reading.iter().map(opt).collect())),
                    ("partial_reading", J::Arr(p.partial_reading.iter().map(opt).collect())),
                    ("ok", J::from(p.ok)),
                ]),
            ),
            ("negative_cases", J::Obj(self.negative_cases.iter().map(|(k, v)| (k.clone(), J::from(v))).collect())),
            ("some_connected_graph_on_2_to_5_told_apart", J::from(self.some_connected_graph_on_2_to_5_told_apart)),
            ("verdict", J::from(&self.verdict)),
        ])
    }
}

/// Command line: `[--report PATH]`. Prints the sorted, indented JSON report; exit code 0
/// on PASS, 1 on FAIL, 2 on a usage error.
pub fn main(args: &[String]) -> i32 {
    let mut report_path: Option<String> = None;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if a == "--report" {
            match it.next() {
                Some(p) => report_path = Some(p.clone()),
                None => {
                    eprintln!("error: argument --report: expected one argument");
                    return 2;
                }
            }
        } else if let Some(p) = a.strip_prefix("--report=") {
            report_path = Some(p.to_string());
        } else if a == "-h" || a == "--help" {
            println!("usage: check_leibnizian_graph [-h] [--report REPORT]");
            return 0;
        } else {
            eprintln!("error: unrecognized arguments: {a}");
            return 2;
        }
    }
    let report = run();
    let text = report.to_json().dumps(Style::SORTED_INDENT2);
    if let Some(p) = report_path {
        if let Err(e) = std::fs::write(&p, format!("{text}\n")) {
            eprintln!("{p}: {e}");
            return 1;
        }
    }
    println!("{text}");
    if report.verdict == "PASS" {
        0
    } else {
        1
    }
}
