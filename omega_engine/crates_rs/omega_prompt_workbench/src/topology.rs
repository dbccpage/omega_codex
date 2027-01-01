//! The clause-slot topology of a prompt (slice S3).
//!
//! AuthorityEffect: None. Every number here is an integer or a rank computed
//! by `omega_homology` in place; this file has no floating-point token and no
//! float literal.
//!
//! The finite set the prompt itself supplies:
//!
//! * vertices are the clauses (the same clause split as slice S2, in
//!   [`crate::restart`]);
//! * a clause *mentions* a required slot (a family fact) when the slot's text
//!   occurs in the clause as whole words, the same rule as gate G2;
//! * two clauses that mention a common slot are joined by one edge;
//! * three clauses that all mention one common slot are joined by a filled
//!   triangle. Three clauses that pairwise share three different slots are
//!   not filled: that loop of cross-reference stays a loop.
//!
//! `omega_homology::exact_betti::exact_betti` reads beta0, beta1 and the
//! terminal beta2 of that complex over the integers; the clause lists of the
//! components come from an integer union-find and are cross-checked against
//! beta0.
//!
//! The signed version. Each edge carries a sign: `+` when the two clauses
//! treat every shared slot alike, `-` when they treat at least one shared slot
//! oppositely (one negates it, the other does not). Over GF(2) the signs are
//! a 1-cochain. The prompt is consistent exactly when the cochain is a
//! coboundary; otherwise the class is non-zero and a loop of clauses that
//! cannot all be obeyed is shown. `F2ChainComplex::{is_cocycle,
//! is_coboundary, cohomology_dimension}` decide that arithmetic.
//!
//! A vertex flip (negating every edge at one clause) adds a coboundary, so it
//! cannot change the class. That is gauge, not repair: a repair that is only
//! a vertex flip changes nothing, and only an edge flip can lower frustration.
//!
//! Status labels. Which clause negates a slot is a word heuristic
//! ([`negated_near`]): `evidence_status` for that meaning is `prompt_only`.
//! The H1 arithmetic on the resulting signs is exact: `host_checked`.

use crate::trajectory::covers;
use omega_homology::carrier::Carrier;
use omega_homology::cochain_complex::TheoremProvenance;
use omega_homology::exact_betti::exact_betti;
use omega_homology::f2_cohomology::F2ChainComplex;
use omega_homology::finite_directed_graph::{DirectedGraphBuilder, TheoremProvenance as GraphProv};
use omega_homology::graph_carrier::graph_carrier;
use omega_homology::scalar::q;
use omega_number_theory::gf2::{F2Matrix, F2Vector};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub const SCHEMA: &str = "omega.pfp.workbench-clause-topology.v1";
/// Largest clause count the topology is read for.
pub const CLAUSE_MAX: usize = 40;
/// Largest filled-triangle count the topology is read for.
pub const TRIANGLE_MAX: usize = 600;
pub const NUMERIC_KIND: &str = "exact integer arithmetic (no floating point)";
pub const POLARITY_STATUS: &str = "prompt_only";
pub const ARITHMETIC_STATUS: &str = "host_checked";

pub const TOLD: &str = "Clauses are joined when they mention the same required slot (the same fact). \
beta0 counts groups of clauses that never mention a common slot; they may be unrelated asks. beta1 \
counts independent loops of cross-reference through different slots, which is redundancy to \
review. The sign reading asks whether clauses that mention the same slot agree about it; a \
non-zero class is a loop of clauses that cannot all be obeyed. Which clause negates a slot is read \
from a few words before the slot (a word heuristic, prompt_only); the loop arithmetic is exact.";
pub const NO_VERDICT: &str =
    "These readings carry no verdict. They do not change whether a step is marked healthier.";

/// Words that mark a slot as negated when they stand just before it, inside
/// the same piece of the clause.
pub const NEGATION_CUES: [&str; 22] = [
    "not", "no", "never", "without", "avoid", "don't", "dont", "cannot", "can't", "won't",
    "shouldn't", "mustn't", "doesn't", "isn't", "aren't", "neither", "nor", "exclude",
    "excluding", "forbid", "forbidden", "prohibit",
];
/// How many words before the slot are looked at.
pub const NEGATION_WINDOW: usize = 4;

// ---------------------------------------------------------------------------
// The complex.
// ---------------------------------------------------------------------------

/// The clause-slot complex: vertices `0..n`, edges `(a, b)` with `a < b`
/// (sorted), triangles `(a, b, c)` with `a < b < c` (sorted).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Graph {
    pub n: usize,
    pub edges: Vec<(usize, usize)>,
    pub triangles: Vec<(usize, usize, usize)>,
}

impl Graph {
    /// The complex of `members`: `members[s]` are the clauses that mention slot
    /// `s`. Every pair of them is an edge; every triple of them a triangle.
    pub fn from_slots(n: usize, members: &[Vec<usize>]) -> Graph {
        let mut edges: BTreeSet<(usize, usize)> = BTreeSet::new();
        let mut triangles: BTreeSet<(usize, usize, usize)> = BTreeSet::new();
        for m in members {
            let mut m: Vec<usize> = m.iter().copied().filter(|v| *v < n).collect();
            m.sort_unstable();
            m.dedup();
            for (i, &a) in m.iter().enumerate() {
                for (j, &b) in m.iter().enumerate().skip(i + 1) {
                    edges.insert((a, b));
                    for &c in &m[j + 1..] {
                        triangles.insert((a, b, c));
                    }
                }
            }
        }
        Graph {
            n,
            edges: edges.into_iter().collect(),
            triangles: triangles.into_iter().collect(),
        }
    }

    /// A graph with no filled triangles (the 1-skeleton of the given edges).
    pub fn from_edges(n: usize, edges: &[(usize, usize)]) -> Graph {
        let set: BTreeSet<(usize, usize)> = edges
            .iter()
            .map(|&(a, b)| (a.min(b), a.max(b)))
            .filter(|(a, b)| a != b && *b < n)
            .collect();
        Graph {
            n,
            edges: set.into_iter().collect(),
            triangles: Vec::new(),
        }
    }

    fn edge_index(&self, a: usize, b: usize) -> Option<usize> {
        self.edges.binary_search(&(a.min(b), a.max(b))).ok()
    }

    /// Connected components, each sorted, ordered by least member. Integer
    /// union-find; cross-checked against beta0 by [`read`].
    pub fn components(&self) -> Vec<Vec<usize>> {
        let mut parent: Vec<usize> = (0..self.n).collect();
        fn find(parent: &mut [usize], mut x: usize) -> usize {
            while parent[x] != x {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }
            x
        }
        for &(a, b) in &self.edges {
            let (ra, rb) = (find(&mut parent, a), find(&mut parent, b));
            if ra != rb {
                parent[ra.max(rb)] = ra.min(rb);
            }
        }
        let mut groups: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for v in 0..self.n {
            let r = find(&mut parent, v);
            groups.entry(r).or_default().push(v);
        }
        groups.into_values().collect()
    }
}

/// The Betti numbers `omega_homology::exact_betti` reads, as integers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Betti {
    pub b0: usize,
    pub b1: usize,
    pub b2_terminal: usize,
    pub has_torsion: bool,
}

fn carrier(g: &Graph) -> Result<Carrier, String> {
    let gp = GraphProv {
        verification_source: "prompt_workbench_clause_topology".to_owned(),
    };
    let prov = TheoremProvenance::new("prompt_workbench_clause_topology".to_owned())
        .map_err(|e| e.to_string())?;
    let graph = DirectedGraphBuilder::from_anonymous(g.n, g.edges.clone(), gp)
        .map_err(|e| e.to_string())?;
    graph_carrier(&graph, &g.triangles, vec![q(1); g.edges.len()], prov).map_err(|e| e.to_string())
}

/// Call `exact_betti` in place on the complex of `g`.
pub fn betti(g: &Graph) -> Result<Betti, String> {
    let c = carrier(g)?;
    let b = exact_betti(&c).map_err(|e| e.to_string())?;
    Ok(Betti {
        b0: b.b0(),
        b1: b.b1(),
        b2_terminal: b.b2_terminal(),
        has_torsion: b.has_torsion(),
    })
}

/// The GF(2) chain complex of `g`: cells V, E, T; `d1` is V x E, `d2` is E x T.
pub fn f2_complex(g: &Graph) -> Result<F2ChainComplex, String> {
    let (v, e, t) = (g.n, g.edges.len(), g.triangles.len());
    let e2 = |x: omega_number_theory::gf2::F2Error| x.to_string();
    let mut d1 = F2Matrix::zeros(v, e).map_err(e2)?;
    for (i, &(a, b)) in g.edges.iter().enumerate() {
        d1.set(a, i, true).map_err(e2)?;
        d1.set(b, i, true).map_err(e2)?;
    }
    let mut d2 = F2Matrix::zeros(e, t).map_err(e2)?;
    for (j, &(a, b, c)) in g.triangles.iter().enumerate() {
        for (x, y) in [(a, b), (b, c), (a, c)] {
            let i = g.edge_index(x, y).ok_or_else(|| "triangle edge missing".to_owned())?;
            d2.set(i, j, true).map_err(e2)?;
        }
    }
    F2ChainComplex::new(vec![v, e, t], vec![d1, d2]).map_err(|x| x.to_string())
}

/// A sign cochain on the edges of `g`: `labels[i]` is true when edge `i` is `-`.
pub fn cochain(g: &Graph, labels: &[bool]) -> Result<F2Vector, String> {
    if labels.len() != g.edges.len() {
        return Err(format!(
            "{} labels for {} edges",
            labels.len(),
            g.edges.len()
        ));
    }
    let idx: Vec<usize> = labels
        .iter()
        .enumerate()
        .filter(|(_, l)| **l)
        .map(|(i, _)| i)
        .collect();
    F2Vector::from_indices(g.edges.len(), &idx).map_err(|x| x.to_string())
}

/// What the GF(2) complex says about a sign cochain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Frustration {
    /// `delta c = 0` (always true when no triangle is filled).
    pub is_cocycle: bool,
    /// `c = delta b` for some 0-cochain `b`: the signs can be chosen consistently.
    pub is_coboundary: bool,
    /// Dimension of H^1 over GF(2) of the complex.
    pub h1_dimension: usize,
}

impl Frustration {
    /// The class is non-zero exactly when the cochain is not a coboundary.
    pub fn class_is_nonzero(&self) -> bool {
        !self.is_coboundary
    }
}

/// Call `is_cocycle`, `is_coboundary` and `cohomology_dimension` in place.
pub fn frustration(g: &Graph, labels: &[bool]) -> Result<Frustration, String> {
    let complex = f2_complex(g)?;
    let c = cochain(g, labels)?;
    Ok(Frustration {
        is_cocycle: complex.is_cocycle(1, &c).map_err(|x| x.to_string())?,
        is_coboundary: complex.is_coboundary(1, &c).map_err(|x| x.to_string())?,
        h1_dimension: complex.cohomology_dimension(1).map_err(|x| x.to_string())?,
    })
}

/// Negate every edge at vertex `v` (a gauge transformation).
pub fn vertex_flip(g: &Graph, labels: &[bool], v: usize) -> Vec<bool> {
    g.edges
        .iter()
        .zip(labels)
        .map(|(&(a, b), &l)| if a == v || b == v { !l } else { l })
        .collect()
}

/// Whether `a` and `b` are the same GF(2) cohomology class: their sum is a
/// coboundary.
pub fn same_class(g: &Graph, a: &[bool], b: &[bool]) -> Result<bool, String> {
    let sum: Vec<bool> = a.iter().zip(b).map(|(x, y)| x ^ y).collect();
    Ok(frustration(g, &sum)?.is_coboundary)
}

/// A loop of clauses with an odd number of `-` edges, found by breadth-first
/// search over a spanning forest. It exists exactly when the class is
/// non-zero. Returned as clause indices in order, closing back to the first.
pub fn odd_loop(g: &Graph, labels: &[bool]) -> Option<Vec<usize>> {
    let mut adj: Vec<Vec<(usize, bool)>> = vec![Vec::new(); g.n];
    for (&(a, b), &l) in g.edges.iter().zip(labels) {
        adj[a].push((b, l));
        adj[b].push((a, l));
    }
    let mut parent: Vec<Option<usize>> = vec![None; g.n];
    let mut depth: Vec<usize> = vec![0; g.n];
    let mut pot: Vec<bool> = vec![false; g.n];
    let mut seen = vec![false; g.n];
    for root in 0..g.n {
        if seen[root] {
            continue;
        }
        seen[root] = true;
        let mut queue = VecDeque::from([root]);
        while let Some(u) = queue.pop_front() {
            for &(w, l) in &adj[u] {
                if !seen[w] {
                    seen[w] = true;
                    parent[w] = Some(u);
                    depth[w] = depth[u] + 1;
                    pot[w] = pot[u] ^ l;
                    queue.push_back(w);
                }
            }
        }
    }
    for (&(a, b), &l) in g.edges.iter().zip(labels) {
        if pot[a] ^ pot[b] != l {
            // Walk both ends up to their meeting point.
            let (mut x, mut y) = (a, b);
            let (mut left, mut right) = (vec![x], vec![y]);
            while x != y {
                if depth[x] >= depth[y] {
                    x = parent[x]?;
                    left.push(x);
                } else {
                    y = parent[y]?;
                    right.push(y);
                }
            }
            right.pop();
            right.reverse();
            left.extend(right);
            return Some(left);
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Reading a prompt.
// ---------------------------------------------------------------------------

fn normalise(word: &str) -> String {
    word.replace(['\u{2019}', '\u{2018}'], "'")
        .trim_matches(|c: char| !c.is_alphanumeric() && c != '\'')
        .to_lowercase()
}

/// Word heuristic: whether the first whole-word occurrence of `slot` in
/// `clause` stands after a negation cue, within [`NEGATION_WINDOW`] words and
/// inside the same piece of the clause (no `.`, `;`, `:`, `,`, `!`, `?` or
/// newline between). A heuristic about words, not about meaning.
pub fn negated_near(clause: &str, slot: &str) -> bool {
    if slot.is_empty() {
        return false;
    }
    let Some(at) = clause.match_indices(slot).map(|(i, _)| i).find(|&at| {
        let before = clause[..at].chars().next_back();
        let after = clause[at + slot.len()..].chars().next();
        before.is_none_or(|c| !c.is_alphanumeric()) && after.is_none_or(|c| !c.is_alphanumeric())
    }) else {
        return false;
    };
    let head = &clause[..at];
    let piece_start = head
        .rfind(['.', ';', ':', ',', '!', '?', '\n'])
        .map_or(0, |i| i + 1);
    let words: Vec<String> = head[piece_start..]
        .split_whitespace()
        .map(normalise)
        .collect();
    words
        .iter()
        .rev()
        .take(NEGATION_WINDOW)
        .any(|w| NEGATION_CUES.contains(&w.as_str()))
}

/// The sign of every edge: `-` when some shared slot is negated in exactly one
/// of the two clauses. `negated[v]` maps slot index to whether clause `v`
/// negates it (only for the slots `v` mentions).
pub fn edge_labels(g: &Graph, negated: &[BTreeMap<usize, bool>]) -> Vec<bool> {
    g.edges
        .iter()
        .map(|&(a, b)| {
            negated[a]
                .iter()
                .any(|(s, &na)| negated[b].get(s).is_some_and(|&nb| nb != na))
        })
        .collect()
}

fn sign_text(minus: bool) -> &'static str {
    if minus {
        "-"
    } else {
        "+"
    }
}

fn withheld(ids: &[String], reason: String) -> Value {
    json!({
        "schema": SCHEMA,
        "status": "WITHHELD",
        "clause_count": ids.len(),
        "reason": reason,
        "told": TOLD,
        "no_verdict": NO_VERDICT,
    })
}

/// The topology reading of `clauses` (id and text, in order) against the
/// `required` slot texts. The returned JSON is a reading, never a verdict.
pub fn read(clauses: &[(String, String)], required: &[String]) -> Value {
    let ids: Vec<String> = clauses.iter().map(|(i, _)| i.clone()).collect();
    if clauses.is_empty() {
        return json!({
            "schema": SCHEMA,
            "status": "NO_CLAUSES",
            "display": crate::restart::NO_CLAUSES_TEXT,
            "reason": "the text has no clauses, so there is no topology to read; that is not the same as one component or no loop",
            "told": TOLD,
            "no_verdict": NO_VERDICT,
        });
    }
    if clauses.len() > CLAUSE_MAX {
        return withheld(
            &ids,
            format!(
                "{} clauses are more than the {CLAUSE_MAX} the topology is read for",
                clauses.len()
            ),
        );
    }
    let mut slots: Vec<&String> = required.iter().collect();
    slots.sort();
    slots.dedup();
    let members: Vec<Vec<usize>> = slots
        .iter()
        .map(|s| {
            clauses
                .iter()
                .enumerate()
                .filter(|(_, (_, text))| covers(text, s))
                .map(|(i, _)| i)
                .collect()
        })
        .collect();
    let g = Graph::from_slots(clauses.len(), &members);
    if g.triangles.len() > TRIANGLE_MAX {
        return withheld(
            &ids,
            format!(
                "{} filled triangles are more than the {TRIANGLE_MAX} the topology is read for",
                g.triangles.len()
            ),
        );
    }
    let mut negated: Vec<BTreeMap<usize, bool>> = vec![BTreeMap::new(); clauses.len()];
    for (s, m) in members.iter().enumerate() {
        for &v in m {
            negated[v].insert(s, negated_near(&clauses[v].1, slots[s]));
        }
    }
    let labels = edge_labels(&g, &negated);
    let (b, fr) = match (betti(&g), frustration(&g, &labels)) {
        (Ok(b), Ok(f)) => (b, f),
        (Err(e), _) | (_, Err(e)) => {
            return json!({
                "schema": SCHEMA,
                "status": "UNAVAILABLE",
                "clause_count": clauses.len(),
                "reason": format!("omega_homology refused the complex: {e}"),
                "told": TOLD,
                "no_verdict": NO_VERDICT,
            });
        }
    };
    let comps = g.components();
    let loop_ids = odd_loop(&g, &labels);
    let edges: Vec<Value> = g
        .edges
        .iter()
        .zip(&labels)
        .map(|(&(a, c), &l)| {
            let shared: Vec<&str> = members
                .iter()
                .enumerate()
                .filter(|(_, m)| m.contains(&a) && m.contains(&c))
                .map(|(s, _)| slots[s].as_str())
                .collect();
            json!({"a": ids[a], "b": ids[c], "slots": shared, "sign": sign_text(l)})
        })
        .collect();
    let slot_rows: Vec<Value> = slots
        .iter()
        .zip(&members)
        .filter(|(_, m)| !m.is_empty())
        .map(|(s, m)| json!({"slot": s, "clauses": m.iter().map(|i| ids[*i].clone()).collect::<Vec<_>>()}))
        .collect();
    json!({
        "schema": SCHEMA,
        "status": "OBSERVED",
        "numeric_kind": NUMERIC_KIND,
        "clause_count": clauses.len(),
        "slots": slot_rows,
        "edges": edges,
        "triangles": g.triangles.len(),
        "betti": {
            "b0": b.b0,
            "b1": b.b1,
            "b2_terminal": b.b2_terminal,
            "has_torsion": b.has_torsion,
            "source": "omega_homology::exact_betti",
            "b2_note": "terminal: the cokernel of the triangle map in this 2-truncated complex, not a Betti number of anything larger",
        },
        "components": comps.iter().map(|c| c.iter().map(|i| ids[*i].clone()).collect::<Vec<_>>()).collect::<Vec<_>>(),
        "components_agree_with_b0": comps.len() == b.b0,
        "signed": {
            "class": if fr.class_is_nonzero() { "nonzero" } else { "zero" },
            "frustrated": fr.class_is_nonzero(),
            "is_cocycle": fr.is_cocycle,
            "is_coboundary": fr.is_coboundary,
            "f2_h1_dimension": fr.h1_dimension,
            "loop": loop_ids.as_ref().map(|l| l.iter().map(|i| ids[*i].clone()).collect::<Vec<_>>()),
            "minus_edges": labels.iter().filter(|l| **l).count(),
            "source": "omega_homology::f2_cohomology",
            "evidence_status": POLARITY_STATUS,
            "arithmetic_status": ARITHMETIC_STATUS,
            "status_note": "which clause negates a slot is a word heuristic (prompt_only); the H1 arithmetic on those signs is exact (host_checked)",
            "gauge_note": "negating every edge at one clause adds a coboundary and cannot change the class; only an edge change can",
        },
        "told": TOLD,
        "no_verdict": NO_VERDICT,
    })
}

/// A compact form for the receipt: the counts and the class, nothing else.
pub fn compact(topology: &Value) -> Value {
    if topology["status"] != "OBSERVED" {
        return json!({"status": topology["status"]});
    }
    json!({
        "status": topology["status"],
        "b0": topology["betti"]["b0"],
        "b1": topology["betti"]["b1"],
        "class": topology["signed"]["class"],
        "frustrated": topology["signed"]["frustrated"],
        "evidence_status": POLARITY_STATUS,
    })
}
