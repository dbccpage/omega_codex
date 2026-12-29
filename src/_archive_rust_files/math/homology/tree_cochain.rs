//! Spanning tree, fundamental cycles, vertex potentials and chord repair of a
//! rational 1-cochain on a finite graph. AuthorityEffect: None.
//!
//! Ported from the PFP Python module `simplicial_cochain.py`. Every choice the
//! Python made is kept, because the tree it picks changes the potentials and the
//! repair: breadth-first search from the first vertex (or a named root), with
//! neighbours visited in edge-list order; one fundamental cycle per chord, the
//! chord first and then the tree path found by breadth-first search from the
//! chord head back to its tail. Claims keep their insertion order and a key is
//! updated in place, as a Python dict does.
//!
//! The cycle holonomy sum `sum_k |r_k|` depends on the chosen cycle basis. It is
//! zero exactly when every basis cycle closes; it is not Phi_1.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use std::collections::{HashMap, HashSet, VecDeque};

pub type Edge = (String, String);
pub type Term = (String, String, i8);
pub type Cycle = Vec<Term>;

/// A typed refusal. `Display` gives `CODE: message`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CochainRefusal {
    pub code: &'static str,
    pub message: String,
}

impl CochainRefusal {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl std::fmt::Display for CochainRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

pub type CochainResult<T> = Result<T, CochainRefusal>;

fn unknown(vertex: &str) -> CochainRefusal {
    CochainRefusal::new("VERTEX_UNKNOWN", vertex)
}

/// A finite complex: named vertices, edges and (unused here) faces.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CochainCarrier {
    pub complex_id: String,
    pub vertices: Vec<String>,
    pub edges: Vec<Edge>,
    pub faces: Vec<[String; 3]>,
}

impl CochainCarrier {
    pub fn new(
        complex_id: String,
        vertices: Vec<String>,
        edges: Vec<Edge>,
        faces: Vec<[String; 3]>,
    ) -> CochainResult<Self> {
        if vertices.len() < 3 {
            return Err(CochainRefusal::new(
                "CARRIER_TOO_FEW_VERTICES",
                "Simplicial complex must contain at least 3 vertices.",
            ));
        }
        let distinct: HashSet<&String> = vertices.iter().collect();
        if distinct.len() != vertices.len() {
            return Err(CochainRefusal::new(
                "CARRIER_DUPLICATE_VERTEX",
                "Vertices must have distinct identifiers.",
            ));
        }
        Ok(Self {
            complex_id,
            vertices,
            edges,
            faces,
        })
    }

    /// `|E| - |V| + 1`, counting repeated edges.
    pub fn cycle_rank(&self) -> i64 {
        self.edges.len() as i64 - self.vertices.len() as i64 + 1
    }

    fn index(&self) -> HashMap<&str, usize> {
        self.vertices
            .iter()
            .enumerate()
            .map(|(i, v)| (v.as_str(), i))
            .collect()
    }

    fn position(&self, index: &HashMap<&str, usize>, vertex: &str) -> CochainResult<usize> {
        index.get(vertex).copied().ok_or_else(|| unknown(vertex))
    }

    /// Breadth-first spanning tree and the chords `E \ T`, in edge-list order.
    pub fn spanning_tree(&self, root: Option<&str>) -> CochainResult<(Vec<Edge>, Vec<Edge>)> {
        let root = root.unwrap_or(self.vertices[0].as_str());
        let index = self.index();
        let mut adjacency: Vec<Vec<(usize, usize)>> = vec![Vec::new(); self.vertices.len()];
        for (e, (u, v)) in self.edges.iter().enumerate() {
            let ui = self.position(&index, u)?;
            let vi = self.position(&index, v)?;
            adjacency[ui].push((vi, e));
            adjacency[vi].push((ui, e));
        }
        let start = self.position(&index, root)?;
        let mut visited = vec![false; self.vertices.len()];
        visited[start] = true;
        let mut tree: Vec<Edge> = Vec::new();
        let mut used = vec![false; self.edges.len()];
        let mut queue = VecDeque::from([start]);
        while let Some(current) = queue.pop_front() {
            for &(neighbour, e) in &adjacency[current] {
                if !visited[neighbour] {
                    visited[neighbour] = true;
                    tree.push(self.edges[e].clone());
                    used[e] = true;
                    queue.push_back(neighbour);
                }
            }
        }
        if visited.iter().any(|seen| !seen) {
            return Err(CochainRefusal::new(
                "SKELETON_DISCONNECTED",
                "1-skeleton is not connected; spanning tree cannot cover all vertices.",
            ));
        }
        // Chords are edge occurrences not used by the tree: a parallel copy of a tree
        // edge is its own chord, so chords.len() == cycle_rank() on a connected carrier.
        let chords = self
            .edges
            .iter()
            .zip(&used)
            .filter(|(_, in_tree)| !**in_tree)
            .map(|(e, _)| e.clone())
            .collect();
        Ok((tree, chords))
    }

    /// One cycle per chord: the chord forward, then the tree path head to tail.
    pub fn fundamental_cycles(&self, tree: &[Edge], chords: &[Edge]) -> CochainResult<Vec<Cycle>> {
        let index = self.index();
        let mut adjacency: Vec<Vec<(usize, usize, i8)>> = vec![Vec::new(); self.vertices.len()];
        for (e, (u, v)) in tree.iter().enumerate() {
            let ui = self.position(&index, u)?;
            let vi = self.position(&index, v)?;
            adjacency[ui].push((vi, e, 1));
            adjacency[vi].push((ui, e, -1));
        }
        let mut cycles = Vec::with_capacity(chords.len());
        for (cu, cv) in chords {
            let mut path: Vec<Term> = Vec::new();
            if cu != cv {
                let target = index.get(cu.as_str()).copied();
                let start = self.position(&index, cv)?;
                let mut parent: HashMap<usize, (usize, usize, i8)> = HashMap::new();
                let mut seen = vec![false; self.vertices.len()];
                seen[start] = true;
                let mut queue = VecDeque::from([start]);
                let mut found = false;
                while let Some(current) = queue.pop_front() {
                    if Some(current) == target {
                        found = true;
                        break;
                    }
                    for &(next, e, sign) in &adjacency[current] {
                        if !seen[next] {
                            seen[next] = true;
                            parent.insert(next, (current, e, sign));
                            queue.push_back(next);
                        }
                    }
                }
                let Some(end) = target.filter(|_| found) else {
                    return Err(CochainRefusal::new(
                        "TREE_PATH_MISSING",
                        format!("Disconnected tree: no path between {cv} and {cu}"),
                    ));
                };
                let mut current = end;
                while current != start {
                    let (previous, e, sign) = parent[&current];
                    let (a, b) = &tree[e];
                    path.push((a.clone(), b.clone(), sign));
                    current = previous;
                }
                path.reverse();
            }
            let mut cycle = vec![(cu.clone(), cv.clone(), 1)];
            cycle.extend(path);
            cycles.push(cycle);
        }
        Ok(cycles)
    }
}

/// Exact claims on oriented edges, in insertion order.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Cochain {
    entries: Vec<(Edge, BigRational)>,
    index: HashMap<Edge, usize>,
}

impl Cochain {
    pub fn from_entries(entries: impl IntoIterator<Item = (Edge, BigRational)>) -> Self {
        let mut cochain = Self::default();
        for (edge, value) in entries {
            cochain.set(edge, value);
        }
        cochain
    }

    pub fn entries(&self) -> &[(Edge, BigRational)] {
        &self.entries
    }

    pub fn contains(&self, u: &str, v: &str) -> bool {
        self.index.contains_key(&(u.to_owned(), v.to_owned()))
    }

    /// Insert or overwrite in place; a new key goes last.
    pub fn set(&mut self, edge: Edge, value: BigRational) {
        match self.index.get(&edge) {
            Some(&i) => self.entries[i].1 = value,
            None => {
                self.index.insert(edge.clone(), self.entries.len());
                self.entries.push((edge, value));
            }
        }
    }

    /// The stored value for exactly this orientation, if any.
    pub fn lookup(&self, u: &str, v: &str) -> Option<&BigRational> {
        self.index
            .get(&(u.to_owned(), v.to_owned()))
            .map(|&i| &self.entries[i].1)
    }

    /// `c(u -> v)`: the stored value, else minus the reverse, else zero.
    pub fn get(&self, u: &str, v: &str) -> BigRational {
        if let Some(value) = self.lookup(u, v) {
            return value.clone();
        }
        if let Some(value) = self.lookup(v, u) {
            return -value.clone();
        }
        BigRational::zero()
    }

    /// `sum_e sign * c(e)` around one oriented cycle.
    pub fn holonomy(&self, cycle: &[Term]) -> BigRational {
        cycle
            .iter()
            .fold(BigRational::zero(), |total, (u, v, sign)| {
                total + BigRational::from_integer(BigInt::from(*sign)) * self.get(u, v)
            })
    }

    /// `sum_k |r_k|` over the given cycles. It depends on the basis.
    pub fn holonomy_sum(&self, cycles: &[Cycle]) -> BigRational {
        cycles.iter().fold(BigRational::zero(), |total, c| {
            total + self.holonomy(c).abs()
        })
    }
}

/// Integrate the cochain along the tree from the root: `f(v) = f(u) + c(u -> v)`.
/// Vertices the tree does not reach get no potential.
pub fn vertex_potentials(
    carrier: &CochainCarrier,
    tree: &[Edge],
    cochain: &Cochain,
    root: Option<&str>,
) -> CochainResult<Vec<(String, BigRational)>> {
    let root = root.unwrap_or(carrier.vertices[0].as_str());
    let index = carrier.index();
    let mut adjacency: Vec<Vec<(usize, BigRational, bool)>> =
        vec![Vec::new(); carrier.vertices.len()];
    for (u, v) in tree {
        let value = cochain.get(u, v);
        let ui = carrier.position(&index, u)?;
        let vi = carrier.position(&index, v)?;
        adjacency[ui].push((vi, value.clone(), true));
        adjacency[vi].push((ui, value, false));
    }
    let start = carrier.position(&index, root)?;
    let mut potential: Vec<Option<BigRational>> = vec![None; carrier.vertices.len()];
    potential[start] = Some(BigRational::zero());
    let mut order = vec![start];
    let mut queue = VecDeque::from([start]);
    while let Some(current) = queue.pop_front() {
        let here = potential[current].clone().unwrap_or_default();
        for (next, value, forward) in &adjacency[current] {
            if potential[*next].is_none() {
                potential[*next] = Some(if *forward {
                    &here + value
                } else {
                    &here - value
                });
                order.push(*next);
                queue.push_back(*next);
            }
        }
    }
    Ok(order
        .into_iter()
        .map(|i| {
            (
                carrier.vertices[i].clone(),
                potential[i].clone().unwrap_or_default(),
            )
        })
        .collect())
}

/// One chord's repair: its current value, its coboundary target and the delta.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChordRepair {
    pub chord: Edge,
    pub current: BigRational,
    pub target: BigRational,
    pub delta: BigRational,
}

/// The exact solution: tree, cycles, potentials and the repaired cochain.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Gradient {
    pub tree: Vec<Edge>,
    pub chords: Vec<Edge>,
    pub cycles: Vec<Cycle>,
    pub potentials: Vec<(String, BigRational)>,
    pub cycle_holonomies: Vec<(String, BigRational)>,
    /// Keyed by chord, a later duplicate chord overwriting in place.
    pub chord_deltas: Cochain,
    /// One entry per chord, in chord order.
    pub repairs: Vec<ChordRepair>,
    pub repaired: Cochain,
    pub holonomy_sum_before: BigRational,
    pub holonomy_sum_after: BigRational,
}

impl Gradient {
    pub fn is_exact_coboundary(&self) -> bool {
        self.holonomy_sum_after.is_zero()
    }
}

/// Replace every chord value by its coboundary target `f(v) - f(u)`.
pub fn solve_gradient(carrier: &CochainCarrier, cochain: &Cochain) -> CochainResult<Gradient> {
    let (tree, chords) = carrier.spanning_tree(None)?;
    let cycles = carrier.fundamental_cycles(&tree, &chords)?;
    let potentials = vertex_potentials(carrier, &tree, cochain, None)?;
    let potential: HashMap<&str, &BigRational> =
        potentials.iter().map(|(v, p)| (v.as_str(), p)).collect();
    let cycle_holonomies: Vec<(String, BigRational)> = cycles
        .iter()
        .zip(&chords)
        .map(|(cycle, (u, v))| (format!("C_{u}->{v}"), cochain.holonomy(cycle)))
        .collect();
    let holonomy_sum_before = cycle_holonomies
        .iter()
        .fold(BigRational::zero(), |t, (_, r)| t + r.abs());
    let mut chord_deltas = Cochain::default();
    let mut repairs = Vec::with_capacity(chords.len());
    let mut repaired = cochain.clone();
    for (u, v) in &chords {
        let at = |w: &str| {
            potential
                .get(w)
                .map(|p| (*p).clone())
                .ok_or_else(|| unknown(w))
        };
        let target = at(v)? - at(u)?;
        let current = cochain.get(u, v);
        let delta = &target - &current;
        chord_deltas.set((u.clone(), v.clone()), delta.clone());
        if repaired.contains(u, v) {
            repaired.set((u.clone(), v.clone()), target.clone());
        } else if repaired.contains(v, u) {
            repaired.set((v.clone(), u.clone()), -target.clone());
        } else {
            repaired.set((u.clone(), v.clone()), target.clone());
        }
        repairs.push(ChordRepair {
            chord: (u.clone(), v.clone()),
            current,
            target,
            delta,
        });
    }
    let holonomy_sum_after = repaired.holonomy_sum(&cycles);
    Ok(Gradient {
        tree,
        chords,
        cycles,
        potentials,
        cycle_holonomies,
        chord_deltas,
        repairs,
        repaired,
        holonomy_sum_before,
        holonomy_sum_after,
    })
}

/// A string as Python's `json.dumps` writes it with `ensure_ascii=True`.
pub fn python_ascii_string(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            ' '..='~' => out.push(c),
            _ => {
                let mut units = [0u16; 2];
                for unit in c.encode_utf16(&mut units) {
                    out.push_str(&format!("\\u{unit:04x}"));
                }
            }
        }
    }
    out.push('"');
    out
}

fn python_number(value: &BigRational) -> String {
    if value.is_integer() {
        value.to_string()
    } else {
        python_ascii_string(&value.to_string())
    }
}

/// The prompt hint text the Python hook wrote for one solution.
pub fn prompt_guidance(carrier: &CochainCarrier, gradient: &Gradient) -> String {
    let stored = |u: &str, v: &str| {
        gradient
            .repaired
            .lookup(u, v)
            .cloned()
            .unwrap_or_else(BigRational::zero)
    };
    let mut lines = vec![
        "[COCHAIN GRADIENT INJECTION (Decoupled Chord Guidance)]".to_owned(),
        format!(
            "Simplicial Complex: {} (|V|={}, |E|={}, cycle rank b_1={})",
            carrier.complex_id,
            carrier.vertices.len(),
            carrier.edges.len(),
            carrier.cycle_rank()
        ),
        "Coboundary condition: all cycle holonomies must vanish simultaneously (cycle holonomy sum = 0).".to_owned(),
        format!(
            "Spanning tree edges held INVARIANT ({} fixed edges):",
            gradient.tree.len()
        ),
    ];
    for (u, v) in &gradient.tree {
        lines.push(format!("  * {u}->{v} = {} (tree edge)", stored(u, v)));
    }
    lines.push(format!(
        "Required decoupled chord repairs ({} chords):",
        gradient.chords.len()
    ));
    for ((u, v), delta) in gradient.chord_deltas.entries() {
        lines.push(format!(
            "  * Chord {u}->{v}: target={} (gradient delta={delta})",
            stored(u, v)
        ));
    }
    let mut proposed: Vec<(String, &BigRational)> = Vec::new();
    for ((u, v), value) in gradient.repaired.entries() {
        let key = format!("{u}->{v}");
        match proposed.iter_mut().find(|(k, _)| *k == key) {
            Some(slot) => slot.1 = value,
            None => proposed.push((key, value)),
        }
    }
    let claims = proposed
        .iter()
        .map(|(k, v)| format!("{}: {}", python_ascii_string(k), python_number(v)))
        .collect::<Vec<_>>()
        .join(", ");
    lines.push(format!(
        "Recommended CUT payload to close every cycle:\n  {{\"move_type\": \"CUT\", \"proposed_claims\": {{{claims}}}}}"
    ));
    lines.push("[END COCHAIN GRADIENT INJECTION]".to_owned());
    lines.join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i64, d: i64) -> BigRational {
        BigRational::new(BigInt::from(n), BigInt::from(d))
    }

    fn e(u: &str, v: &str) -> Edge {
        (u.to_owned(), v.to_owned())
    }

    fn complete(n: usize) -> CochainCarrier {
        let vertices: Vec<String> = (0..n).map(|i| format!("v{i}")).collect();
        let mut edges = Vec::new();
        for i in 0..n {
            for j in i + 1..n {
                edges.push((vertices[i].clone(), vertices[j].clone()));
            }
        }
        CochainCarrier::new(format!("K_{n}"), vertices, edges, Vec::new()).unwrap()
    }

    #[test]
    fn k6_repair_closes_all_ten_cycles() {
        let k6 = complete(6);
        let cochain = Cochain::from_entries(
            k6.edges
                .iter()
                .enumerate()
                .map(|(i, edge)| (edge.clone(), q(i as i64 + 1, 7))),
        );
        let gradient = solve_gradient(&k6, &cochain).unwrap();
        assert_eq!(gradient.tree.len(), 5);
        assert_eq!(gradient.cycles.len(), 10);
        assert!(gradient.holonomy_sum_before > BigRational::zero());
        assert!(gradient.is_exact_coboundary());
    }

    #[test]
    fn the_holonomy_sum_depends_on_the_basis() {
        let c = Cochain::from_entries([(e("a", "b"), q(1, 1)), (e("a", "d"), q(1, 1))]);
        let t = |u: &str, v: &str, s: i8| (u.to_owned(), v.to_owned(), s);
        let abc = vec![t("a", "b", 1), t("b", "c", 1), t("a", "c", -1)];
        let acd = vec![t("a", "c", 1), t("c", "d", 1), t("a", "d", -1)];
        let abcd = vec![
            t("a", "b", 1),
            t("b", "c", 1),
            t("c", "d", 1),
            t("a", "d", -1),
        ];
        assert_eq!(c.holonomy_sum(&[abc.clone(), acd]), q(2, 1));
        assert_eq!(c.holonomy_sum(&[abc, abcd]), q(1, 1));
    }

    #[test]
    fn refusals_carry_stable_codes() {
        let few = CochainCarrier::new("x".into(), vec!["a".into(), "b".into()], vec![], vec![]);
        assert_eq!(few.unwrap_err().code, "CARRIER_TOO_FEW_VERTICES");
        let split = CochainCarrier::new(
            "s".into(),
            vec!["a".into(), "b".into(), "c".into()],
            vec![e("a", "b")],
            vec![],
        )
        .unwrap();
        assert_eq!(
            split.spanning_tree(None).unwrap_err().code,
            "SKELETON_DISCONNECTED"
        );
        assert_eq!(
            split.spanning_tree(Some("z")).unwrap_err(),
            CochainRefusal::new("VERTEX_UNKNOWN", "z")
        );
    }

    #[test]
    fn python_strings_escape_outside_printable_ascii() {
        assert_eq!(
            python_ascii_string("a\"\u{7f}é😀"),
            "\"a\\\"\\u007f\\u00e9\\ud83d\\ude00\""
        );
    }
}
