//! Finite computation: sign rephasing of two-occupant exchange structures on all
//! labelled simple graphs with 2 to 5 sites, with checkable certificates, against
//! the graph condition "linear forest" and against the condition "bipartite".
//! Replaces `scripts/check_exchange_sign_index.py`.
//!
//! What is computed.  For every labelled simple graph G on sites 0..n-1
//! (n = 2..5, every subset of the n(n-1)/2 site pairs, edgeless graphs included)
//! the configuration graph is built: its vertices are the sorted two-element
//! subsets of the sites (two occupants, at most one per site); two
//! configurations are joined when one occupant hops along an edge of G and the
//! other stays.  The hop amplitude is minus the ordered-occupancy sign, so a hop
//! has amplitude -1 unless the staying occupant lies strictly between the two
//! hop sites, where it is +1.  Each configuration edge carries a Boolean label
//! c, true exactly when the amplitude is +1.  A rephasing (gauge) is a map alpha
//! from configurations to Bool with alpha(u) xor alpha(v) = c on every
//! configuration edge.  Certificates: a rephasing (checked edge by edge) or a
//! closed walk of configuration steps whose labels have odd xor (checked step by
//! step).  For every graph where a rephasing is found, the fundamental closed
//! walks of a breadth-first spanning forest are also built and each is checked
//! step by step to close and to have even label xor; these are counted.  Two
//! further code paths share only the encoding of graphs: a graph-condition
//! function (linear forest) and, for n <= 4, exhaustive search over all
//! assignments.  Disagreements between the certificate search and each of them
//! are counted.  The odd certificate here is any nonempty closed walk with odd
//! label xor; the legacy verifier accepts only a simple cycle of length at least
//! 4, so the counts here are counts of this check's certificate, not of the
//! legacy one.  Also counted: how many graphs the condition "site graph
//! bipartite" would misjudge.  The agreement with the linear-forest condition is
//! OBSERVED ON THESE 1,098 GRAPHS ONLY; the general criterion is not established
//! here.
//!
//! Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, paths
//! research/exchange_coefficients/bipartite_index.py,
//! research/exchange_coefficients/evidence/bipartite_summary.json,
//! research/exchange_coefficients/EXCHANGE_SIGN_INDEX.md.  Written anew from what
//! those files state and compute; the legacy numbers are in `expected()`.
//!
//! Bound: simple labelled graphs on 2, 3, 4 and 5 sites, no isomorphism
//! quotient: 2 + 8 + 64 + 1024 = 1098 graphs; two occupants; diagonal +1/-1
//! rephasing only.  Cost measure: graphs examined (1098); this counts enumerated
//! instances and is not a bound on the work of a search.
//!
//! A pass shows: at this bound, the counts of `expected()` are reproduced; every
//! one of the 1098 verdicts carries a certificate that a separate function
//! accepts; the certificate search and the linear-forest condition give the same
//! verdict on every one of the 1098 graphs; the exhaustive assignment search
//! agrees with the certificate search on the graphs with at most 4 sites; the
//! condition "bipartite" alone disagrees with the search on named graphs;
//! corrupted certificates are refused.
//! A pass does not show: any statement for graphs with 6 or more sites, any
//! general criterion for rephasability, anything about other occupant numbers,
//! other basis changes, other representations or other coefficient conventions,
//! or a physical reading.
//!
//! Lean counterpart: fm/lean/Math/WitnessedDifference/SignedGraphBalance.lean (node
//! DER-155), same encoding (an edge is (u, v, c), a gauge satisfies
//! alpha u xor alpha v = c, the parity of a walk is the xor of its labels).  No
//! Lean is run or read here.  A rephasing found is a gauge in the sense of that
//! module; the certified odd closed walk instantiates odd_closed_walk_no_gauge.
//! even_of_gauge is instantiated at the fundamental closed walks only.
//! gauge_walk_parity, gauge_or_odd_closed_walk and gauge_iff_even_closed are
//! related, not instantiated (RootPaths is not verified here).  The module has
//! no two-occupant configuration graph; that construction is made here.
//!
//! AuthorityEffect: None; finite check, integers only.

use crate::jobj;
use crate::pyjson::J;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::Write;

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const BOUND: &str = "simple labelled graphs on 2..5 sites (2+8+64+1024 = 1098), two occupants, \
diagonal +1/-1 rephasing; no isomorphism quotient";
pub const SIZES: [usize; 4] = [2, 3, 4, 5];
pub const BRUTE_MAX_SITES: usize = 4;

/// A site pair (a, b) with a < b.
pub type Edge = (usize, usize);
/// A configuration edge (u, v, c): u < v indices, c true iff the hop amplitude is +1.
pub type LEdge = (usize, usize, bool);
/// A step along a configuration edge: (edge index, forward).
pub type Step = (usize, bool);

/// The legacy counts and this check's own counts that a pass requires.
pub fn expected() -> J {
    jobj! {
        "graphs" => 1098,
        "graphs_by_sites" => jobj! { "2" => 2, "3" => 8, "4" => 64, "5" => 1024 },
        "bipartite_rephasable" => 249,
        "bipartite_obstructed" => 177,
        "nonbipartite_obstructed" => 672,
        "nonbipartite_rephasable" => 0,
        "by_sites" => jobj! {
            "2" => jobj! { "bipartite_rephasable" => 2 },
            "3" => jobj! { "bipartite_rephasable" => 7, "nonbipartite_obstructed" => 1 },
            "4" => jobj! { "bipartite_rephasable" => 34, "bipartite_obstructed" => 7, "nonbipartite_obstructed" => 23 },
            "5" => jobj! { "bipartite_rephasable" => 206, "bipartite_obstructed" => 170,
                           "nonbipartite_obstructed" => 648 },
        },
        "certificates_verified" => 1098,
        "linear_forest_graphs" => 249,
        "search_vs_linear_forest_disagreements" => 0,
        "brute_force_graphs" => 74,
        "search_vs_brute_force_disagreements" => 0,
        "bipartite_criterion_disagreements" => 177,
        "smallest_bipartite_obstructed" => J::Arr(vec![J::Int(4), J::from(vec![(0, 1), (0, 2), (0, 3)])]),
        "control_ok" => true,
        "even_cycles_checked" => 330,
        "negative_cases_refused" => 6,
        "cost" => 1098,
    }
}

// ---------------------------------------------------------------- encoding

fn site_pairs(n: usize) -> Vec<Edge> {
    let mut out = Vec::new();
    for a in 0..n {
        for b in a + 1..n {
            out.push((a, b));
        }
    }
    out
}

/// Every edge set on sites 0..n-1, each a list of sorted pairs.
pub fn all_graphs(n: usize) -> Vec<Vec<Edge>> {
    let pairs = site_pairs(n);
    (0u32..1 << pairs.len())
        .map(|mask| pairs.iter().enumerate().filter(|(i, _)| mask >> i & 1 == 1).map(|(_, &p)| p).collect())
        .collect()
}

/// Amplitude of c_p^dagger c_q on a sorted two-occupant configuration,
/// ordered-occupancy convention, unit negative coefficient; `None` when the hop
/// is not allowed.
pub fn hop_amplitude(config: Edge, q: usize, p: usize) -> Option<i32> {
    let sites = [config.0, config.1];
    if !sites.contains(&q) || sites.contains(&p) {
        return None;
    }
    let pos_q = sites.iter().position(|&s| s == q).expect("q is occupied");
    let pos_p = sites.iter().filter(|&&s| s != q && s < p).count();
    let sign = if (pos_q + pos_p) % 2 == 0 { 1 } else { -1 };
    Some(-sign)
}

/// Return (configs, ledges): configs are sorted pairs; ledges are (u, v, c) with
/// u < v indices and c true iff the hop amplitude is +1.
pub fn config_graph(n: usize, edges: &[Edge]) -> Result<(Vec<Edge>, Vec<LEdge>), String> {
    let configs = site_pairs(n);
    let index = |c: Edge| configs.iter().position(|&x| x == c).expect("configuration below n");
    let mut found: BTreeMap<(usize, usize), i32> = BTreeMap::new();
    for &(a, b) in edges {
        for (q, p) in [(a, b), (b, a)] {
            for &src in &configs {
                let amp = match hop_amplitude(src, q, p) {
                    Some(amp) => amp,
                    None => continue,
                };
                let stay = if src.0 == q { src.1 } else { src.0 };
                let dst = (stay.min(p), stay.max(p));
                let (i, j) = (index(src), index(dst));
                let key = (i.min(j), i.max(j));
                if *found.entry(key).or_insert(amp) != amp {
                    return Err("ValueError: asymmetric hop amplitude".to_string());
                }
            }
        }
    }
    Ok((configs, found.into_iter().map(|((u, v), amp)| (u, v, amp == 1)).collect()))
}

// ------------------------------------------------- certificate search + verifiers

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// A rephasing: one Boolean per configuration.
    Gauge(Vec<bool>),
    /// A closed walk from `start` whose labels have odd xor.
    Odd { start: usize, steps: Vec<Step> },
}

impl Verdict {
    pub fn is_gauge(&self) -> bool {
        matches!(self, Verdict::Gauge(_))
    }
    pub fn is_odd(&self) -> bool {
        matches!(self, Verdict::Odd { .. })
    }
}

fn adjacency(size: usize, ledges: &[LEdge]) -> Vec<Vec<(usize, usize, bool)>> {
    let mut adj = vec![Vec::new(); size];
    for (k, &(u, v, _c)) in ledges.iter().enumerate() {
        adj[u].push((v, k, true));
        adj[v].push((u, k, false));
    }
    adj
}

fn reversed(path: &[Step]) -> Vec<Step> {
    path.iter().rev().map(|&(k, fwd)| (k, !fwd)).collect()
}

/// Breadth-first search for a rephasing; on the first conflict, the closed walk
/// root -> a, the conflicting edge, b -> root.
pub fn search(size: usize, ledges: &[LEdge]) -> Verdict {
    let adj = adjacency(size, ledges);
    let mut alpha: Vec<Option<bool>> = vec![None; size];
    let mut path: Vec<Vec<Step>> = vec![Vec::new(); size];
    for root in 0..size {
        if alpha[root].is_some() {
            continue;
        }
        alpha[root] = Some(false);
        let mut queue = VecDeque::from([root]);
        while let Some(a) = queue.pop_front() {
            let here = alpha[a].expect("queued configurations are assigned");
            for &(b, k, fwd) in &adj[a] {
                let want = here != ledges[k].2;
                match alpha[b] {
                    None => {
                        alpha[b] = Some(want);
                        let mut pb = path[a].clone();
                        pb.push((k, fwd));
                        path[b] = pb;
                        queue.push_back(b);
                    }
                    Some(have) if have != want => {
                        let mut steps = path[a].clone();
                        steps.push((k, fwd));
                        steps.extend(reversed(&path[b]));
                        return Verdict::Odd { start: root, steps };
                    }
                    Some(_) => {}
                }
            }
        }
    }
    Verdict::Gauge(alpha.into_iter().map(|x| x.expect("every configuration is reached")).collect())
}

/// Edge by edge: alpha u xor alpha v == c, one value per configuration.
pub fn verify_gauge(size: usize, ledges: &[LEdge], alpha: &[bool]) -> bool {
    alpha.len() == size && ledges.iter().all(|&(u, v, c)| (alpha[u] != alpha[v]) == c)
}

/// Step by step: edges exist, steps chain from start, the walk closes.  Returns
/// the xor of labels, or `None` when the steps do not form a nonempty closed walk.
pub fn closed_walk_parity(ledges: &[LEdge], start: usize, steps: &[Step]) -> Option<bool> {
    if steps.is_empty() {
        return None;
    }
    let mut here = start;
    let mut parity = false;
    for &(k, fwd) in steps {
        let &(u, v, c) = ledges.get(k)?;
        let (src, dst) = if fwd { (u, v) } else { (v, u) };
        if src != here {
            return None;
        }
        here = dst;
        parity ^= c;
    }
    if here == start {
        Some(parity)
    } else {
        None
    }
}

/// Nonempty closed walk with xor of labels true.
pub fn verify_odd_walk(ledges: &[LEdge], start: usize, steps: &[Step]) -> bool {
    closed_walk_parity(ledges, start, steps) == Some(true)
}

/// Nonempty closed walk with xor of labels false.
pub fn verify_even_walk(ledges: &[LEdge], start: usize, steps: &[Step]) -> bool {
    closed_walk_parity(ledges, start, steps) == Some(false)
}

/// Closed walks of a breadth-first spanning forest: for each non-tree edge
/// (u, v), the tree path root -> u, the edge forward, the tree path v -> root.
/// Each item is (root, steps).
pub fn fundamental_walks(size: usize, ledges: &[LEdge]) -> Vec<(usize, Vec<Step>)> {
    let adj = adjacency(size, ledges);
    let mut path: Vec<Option<Vec<Step>>> = vec![None; size];
    let mut tree: BTreeSet<usize> = BTreeSet::new();
    let mut root_of = vec![0usize; size];
    for root in 0..size {
        if path[root].is_some() {
            continue;
        }
        path[root] = Some(Vec::new());
        root_of[root] = root;
        let mut queue = VecDeque::from([root]);
        while let Some(a) = queue.pop_front() {
            for &(b, k, fwd) in &adj[a] {
                if path[b].is_none() {
                    let mut pb = path[a].clone().expect("queued configurations have a path");
                    pb.push((k, fwd));
                    path[b] = Some(pb);
                    root_of[b] = root;
                    tree.insert(k);
                    queue.push_back(b);
                }
            }
        }
    }
    let mut out = Vec::new();
    for (k, &(u, v, _c)) in ledges.iter().enumerate() {
        if tree.contains(&k) {
            continue;
        }
        let mut steps = path[u].clone().expect("every configuration has a path");
        steps.push((k, true));
        steps.extend(reversed(path[v].as_deref().expect("every configuration has a path")));
        out.push((root_of[u], steps));
    }
    out
}

pub fn verify_verdict(size: usize, ledges: &[LEdge], verdict: &Verdict) -> bool {
    match verdict {
        Verdict::Gauge(alpha) => verify_gauge(size, ledges, alpha),
        Verdict::Odd { start, steps } => verify_odd_walk(ledges, *start, steps),
    }
}

// ---------------------------------------------------- independent graph criteria

pub fn components(n: usize, edges: &[Edge]) -> Vec<Vec<usize>> {
    let mut seen = vec![false; n];
    let mut comps = Vec::new();
    for s in 0..n {
        if seen[s] {
            continue;
        }
        let mut stack = vec![s];
        let mut comp = Vec::new();
        seen[s] = true;
        while let Some(x) = stack.pop() {
            comp.push(x);
            for &(a, b) in edges {
                for (y, z) in [(a, b), (b, a)] {
                    if y == x && !seen[z] {
                        seen[z] = true;
                        stack.push(z);
                    }
                }
            }
        }
        comps.push(comp);
    }
    comps
}

/// Every component is a path or an isolated site: all degrees <= 2 and no cycle
/// (edges = sites - components).
pub fn is_linear_forest(n: usize, edges: &[Edge]) -> bool {
    let mut deg = vec![0usize; n];
    for &(a, b) in edges {
        deg[a] += 1;
        deg[b] += 1;
    }
    deg.iter().all(|&d| d <= 2) && edges.len() + components(n, edges).len() == n
}

pub fn is_bipartite(n: usize, edges: &[Edge]) -> bool {
    let mut color: Vec<Option<bool>> = vec![None; n];
    for s in 0..n {
        if color[s].is_some() {
            continue;
        }
        color[s] = Some(false);
        let mut stack = vec![s];
        while let Some(x) = stack.pop() {
            for &(a, b) in edges {
                for (y, z) in [(a, b), (b, a)] {
                    if y != x {
                        continue;
                    }
                    match color[z] {
                        None => {
                            color[z] = color[x].map(|c| !c);
                            stack.push(z);
                        }
                        Some(c) if Some(c) == color[x] => return false,
                        Some(_) => {}
                    }
                }
            }
        }
    }
    true
}

fn assignment(size: usize, code: u32) -> Vec<bool> {
    (0..size).map(|i| code >> i & 1 == 1).collect()
}

/// Exhaustive search over all 2^size assignments (no certificate reuse).
pub fn brute_force_rephasable(size: usize, ledges: &[LEdge]) -> bool {
    (0u32..1 << size).any(|code| {
        let bits = assignment(size, code);
        ledges.iter().all(|&(u, v, c)| (bits[u] != bits[v]) == c)
    })
}

// ------------------------------------------------------------------ the census

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Census {
    pub by_sites: BTreeMap<String, BTreeMap<String, i128>>,
    pub graphs_by_sites: BTreeMap<String, i128>,
    pub graphs: i128,
    pub certs: i128,
    pub lf_graphs: i128,
    pub lf_dis: i128,
    pub bf_graphs: i128,
    pub bf_dis: i128,
    pub bip_dis: i128,
    pub bad_cert: i128,
    pub even_cycles: i128,
    pub bad_even: i128,
    /// Least (sites, edge count, edges) among bipartite obstructed graphs.
    pub smallest: Option<(usize, usize, Vec<Edge>)>,
    pub classes: BTreeMap<String, i128>,
}

pub fn census() -> Result<Census, String> {
    let mut out = Census::default();
    for name in ["bipartite_rephasable", "bipartite_obstructed", "nonbipartite_obstructed", "nonbipartite_rephasable"] {
        out.classes.insert(name.to_string(), 0);
    }
    for n in SIZES {
        out.by_sites.entry(n.to_string()).or_default();
        for edges in all_graphs(n) {
            out.graphs += 1;
            *out.graphs_by_sites.entry(n.to_string()).or_insert(0) += 1;
            let (configs, ledges) = config_graph(n, &edges)?;
            let verdict = search(configs.len(), &ledges);
            if verify_verdict(configs.len(), &ledges, &verdict) {
                out.certs += 1;
            } else {
                out.bad_cert += 1;
            }
            let rephasable = verdict.is_gauge();
            if rephasable {
                for (root, steps) in fundamental_walks(configs.len(), &ledges) {
                    if verify_even_walk(&ledges, root, &steps) {
                        out.even_cycles += 1;
                    } else {
                        out.bad_even += 1;
                    }
                }
            }
            let bip = is_bipartite(n, &edges);
            let name = format!(
                "{}{}",
                if bip { "bipartite" } else { "nonbipartite" },
                if rephasable { "_rephasable" } else { "_obstructed" }
            );
            *out.classes.entry(name.clone()).or_insert(0) += 1;
            *out.by_sites.entry(n.to_string()).or_default().entry(name).or_insert(0) += 1;
            let lf = is_linear_forest(n, &edges);
            out.lf_graphs += lf as i128;
            out.lf_dis += (lf != rephasable) as i128;
            out.bip_dis += (bip != rephasable) as i128;
            if n <= BRUTE_MAX_SITES {
                out.bf_graphs += 1;
                out.bf_dis += (brute_force_rephasable(configs.len(), &ledges) != rephasable) as i128;
            }
            if bip && !rephasable {
                let key = (n, edges.len(), edges);
                if out.smallest.as_ref().map_or(true, |s| &key < s) {
                    out.smallest = Some(key);
                }
            }
        }
    }
    Ok(out)
}

// ------------------------------------------------- controls and negative cases

const PATH4: [Edge; 3] = [(0, 1), (1, 2), (2, 3)];
const SQUARE: [Edge; 4] = [(0, 1), (0, 2), (1, 3), (2, 3)];
const STAR4: [Edge; 3] = [(0, 1), (0, 2), (0, 3)];

/// Valid controls with hand-known answers, certificates re-verified.
pub fn controls() -> Result<bool, String> {
    let mut ok = true;
    // path 0-1-2-3: a linear forest, rephasable
    let (cfg, le) = config_graph(4, &PATH4)?;
    let v = search(cfg.len(), &le);
    ok &= v.is_gauge() && verify_verdict(cfg.len(), &le, &v);
    // square 0-1-3-2-0: bipartite, obstructed; walk {0,1}->{0,3}->{0,2}->{1,2}->{0,1}
    let (cfg, le) = config_graph(4, &SQUARE)?;
    let v = search(cfg.len(), &le);
    ok &= v.is_odd() && verify_verdict(cfg.len(), &le, &v);
    // triangle: nonbipartite, obstructed
    let (cfg, le) = config_graph(3, &[(0, 1), (0, 2), (1, 2)])?;
    let v = search(cfg.len(), &le);
    ok &= v.is_odd() && verify_verdict(cfg.len(), &le, &v);
    // single edge on 2 sites: one configuration, trivial rephasing
    let (cfg, le) = config_graph(2, &[(0, 1)])?;
    ok &= cfg.len() == 1 && le.is_empty() && search(1, &le).is_gauge();
    // hand check of the square walk through named configurations
    let (cfg, le) = config_graph(4, &SQUARE)?;
    let idx = |c: Edge| cfg.iter().position(|&x| x == c);
    let walk: [Edge; 5] = [(0, 1), (0, 3), (0, 2), (1, 2), (0, 1)];
    let mut par = false;
    for pair in walk.windows(2) {
        let label = match (idx(pair[0]), idx(pair[1])) {
            (Some(a), Some(b)) => le.iter().find(|&&(u, v, _)| (u, v) == (a, b) || (u, v) == (b, a)).map(|e| e.2),
            _ => None,
        };
        match label {
            Some(c) => par ^= c,
            None => return Err("KeyError: the hand walk leaves the configuration graph".to_string()),
        }
    }
    ok &= par;
    Ok(ok)
}

/// Each entry: (name, refused).  The run fails when any is not refused.
pub fn negative_cases() -> Result<Vec<(&'static str, bool)>, String> {
    let mut res = Vec::new();
    // 1 corrupted rephasing on the path graph
    let (cfg, le) = config_graph(4, &PATH4)?;
    let refused = match search(cfg.len(), &le) {
        Verdict::Gauge(alpha) => {
            let mut bad = alpha.clone();
            bad[le[0].0] = !bad[le[0].0];
            verify_gauge(cfg.len(), &le, &alpha) && !verify_gauge(cfg.len(), &le, &bad)
        }
        Verdict::Odd { .. } => false,
    };
    res.push(("corrupted_rephasing", refused));
    // 2 odd walk with one step removed (square)
    let (cfg, le) = config_graph(4, &SQUARE)?;
    let square_verdict = search(cfg.len(), &le);
    let refused = match &square_verdict {
        Verdict::Odd { start, steps } => {
            verify_odd_walk(&le, *start, steps)
                && (0..steps.len()).all(|i| {
                    let mut cut = steps.clone();
                    cut.remove(i);
                    !verify_odd_walk(&le, *start, &cut)
                })
        }
        Verdict::Gauge(_) => false,
    };
    res.push(("odd_walk_one_step_removed", refused));
    // 3 wrong criterion: bipartite alone, on the smallest obstructed bipartite graph
    let (star_cfg, star_le) = config_graph(4, &STAR4)?;
    res.push(("bipartite_alone_wrong_on_star", is_bipartite(4, &STAR4) && search(star_cfg.len(), &star_le).is_odd()));
    // 4 a rephasing claimed for an obstructed graph is refused (all assignments)
    res.push((
        "no_rephasing_fits_square",
        (0u32..1 << cfg.len()).all(|code| !verify_gauge(cfg.len(), &le, &assignment(cfg.len(), code))),
    ));
    // 6 the odd walk of the square is refused as an even certificate
    let refused = match &square_verdict {
        Verdict::Odd { start, steps } => verify_odd_walk(&le, *start, steps) && !verify_even_walk(&le, *start, steps),
        Verdict::Gauge(_) => false,
    };
    res.push(("odd_walk_refused_as_even", refused));
    // 5 an even closed walk is not accepted as an odd certificate (path graph walk
    //   out and back along one edge)
    let (_cfg2, le2) = config_graph(4, &PATH4)?;
    res.push(("even_walk_refused_as_odd", !verify_odd_walk(&le2, le2[0].0, &[(0, true), (0, false)])));
    Ok(res)
}

// --------------------------------------------------------------------- driver

/// Equality of JSON values that ignores the order of object keys.
pub fn json_eq(a: &J, b: &J) -> bool {
    match (a, b) {
        (J::Obj(x), J::Obj(y)) => x.len() == y.len() && x.iter().all(|(k, v)| b.get(k).is_some_and(|w| json_eq(v, w))),
        (J::Arr(x), J::Arr(y)) => x.len() == y.len() && x.iter().zip(y).all(|(v, w)| json_eq(v, w)),
        _ => a == b,
    }
}

fn count_map(m: &BTreeMap<String, i128>) -> J {
    J::Obj(m.iter().map(|(k, v)| (k.clone(), J::Int(*v))).collect())
}

pub fn run_checks() -> Result<J, String> {
    run_checks_with(&expected())
}

/// Run the census, the controls and the negative cases and compare every count
/// with `expected`.  `Err` only for a broken internal invariant.
pub fn run_checks_with(expected: &J) -> Result<J, String> {
    let c = census()?;
    let neg = negative_cases()?;
    let class = |name: &str| c.classes.get(name).copied().unwrap_or(0);
    let smallest = match &c.smallest {
        Some((n, _, edges)) => J::Arr(vec![J::from(*n), J::from(edges.clone())]),
        None => J::Null,
    };
    let counts = jobj! {
        "graphs" => c.graphs,
        "graphs_by_sites" => count_map(&c.graphs_by_sites),
        "bipartite_rephasable" => class("bipartite_rephasable"),
        "bipartite_obstructed" => class("bipartite_obstructed"),
        "nonbipartite_obstructed" => class("nonbipartite_obstructed"),
        "nonbipartite_rephasable" => class("nonbipartite_rephasable"),
        "by_sites" => J::Obj(c.by_sites.iter().map(|(k, v)| (k.clone(), count_map(v))).collect()),
        "certificates_verified" => c.certs,
        "linear_forest_graphs" => c.lf_graphs,
        "search_vs_linear_forest_disagreements" => c.lf_dis,
        "brute_force_graphs" => c.bf_graphs,
        "search_vs_brute_force_disagreements" => c.bf_dis,
        "bipartite_criterion_disagreements" => c.bip_dis,
        "smallest_bipartite_obstructed" => smallest,
        "control_ok" => controls()?,
        "even_cycles_checked" => c.even_cycles,
        "negative_cases_refused" => neg.iter().filter(|(_, r)| *r).count(),
        "cost" => c.graphs,
    };
    let mut mismatches = Vec::new();
    for (k, v) in counts.as_obj().unwrap_or(&[]) {
        let want = expected.get(k).cloned().unwrap_or(J::Null);
        if !json_eq(&want, v) {
            mismatches.push(jobj! { "name" => k, "got" => v.clone(), "expected" => want });
        }
    }
    for (name, refused) in &neg {
        if !refused {
            mismatches.push(jobj! {
                "name" => format!("negative_case_not_refused:{name}"), "got" => false, "expected" => true,
            });
        }
    }
    if c.bad_even != 0 {
        mismatches.push(jobj! { "name" => "even_cycle_rejected", "got" => c.bad_even, "expected" => 0 });
    }
    if c.bad_cert != 0 {
        mismatches.push(jobj! { "name" => "certificate_rejected", "got" => c.bad_cert, "expected" => 0 });
    }
    let mut result = counts;
    result.set("ok", J::Bool(mismatches.is_empty()));
    result.set("mismatches", J::Arr(mismatches));
    result.set("label", J::from(LABEL));
    result.set("bound", J::from(BOUND));
    Ok(result)
}

/// Print the result (one line, sorted keys) and PASS or FAIL; the exit status.
pub fn main_with(out: &mut dyn Write) -> i32 {
    match run_checks() {
        Ok(result) => {
            let ok = result["ok"] == J::Bool(true);
            let _ = writeln!(out, "{}", result.dumps(None, true));
            let _ = writeln!(out, "{}", if ok { "PASS" } else { "FAIL" });
            if ok {
                0
            } else {
                1
            }
        }
        Err(e) => {
            eprintln!("{e}");
            1
        }
    }
}
