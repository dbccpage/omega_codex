//! Finite witness mathematics for the RN-011..RN-019 nuggets.
//!
//! Everything here is a finite construction on a named finite carrier,
//! checked exhaustively by the unit tests in this module. Nothing here
//! establishes a claim off its stated carrier. AuthorityEffect: None.
//!
//! - RN-011: an obstruction certificate (a separated-by-demand,
//!   merged-by-report pair) does not determine a repair: the certified
//!   pair admits several pairwise-incomparable minimal repairs.
//! - RN-012: a representation can be internally reduced (no strictly
//!   coarser representation is adequate for its internal demand) while
//!   failing an external demand.
//! - RN-013: [`forget`], [`refine_by_retained`] and [`lift`] are three
//!   distinct operations. Refine's key is a function of the retained
//!   class only, so by construction no refinement available after a
//!   forget can re-separate a pair the forget merged; the test also
//!   enumerates every such key on the finite retained carrier.
//! - RN-016: endpoint composition (join, then project away the shared
//!   variable) erases witness bindings that the natural join keeps.
//! - RN-017: in this module `W` of a composite is *defined* as the
//!   natural join of the component witness relations over their shared
//!   support variables. That is a definition, not a theorem. The
//!   theorem-shaped content checked here is that the natural join is
//!   commutative and associative on the finite carriers used, and that
//!   it differs from endpoint composition (RN-016).
//! - RN-018: the four-vertex star with leaf supports {0,1}, {1,2},
//!   {2,0} over states {0,1,2} is pairwise compatible, has cycle
//!   rank 0 and no simple cycle, and has no global state.
//! - RN-019 (finite atoms only): for the family of k independent
//!   binary comparison variables, the joint witness relation has
//!   exactly 2^k rows for k = 1..=6 (enumerated), and a code that
//!   drops one bit is not injective, so no decoder for the joint
//!   comparison exists from that code. The general growth step is the
//!   counting argument recorded in ANA-998; the CSP correspondence
//!   is an open investigation, not a claim of this module.

use std::collections::BTreeSet;

// ---------------------------------------------------------------------
// Partitions of a finite carrier `0..n`, as canonical class-id vectors
// (ids assigned in first-appearance order).
// ---------------------------------------------------------------------

/// Canonical class ids for a per-element label vector.
pub fn canonical_partition(labels: &[u32]) -> Vec<u32> {
    let mut seen: Vec<u32> = Vec::new();
    labels
        .iter()
        .map(|l| {
            if let Some(pos) = seen.iter().position(|s| s == l) {
                pos as u32
            } else {
                seen.push(*l);
                (seen.len() - 1) as u32
            }
        })
        .collect()
}

fn canonical_partition_pairs(labels: &[(u32, u32)]) -> Vec<u32> {
    let mut seen: Vec<(u32, u32)> = Vec::new();
    labels
        .iter()
        .map(|l| {
            if let Some(pos) = seen.iter().position(|s| s == l) {
                pos as u32
            } else {
                seen.push(*l);
                (seen.len() - 1) as u32
            }
        })
        .collect()
}

pub fn same_class(p: &[u32], a: usize, b: usize) -> bool {
    p[a] == p[b]
}

pub fn class_count(p: &[u32]) -> usize {
    p.iter().copied().collect::<BTreeSet<_>>().len()
}

/// `finer` refines `coarser`: every pair identified by `finer` is
/// identified by `coarser`.
pub fn refines(finer: &[u32], coarser: &[u32]) -> bool {
    assert_eq!(finer.len(), coarser.len());
    (0..finer.len())
        .all(|a| (0..finer.len()).all(|b| !same_class(finer, a, b) || same_class(coarser, a, b)))
}

/// All set partitions of `0..n` as canonical class-id vectors
/// (restricted growth strings). Bell(4) = 15, Bell(5) = 52.
pub fn all_partitions(n: usize) -> Vec<Vec<u32>> {
    fn go(prefix: &mut Vec<u32>, n: usize, out: &mut Vec<Vec<u32>>) {
        if prefix.len() == n {
            out.push(prefix.clone());
            return;
        }
        let max = prefix.iter().copied().max().map(|m| m + 1).unwrap_or(0);
        for c in 0..=max {
            prefix.push(c);
            go(prefix, n, out);
            prefix.pop();
        }
    }
    let mut out = Vec::new();
    go(&mut Vec::new(), n, &mut out);
    out
}

// ---------------------------------------------------------------------
// RN-013: Forget / Refine / Lift as three distinct operations.
// ---------------------------------------------------------------------

/// Forget: merge classes of `partition` through `drop`, a map on the
/// retained class ids. The carrier does not change; distinctions the
/// map identifies are destroyed.
pub fn forget(partition: &[u32], drop: impl Fn(u32) -> u32) -> Vec<u32> {
    canonical_partition(&partition.iter().map(|c| drop(*c)).collect::<Vec<_>>())
}

/// Refine: split classes of `partition` by `key`, where the key is a
/// function of the element's *retained class only*. Two elements in
/// the same retained class receive the same key, so a refinement can
/// never re-separate a pair a forget merged. The carrier does not
/// change.
pub fn refine_by_retained(partition: &[u32], key: impl Fn(u32) -> u32) -> Vec<u32> {
    canonical_partition_pairs(&partition.iter().map(|c| (*c, key(*c))).collect::<Vec<_>>())
}

/// Lift: grow the carrier by one fresh element, placed in a fresh
/// singleton class. Unlike refine, the carrier changes; unlike
/// forget, no class merges.
pub fn lift(partition: &[u32]) -> Vec<u32> {
    let mut out = partition.to_vec();
    out.push(class_count(partition) as u32);
    out
}

// ---------------------------------------------------------------------
// RN-011 / RN-012: obstruction pairs, adequacy, repairs.
// ---------------------------------------------------------------------

/// Pairs merged by `partition` but separated by the demand labels:
/// the obstruction certificates of the partition against the demand.
pub fn obstruction_pairs(partition: &[u32], demand: &[u32]) -> Vec<(usize, usize)> {
    assert_eq!(partition.len(), demand.len());
    let mut out = Vec::new();
    for a in 0..partition.len() {
        for b in (a + 1)..partition.len() {
            if same_class(partition, a, b) && demand[a] != demand[b] {
                out.push((a, b));
            }
        }
    }
    out
}

/// A partition is adequate for a demand iff it has no obstruction
/// pairs against it.
pub fn adequate(partition: &[u32], demand: &[u32]) -> bool {
    obstruction_pairs(partition, demand).is_empty()
}

/// All minimal partitions of `0..n` that separate `pair`: separating
/// partitions none of which has a strictly coarser separating
/// partition. Minimality is by coarseness, not by class count alone.
pub fn minimal_repairs_separating(n: usize, pair: (usize, usize)) -> Vec<Vec<u32>> {
    let separating: Vec<Vec<u32>> = all_partitions(n)
        .into_iter()
        .filter(|p| !same_class(p, pair.0, pair.1))
        .collect();
    separating
        .iter()
        .filter(|p| !separating.iter().any(|q| q != *p && refines(p, q)))
        .cloned()
        .collect()
}

// ---------------------------------------------------------------------
// RN-016 / RN-017: witness relations, natural join, endpoint
// composition. A relation is a set of tuples aligned to `scheme`
// (variable ids). Carriers here are finite; values are u32.
// ---------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Relation {
    pub scheme: Vec<u8>,
    pub tuples: BTreeSet<Vec<u32>>,
}

impl Relation {
    pub fn new(scheme: &[u8], tuples: Vec<Vec<u32>>) -> Self {
        for t in &tuples {
            assert_eq!(t.len(), scheme.len(), "tuple arity must match scheme");
        }
        Relation {
            scheme: scheme.to_vec(),
            tuples: tuples.into_iter().collect(),
        }
    }
}

/// The natural join: tuples over the union of the schemes that agree
/// on every shared variable. This is the definition of `W` for a
/// composite in this module (RN-017).
pub fn natural_join(a: &Relation, b: &Relation) -> Relation {
    let mut scheme: Vec<u8> = a.scheme.clone();
    for v in &b.scheme {
        if !scheme.contains(v) {
            scheme.push(*v);
        }
    }
    scheme.sort_unstable();
    let mut tuples = BTreeSet::new();
    for ta in &a.tuples {
        for tb in &b.tuples {
            let mut merged = vec![0u32; scheme.len()];
            let mut ok = true;
            for (i, v) in scheme.iter().enumerate() {
                let va = a.scheme.iter().position(|s| s == v).map(|p| ta[p]);
                let vb = b.scheme.iter().position(|s| s == v).map(|p| tb[p]);
                match (va, vb) {
                    (Some(x), Some(y)) if x != y => {
                        ok = false;
                        break;
                    }
                    (Some(x), _) => merged[i] = x,
                    (None, Some(y)) => merged[i] = y,
                    (None, None) => unreachable!("scheme is the union"),
                }
            }
            if ok {
                tuples.insert(merged);
            }
        }
    }
    Relation { scheme, tuples }
}

/// Project a relation onto the given variables, in the given order.
pub fn project(r: &Relation, vars: &[u8]) -> Relation {
    let idx: Vec<usize> = vars
        .iter()
        .map(|v| {
            r.scheme
                .iter()
                .position(|s| s == v)
                .expect("projected variable must be in scheme")
        })
        .collect();
    Relation {
        scheme: vars.to_vec(),
        tuples: r
            .tuples
            .iter()
            .map(|t| idx.iter().map(|i| t[*i]).collect())
            .collect(),
    }
}

/// Ordinary endpoint relational composition: join, then project away
/// every shared variable, keeping only the variables that occur in
/// exactly one of the two schemes.
pub fn endpoint_composition(a: &Relation, b: &Relation) -> Relation {
    let joined = natural_join(a, b);
    let endpoints: Vec<u8> = joined
        .scheme
        .iter()
        .copied()
        .filter(|v| a.scheme.contains(v) ^ b.scheme.contains(v))
        .collect();
    project(&joined, &endpoints)
}

// ---------------------------------------------------------------------
// RN-018: the four-vertex star witness.
// ---------------------------------------------------------------------

/// Vertices: 0 is the centre, 1..=3 are leaves. Edges are the three
/// spokes. `supports[i]` is the set of centre states compatible
/// with leaf `i + 1`.
pub struct StarWitness {
    pub edges: Vec<(usize, usize)>,
    pub supports: Vec<BTreeSet<u32>>,
}

pub fn star_witness() -> StarWitness {
    StarWitness {
        edges: vec![(0, 1), (0, 2), (0, 3)],
        supports: vec![
            BTreeSet::from([0, 1]),
            BTreeSet::from([1, 2]),
            BTreeSet::from([2, 0]),
        ],
    }
}

/// The global centre state, if one lies in every support.
pub fn global_state(supports: &[BTreeSet<u32>], states: &[u32]) -> Option<u32> {
    states
        .iter()
        .copied()
        .find(|s| supports.iter().all(|d| d.contains(s)))
}

/// Cycle rank `|E| - |V| + components` of an undirected graph on
/// `0..vertices`, computed exactly (union-find component count).
pub fn cycle_rank(vertices: usize, edges: &[(usize, usize)]) -> usize {
    let mut parent: Vec<usize> = (0..vertices).collect();
    fn find(parent: &mut [usize], mut x: usize) -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    }
    for &(a, b) in edges {
        let (ra, rb) = (find(&mut parent, a), find(&mut parent, b));
        if ra != rb {
            parent[ra] = rb;
        }
    }
    let components = (0..vertices).filter(|&v| find(&mut parent, v) == v).count();
    edges.len() + components - vertices
}

/// Number of distinct simple cycles, by exhaustive DFS over simple
/// paths on a small graph. A cycle is counted once per vertex set and
/// direction-normalised ordering.
pub fn simple_cycle_count(vertices: usize, edges: &[(usize, usize)]) -> usize {
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); vertices];
    for &(a, b) in edges {
        adj[a].push(b);
        adj[b].push(a);
    }
    let mut cycles: BTreeSet<Vec<usize>> = BTreeSet::new();
    fn dfs(
        start: usize,
        current: usize,
        adj: &[Vec<usize>],
        path: &mut Vec<usize>,
        cycles: &mut BTreeSet<Vec<usize>>,
    ) {
        for &next in &adj[current] {
            if next == start && path.len() >= 3 {
                // Canonical form: rotate so the smallest vertex leads,
                // then take the lexicographically smaller direction.
                let mut cyc = path.clone();
                let min_pos = cyc
                    .iter()
                    .enumerate()
                    .min_by_key(|(_, v)| *v)
                    .map(|(i, _)| i)
                    .unwrap();
                cyc.rotate_left(min_pos);
                // Reverse direction with the leading vertex fixed:
                // [c0, c1, .., cn] reversed is [c0, cn, .., c1].
                let mut rev: Vec<usize> = vec![cyc[0]];
                rev.extend(cyc[1..].iter().rev().copied());
                cycles.insert(cyc.min(rev));
            } else if next > start && !path.contains(&next) {
                path.push(next);
                dfs(start, next, adj, path, cycles);
                path.pop();
            }
        }
    }
    for start in 0..vertices {
        dfs(start, start, &adj, &mut vec![start], &mut cycles);
    }
    cycles.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    // Carrier for RN-011/012/013: Bool x Bool, element = 2*a + b.
    // first bit a: [0,0,1,1]; second bit b: [0,1,0,1].
    const DEMAND_A: [u32; 4] = [0, 0, 1, 1];
    const DEMAND_B: [u32; 4] = [0, 1, 0, 1];

    #[test]
    fn rn013_forget_then_any_refine_cannot_recover_the_distinction() {
        // Start from the discrete partition (every element its own
        // class) and forget the second bit: the retained code is the
        // first bit.
        let discrete = vec![0, 1, 2, 3];
        let retained = forget(&discrete, |c| c / 2);
        assert_eq!(retained, vec![0, 0, 1, 1]);
        // The forgotten distinction is the pair (0, 1): same retained
        // class, different second bit.
        assert!(same_class(&retained, 0, 1));
        assert_ne!(DEMAND_B[0], DEMAND_B[1]);
        // Enumerate EVERY refinement key on the retained carrier:
        // keys {0,1} -> {0,1,2} (3^2 = 9 keys). No refinement
        // re-separates the forgotten pair, because refine's key is a
        // function of the retained class only.
        for code in 0..9u32 {
            let digits = [code % 3, (code / 3) % 3];
            let refined = refine_by_retained(&retained, |c| digits[c as usize]);
            assert!(
                same_class(&refined, 0, 1),
                "refinement with key digits {digits:?} re-separated a forgotten pair"
            );
            assert!(refines(&refined, &retained));
        }
        // Refine and forget keep the carrier; lift grows it. The
        // three operations are not interchangeable.
        let lifted = lift(&retained);
        assert_eq!(retained.len(), 4);
        assert_eq!(lifted.len(), 5);
        assert_eq!(class_count(&lifted), class_count(&retained) + 1);
        // And a forget is not a refine: it strictly coarsens here.
        assert!(refines(&discrete, &retained) && !refines(&retained, &discrete));
    }

    #[test]
    fn rn011_obstruction_certificate_does_not_determine_a_repair() {
        // Constant report on Bool x Bool; demand is the second bit.
        // The pair (0, 1) is an obstruction certificate.
        let report = vec![0, 0, 0, 0];
        let certs = obstruction_pairs(&report, &DEMAND_B);
        assert!(certs.contains(&(0, 1)), "certificate must exist: {certs:?}");
        // Minimal repairs separating the certified pair: the four
        // 2-class partitions that put 0 and 1 on opposite sides.
        let repairs = minimal_repairs_separating(4, (0, 1));
        assert_eq!(repairs.len(), 4, "minimal repairs: {repairs:?}");
        // Two of them are incomparable and disagree on the
        // uncertified pair (0, 2): the certificate does not say
        // which repair to perform.
        let a = vec![0, 1, 0, 1]; // {0,2} | {1,3}
        let b = vec![0, 1, 1, 0]; // {0,3} | {1,2}
        assert!(repairs.contains(&a) && repairs.contains(&b));
        assert!(!refines(&a, &b) && !refines(&b, &a));
        assert!(same_class(&a, 0, 2) && !same_class(&b, 0, 2));
        // Every minimal repair does separate the certified pair:
        // detection is sound, it is just not a repair.
        for r in &repairs {
            assert!(!same_class(r, 0, 1));
        }
    }

    #[test]
    fn rn012_internally_reduced_but_externally_inadequate() {
        // Representation: the first bit. Internally it is reduced:
        // its only strictly coarser partition is the constant one,
        // which is not adequate for the internal demand (first bit).
        let rep = vec![0, 0, 1, 1];
        assert!(adequate(&rep, &DEMAND_A));
        let coarser: Vec<Vec<u32>> = all_partitions(4)
            .into_iter()
            .filter(|q| q != &rep && refines(&rep, q))
            .collect();
        assert_eq!(coarser, vec![vec![0, 0, 0, 0]]);
        assert!(!adequate(&coarser[0], &DEMAND_A));
        // Externally it omits the second-bit distinction.
        assert!(!adequate(&rep, &DEMAND_B));
        assert!(obstruction_pairs(&rep, &DEMAND_B).contains(&(0, 1)));
    }

    fn rn016_relations() -> (Relation, Relation, Relation) {
        // Variables: x = 0, y = 1, z = 2.
        let r = Relation::new(&[0, 1], vec![vec![0, 0], vec![0, 1]]);
        let s = Relation::new(&[1, 2], vec![vec![0, 0], vec![1, 0]]);
        // U on (z, y): z = 0 requires the shared witness y = 1.
        let u = Relation::new(&[2, 1], vec![vec![0, 1]]);
        (r, s, u)
    }

    #[test]
    fn rn016_endpoint_composition_erases_the_shared_binding() {
        let (r, s, u) = rn016_relations();
        let joined = natural_join(&r, &s);
        assert_eq!(joined.scheme, vec![0, 1, 2]);
        assert_eq!(
            joined.tuples,
            BTreeSet::from([vec![0, 0, 0], vec![0, 1, 0]]),
            "two distinct bindings over the shared variable y"
        );
        // Endpoint composition keeps only (x, z): both bindings
        // collapse to the single endpoint pair (0, 0).
        let composed = endpoint_composition(&r, &s);
        assert_eq!(composed.scheme, vec![0, 2]);
        assert_eq!(composed.tuples, BTreeSet::from([vec![0, 0]]));
        // The full join with U forces y = 1. From the composed record
        // alone, the y = 0 binding is still consistent with R and S —
        // composition erased exactly the binding U needs.
        let full = natural_join(&joined, &u);
        assert_eq!(full.tuples, BTreeSet::from([vec![0, 1, 0]]));
        let completions: Vec<&Vec<u32>> = joined
            .tuples
            .iter()
            .filter(|t| {
                project(&Relation::new(&joined.scheme, vec![(*t).clone()]), &[0, 2])
                    .tuples
                    .is_subset(&composed.tuples)
            })
            .collect();
        assert_eq!(completions.len(), 2, "both bindings complete the composite");
    }

    #[test]
    fn rn017_join_is_the_composition_and_is_associative_on_finite_carriers() {
        // Commutativity: all relations on scheme (x, y) over {0, 1}
        // (2^4 = 16 each, 256 pairs).
        let cells: Vec<Vec<u32>> = (0..4u32).map(|i| vec![i / 2, i % 2]).collect();
        let all_xy: Vec<Relation> = (0..16u32)
            .map(|mask| {
                Relation::new(
                    &[0, 1],
                    cells
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| mask & (1 << i) != 0)
                        .map(|(_, c)| c.clone())
                        .collect(),
                )
            })
            .collect();
        for a in &all_xy {
            for b in &all_xy {
                assert_eq!(natural_join(a, b), natural_join(b, a));
            }
        }
        // Associativity: all triples of relations on (x,y), (y,z),
        // (x,z) over {0, 1} (16^3 = 4096 triples).
        let rels = |scheme: [u8; 2]| -> Vec<Relation> {
            let cells: Vec<Vec<u32>> = (0..4u32).map(|i| vec![i / 2, i % 2]).collect();
            (0..16u32)
                .map(|mask| {
                    Relation::new(
                        &scheme,
                        cells
                            .iter()
                            .enumerate()
                            .filter(|(i, _)| mask & (1 << i) != 0)
                            .map(|(_, c)| c.clone())
                            .collect(),
                    )
                })
                .collect()
        };
        let xy = rels([0, 1]);
        let yz = rels([1, 2]);
        let xz = rels([0, 2]);
        for a in &xy {
            for b in &yz {
                for c in &xz {
                    assert_eq!(
                        natural_join(&natural_join(a, b), c),
                        natural_join(a, &natural_join(b, c))
                    );
                }
            }
        }
        // And on the RN-016 instance, W of the composite (the join,
        // by definition) is not the endpoint composition.
        let (r, s, _) = rn016_relations();
        assert_ne!(
            natural_join(&r, &s).tuples.len(),
            endpoint_composition(&r, &s).tuples.len()
        );
    }

    #[test]
    fn rn018_tree_pairwise_compatible_acyclic_and_globally_incompatible() {
        let w = star_witness();
        // Pairwise intersections are all nonempty.
        for i in 0..3 {
            for j in (i + 1)..3 {
                assert!(
                    !w.supports[i].intersection(&w.supports[j]).next().is_none(),
                    "supports {i} and {j} must intersect"
                );
            }
        }
        // No global state, and the checker can detect a global state
        // when one exists (positive control: change D3 to {1, 2}).
        assert_eq!(global_state(&w.supports, &[0, 1, 2]), None);
        let mut fixed = w.supports.clone();
        fixed[2] = BTreeSet::from([1, 2]);
        assert_eq!(global_state(&fixed, &[0, 1, 2]), Some(1));
        // The graph is a tree: cycle rank 0 and no simple cycle, so
        // every test that looks only for cycle obstructions (closed
        // walks / cycle space) finds nothing — yet no global section
        // exists. Pairwise compatibility plus absence of cycle
        // obstructions does not imply global compatibility.
        assert_eq!(cycle_rank(4, &w.edges), 0);
        assert_eq!(simple_cycle_count(4, &w.edges), 0);
        // Positive control for the cycle counters: a triangle has
        // rank 1 and exactly one simple cycle.
        let tri = vec![(0, 1), (1, 2), (2, 0)];
        assert_eq!(cycle_rank(3, &tri), 1);
        assert_eq!(simple_cycle_count(3, &tri), 1);
    }

    #[test]
    fn rn019_joint_witness_rows_double_and_bit_dropping_codes_have_no_decoder() {
        // Family: k independent binary comparison variables. The
        // joint witness relation is the set of all 2^k binary rows.
        for k in 1..=6usize {
            let rows: Vec<Vec<u32>> = (0..(1u32 << k))
                .map(|v| (0..k).map(|i| (v >> i) & 1).collect())
                .collect();
            assert_eq!(rows.len(), 1usize << k);
            // The identity code attains 2^k classes and decodes.
            let identity: Vec<u32> = (0..(1u32 << k)).collect();
            assert_eq!(class_count(&identity), 1usize << k);
            // The code that drops the last bit has half as many
            // classes and is not injective: rows differing only in
            // the last bit share a code, so no decoder exists.
            let dropped: Vec<u32> = (0..(1u32 << k)).map(|v| v & !(1u32 << (k - 1))).collect();
            assert_eq!(class_count(&dropped), 1usize << (k - 1));
            assert!(same_class(&dropped, 0, 1 << (k - 1)));
            assert_ne!(rows[0], rows[1 << (k - 1)]);
        }
        // Growth is strict doubling across the checked range; the
        // family's class count is therefore unbounded in k. (The
        // general step is the counting argument: the joint relation
        // over k independent binary variables has exactly 2^k rows
        // for every k, by construction. Checked here for k <= 6.)
    }
}
