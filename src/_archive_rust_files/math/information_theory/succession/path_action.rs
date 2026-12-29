//! DER-343. Pairing, additive action and phase on finite paths.
//!
//! Lean module mirrored on finite instances: `WitnessedDifference.PathAction`
//! (`fm/lean/Math/WitnessedDifference/PathAction.lean`): `push`, `pull`, `push_append`,
//! `pairing_invariant`, `pull_difference`, `one_step`, `difference_on_step`, `total_kept`,
//! `unmoved_value_changes`, `action_append`, `additive_is_action`,
//! `action_tells_paths_apart`, `lop_not_a_difference`, `PhaseCarrier.pow_add`,
//! `PhaseCarrier.pow_mod`, `pathPhase_eq_pow_action`, `pathPhase_append`,
//! `phase_of_action_mod`, `phase_kept`, `sign_of_path`, `int_turn_is_sign`,
//! `phase_forgets_action`.
//!
//! Legacy source: new, no legacy source (written from the Lean statements). The path type
//! and `duration` are those of `succession_paths.rs` (TFQ-0550, TFQ-0551).
//!
//! Supplied here as in the Lean module: the step relation, the per-step cost, the carrier
//! of phases and the unit phase. The mirror uses checked integer arithmetic.
//! Malformed paths and arithmetic outside the representation return `None`.

use super::succession_paths::{Path, WeightedGraph};

fn has_square_weights(graph: &WeightedGraph) -> bool {
    graph.weight.len() == graph.n && graph.weight.iter().all(|row| row.len() == graph.n)
}

/// Lean `Relabel`: `map` sends every step of `from` to a step of `to`.
pub fn is_relabel(from: &WeightedGraph, to: &WeightedGraph, map: &[usize]) -> bool {
    has_square_weights(from)
        && has_square_weights(to)
        && map.len() == from.n
        && map.iter().all(|&v| v < to.n)
        && (0..from.n).all(|a| {
            (0..from.n).all(|b| from.weight[a][b].is_none() || to.weight[map[a]][map[b]].is_some())
        })
}

/// Push a vertex sequence along a supplied map. Validate graph preservation
/// with `is_relabel` when interpreting the result as a path in another graph.
pub fn push(map: &[usize], p: &[usize]) -> Option<Path> {
    if p.is_empty() {
        return None;
    }
    p.iter().map(|&v| map.get(v).copied()).collect()
}

/// Pull the target weights back along a step-preserving map.
pub fn pull(from: &WeightedGraph, to: &WeightedGraph, map: &[usize]) -> Option<WeightedGraph> {
    if !is_relabel(from, to, map) {
        return None;
    }
    let mut g = from.clone();
    for a in 0..from.n {
        for b in 0..from.n {
            if g.weight[a][b].is_some() {
                g.weight[a][b] = to.weight[map[a]][map[b]];
            }
        }
    }
    Some(g)
}

fn path_weights<'a>(
    g: &'a WeightedGraph,
    p: &'a [usize],
) -> Option<impl DoubleEndedIterator<Item = Option<i128>> + 'a> {
    if p.is_empty() || p.iter().any(|&v| v >= g.n) {
        return None;
    }
    Some(p.windows(2).map(|w| *g.weight.get(w[0])?.get(w[1])?))
}

/// Sum the step costs when every edge exists and each partial sum fits in `i128`.
pub fn action(g: &WeightedGraph, p: &[usize]) -> Option<i128> {
    path_weights(g, p)?.try_fold(0i128, |sum, cost| sum.checked_add(cost?))
}

/// A bounded implementation of a phase carrier with a unit.
/// Multiplication returns `None` when its arithmetic exceeds the representation.
pub trait PhaseCarrier: Clone + PartialEq + std::fmt::Debug {
    fn one() -> Self;
    fn checked_mul(&self, other: &Self) -> Option<Self>;
}

impl PhaseCarrier for i128 {
    fn one() -> Self {
        1
    }

    fn checked_mul(&self, other: &Self) -> Option<Self> {
        i128::checked_mul(*self, *other)
    }
}

/// Gaussian integers `re + im i` under multiplication.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Gauss {
    pub re: i128,
    pub im: i128,
}

impl PhaseCarrier for Gauss {
    fn one() -> Self {
        Gauss { re: 1, im: 0 }
    }

    fn checked_mul(&self, other: &Self) -> Option<Self> {
        let re = self
            .re
            .checked_mul(other.re)?
            .checked_sub(self.im.checked_mul(other.im)?)?;
        let im = self
            .re
            .checked_mul(other.im)?
            .checked_add(self.im.checked_mul(other.re)?)?;
        Some(Self { re, im })
    }
}

/// Turns of `1/N` represented by residues modulo a positive `N`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Turn<const N: u64>(u64);

impl<const N: u64> Turn<N> {
    pub fn new(value: u64) -> Self {
        const { assert!(N > 0, "the modulus must be positive") };
        Self(value % N)
    }
}

impl<const N: u64> PhaseCarrier for Turn<N> {
    fn one() -> Self {
        Self::new(0)
    }

    fn checked_mul(&self, other: &Self) -> Option<Self> {
        let sum = u128::from(self.0) + u128::from(other.0);
        Some(Self((sum % u128::from(N)) as u64))
    }
}

/// Raise a phase to a natural power using checked multiplication.
pub fn pow<G: PhaseCarrier>(z: &G, mut n: u64) -> Option<G> {
    let mut result = G::one();
    let mut base = z.clone();
    while n != 0 {
        if n & 1 != 0 {
            result = base.checked_mul(&result)?;
        }
        n >>= 1;
        if n != 0 {
            base = base.checked_mul(&base)?;
        }
    }
    Some(result)
}

/// Multiply the step phases in path order. Every cost must fit in `u64`
/// and the carrier's checked products must succeed.
pub fn path_phase<G: PhaseCarrier>(g: &WeightedGraph, z: &G, p: &[usize]) -> Option<G> {
    path_weights(g, p)?.rev().try_fold(G::one(), |acc, cost| {
        let cost = u64::try_from(cost?).ok()?;
        pow(z, cost)?.checked_mul(&acc)
    })
}

#[cfg(test)]
mod tests {
    use super::super::succession_paths::append;
    use super::*;

    /// Every step relation on `0..n` as an edge mask, with the cost of edge `(a, b)` given
    /// by `cost(a, b)`.
    fn graph(n: usize, mask: u32, cost: impl Fn(usize, usize) -> i128) -> WeightedGraph {
        let mut edges = Vec::new();
        for a in 0..n {
            for b in 0..n {
                if mask >> (a * n + b) & 1 == 1 {
                    edges.push((a, b, cost(a, b)));
                }
            }
        }
        WeightedGraph::new(n, &edges)
    }

    fn maps(n: usize, m: usize) -> Vec<Vec<usize>> {
        let mut out = vec![vec![]];
        for _ in 0..n {
            out = out
                .iter()
                .flat_map(|f| (0..m).map(move |v| [f.clone(), vec![v]].concat()))
                .collect();
        }
        out
    }

    /// Complete graphs on `0..n` with every cost table over `0..=top` (base `top + 1`).
    fn complete_tables(n: usize, top: i128) -> Vec<WeightedGraph> {
        let base = (top + 1) as u64;
        let cells = (n * n) as u32;
        (0..base.pow(cells))
            .map(|code| {
                graph(n, (1u32 << cells) - 1, |a, b| {
                    ((code / base.pow((a * n + b) as u32)) % base) as i128
                })
            })
            .collect()
    }

    const TABLES3: [[i128; 9]; 4] = [
        [0, 1, 2, 3, 4, 5, 6, 7, 8],
        [5, -3, 2, 0, 7, -1, 4, 4, -6],
        [1, 1, 1, 1, 1, 1, 1, 1, 1],
        [0, 1, 0, 0, 0, 1, 1, 0, 0],
    ];

    #[test]
    fn pairing_invariant_all_relations_and_maps() {
        // pairing_invariant and pull_difference on every step relation on 3 points
        // (512), every map into the complete graph on 3 points (27), four value tables,
        // every path of at most 4 steps.
        let mut checked = 0u64;
        for table in TABLES3 {
            let to = graph(3, 0x1ff, |a, b| table[a * 3 + b]);
            for mask in 0..512u32 {
                let from = graph(3, mask, |_, _| 0);
                for map in maps(3, 3) {
                    assert!(is_relabel(&from, &to, &map));
                    let back = pull(&from, &to, &map).unwrap();
                    for p in from.paths(4) {
                        assert_eq!(
                            action(&to, &push(&map, &p).unwrap()).unwrap(),
                            action(&back, &p).unwrap()
                        );
                        checked += 1;
                    }
                }
            }
        }
        assert_eq!(checked, 4 * 27 * path_total());
        // pull of a difference is the difference of the pullback, on the complete graph.
        let complete = graph(3, 0x1ff, |_, _| 0);
        for f in [[0i128, 5, -2], [3, 3, 3], [-7, 1, 4]] {
            for map in maps(3, 3) {
                let pulled = pull(&complete, &complete.with_potential(&f), &map).unwrap();
                let g: Vec<i128> = map.iter().map(|&v| f[v]).collect();
                assert_eq!(pulled.weight, complete.with_potential(&g).weight);
            }
        }
    }

    /// The number of paths of at most 4 steps summed over all 512 step relations on 3 points,
    /// counted by a rule that does not build the paths: sum of entries of `A^k`, `k = 0..=4`.
    fn path_total() -> u64 {
        let mut total = 0u64;
        for mask in 0..512u32 {
            let a: Vec<Vec<u64>> = (0..3)
                .map(|i| (0..3).map(|j| (mask >> (i * 3 + j) & 1) as u64).collect())
                .collect();
            let mut power = vec![vec![1u64, 0, 0], vec![0, 1, 0], vec![0, 0, 1]];
            for _ in 0..=4 {
                total += power.iter().flatten().sum::<u64>();
                power = (0..3)
                    .map(|i| {
                        (0..3)
                            .map(|j| (0..3).map(|k| power[i][k] * a[k][j]).sum())
                            .collect()
                    })
                    .collect();
            }
        }
        total
    }

    #[test]
    fn unmoved_value_changes_and_total_kept() {
        // On the complete graph on 2 points, every cost table over 0..=2 (81) and every map
        // (4): when the map keeps every per-step value every path total is kept
        // (total_kept); the Lean fixture (flip, cost 1 on (0, 1) only) changes the total.
        let (mut kept, mut changed) = (0u64, 0u64);
        for g in complete_tables(2, 2) {
            for map in maps(2, 2) {
                let keeps =
                    (0..2).all(|a| (0..2).all(|b| g.weight[map[a]][map[b]] == g.weight[a][b]));
                let same = g
                    .paths(4)
                    .iter()
                    .all(|p| action(&g, &push(&map, p).unwrap()) == action(&g, p));
                if keeps {
                    assert!(same);
                    kept += 1;
                } else {
                    // a single step already shows the change
                    assert!(!same);
                    changed += 1;
                }
            }
        }
        // the identity keeps all 81 tables; the flip keeps those with w00 = w11 and
        // w01 = w10 (9); a constant map keeps only constant tables (3 each).
        assert_eq!((kept, changed), (81 + 9 + 3 + 3, 4 * 81 - 96));
        let lop = WeightedGraph::new(2, &[(0, 0, 0), (0, 1, 1), (1, 0, 0), (1, 1, 0)]);
        assert_eq!(lop.duration(&[0, 1]), Some(1));
        assert_eq!(action(&lop, &push(&[1, 0], &[0, 1]).unwrap()), Some(0));
    }

    #[test]
    fn action_adds_and_is_fixed_by_its_steps() {
        // action_append on every composable pair of paths of at most 3 steps, every cost
        // table over 0..=2 on the complete graph on 2 points; one_step; and a control:
        // the square of the step count is zero on empty paths and does not add.
        let mut pairs = 0u64;
        for g in complete_tables(2, 2) {
            let paths = g.paths(3);
            for p in &paths {
                for q in &paths {
                    if let Some(pq) = append(p, q) {
                        assert_eq!(
                            action(&g, &pq),
                            Some(action(&g, p).unwrap() + action(&g, q).unwrap())
                        );
                        pairs += 1;
                    }
                }
            }
            for a in 0..2 {
                for b in 0..2 {
                    assert_eq!(action(&g, &[a, b]), g.weight[a][b]);
                }
                assert_eq!(action(&g, &[a]), Some(0));
            }
        }
        // 30 paths of at most 3 steps, 15 ending at each point and 15 starting at each.
        assert_eq!(pairs, 81 * 2 * 15 * 15);
        let squared = |p: &[usize]| ((p.len() - 1) * (p.len() - 1)) as i128;
        assert_eq!(squared(&[0]), 0);
        assert_ne!(squared(&[0, 1, 0]), squared(&[0, 1]) + squared(&[1, 0]));
    }

    #[test]
    fn action_tells_paths_apart() {
        // action_tells_paths_apart, lop_not_a_difference: actions 1 and 2 between the same
        // ends; no potential on 2 points in -8..=8 has these step values.
        let lop = WeightedGraph::new(2, &[(0, 0, 0), (0, 1, 1), (1, 0, 0), (1, 1, 0)]);
        assert_eq!(action(&lop, &[0, 1]), Some(1));
        assert_eq!(action(&lop, &[0, 1, 0, 1]), Some(2));
        for f0 in -8..=8i128 {
            for f1 in -8..=8i128 {
                assert_ne!(lop.with_potential(&[f0, f1]).weight, lop.weight);
            }
        }
        // an exact cost gives both paths one total
        let exact = lop.with_potential(&[3, -5]);
        assert_eq!(action(&exact, &[0, 1]), action(&exact, &[0, 1, 0, 1]));
    }

    fn phase_laws<G: PhaseCarrier>(z: G, turn: Option<u64>) -> u64 {
        let mut checked = 0u64;
        for g in complete_tables(2, 2) {
            let paths = g.paths(3);
            for p in &paths {
                let s = u64::try_from(action(&g, p).unwrap()).unwrap();
                let ph = path_phase(&g, &z, p).unwrap();
                // pathPhase_eq_pow_action
                assert_eq!(Some(ph.clone()), pow(&z, s));
                // phase_of_action_mod, through pow_mod
                if let Some(n) = turn {
                    assert_eq!(Some(ph.clone()), pow(&z, s % n));
                }
                for q in &paths {
                    if let Some(pq) = append(p, q) {
                        // pathPhase_append
                        assert_eq!(
                            path_phase(&g, &z, &pq).unwrap(),
                            ph.checked_mul(&path_phase(&g, &z, q).unwrap()).unwrap()
                        );
                        checked += 1;
                    }
                }
            }
        }
        checked
    }

    #[test]
    fn phase_is_the_unit_phase_to_the_action() {
        let expected = 81 * 2 * 15 * 15;
        assert_eq!(phase_laws(-1i128, Some(2)), expected);
        assert_eq!(phase_laws(1i128, Some(1)), expected);
        assert_eq!(phase_laws(3i128, None), expected);
        assert_eq!(phase_laws(Gauss { re: 0, im: 1 }, Some(4)), expected);
        assert_eq!(phase_laws(Gauss { re: 1, im: 2 }, None), expected);
        assert_eq!(phase_laws(Turn::<3>::new(1), Some(3)), expected);
        assert_eq!(phase_laws(Turn::<12>::new(1), Some(12)), expected);
        assert_eq!(phase_laws(Turn::<12>::new(5), Some(12)), expected);
        // pow_add on a grid
        for m in 0..12u64 {
            for n in 0..12u64 {
                let z = Turn::<12>::new(7);
                assert_eq!(
                    pow(&z, m + n),
                    pow(&z, m).unwrap().checked_mul(&pow(&z, n).unwrap())
                );
                assert_eq!(
                    pow(&3i128, m + n),
                    pow(&3i128, m).unwrap().checked_mul(pow(&3i128, n).unwrap())
                );
            }
        }
    }

    #[test]
    fn path_action_refuses_invalid_input_and_overflow() {
        let g = WeightedGraph::new(2, &[(0, 1, i128::MAX), (1, 0, 1)]);
        let no_steps = WeightedGraph::new(2, &[]);
        let malformed = WeightedGraph {
            n: 2,
            weight: vec![vec![Some(1)]],
        };

        assert_eq!(push(&[0, 1], &[]), None);
        assert_eq!(push(&[0, 1], &[0, 2]), None);
        assert!(pull(&g, &no_steps, &[0, 1]).is_none());
        assert!(pull(&malformed, &g, &[0, 1]).is_none());
        assert_eq!(action(&g, &[2]), None);
        assert_eq!(action(&g, &[0, 2]), None);
        assert_eq!(action(&g, &[0, 0]), None);
        assert_eq!(action(&malformed, &[0, 1]), None);
        assert_eq!(action(&g, &[0, 1, 0]), None);
        assert_eq!(action(&g, &[0, 1]), Some(i128::MAX));
        assert_eq!(path_phase(&g, &1i128, &[2]), None);
        assert_eq!(path_phase(&g, &1i128, &[0, 1]), None);
        assert_eq!(
            path_phase(&WeightedGraph::new(1, &[(0, 0, -1)]), &1i128, &[0, 0]),
            None
        );
        assert_eq!(pow(&i128::MAX, 2), None);
        assert_eq!(
            pow(
                &Gauss {
                    re: i128::MAX,
                    im: 1
                },
                2
            ),
            None
        );
        assert_eq!(pow(&-1i128, u64::MAX), Some(-1));

        type LargeTurn = Turn<{ u64::MAX }>;
        assert_eq!(LargeTurn::new(u64::MAX), LargeTurn::one());
        assert_eq!(
            LargeTurn::new(u64::MAX - 1).checked_mul(&LargeTurn::new(u64::MAX - 1)),
            Some(LargeTurn::new(u64::MAX - 2))
        );
    }

    #[test]
    fn sign_and_the_integers() {
        // sign_of_path: parity of the action; phase_kept under the flip on a flip-invariant
        // table; int_turn_is_sign on z in -40..=40, n in 1..=12; phase_forgets_action.
        for g in complete_tables(2, 2) {
            let invariant = g.weight[0][0] == g.weight[1][1] && g.weight[0][1] == g.weight[1][0];
            for p in g.paths(4) {
                let s = action(&g, &p).unwrap();
                assert_eq!(
                    path_phase(&g, &-1i128, &p),
                    Some(if s % 2 == 0 { 1 } else { -1 })
                );
                if invariant {
                    assert_eq!(
                        path_phase(&g, &-1i128, &push(&[1, 0], &p).unwrap()),
                        path_phase(&g, &-1i128, &p)
                    );
                }
            }
        }
        let mut with_turn = Vec::new();
        for z in -40..=40i128 {
            for n in 1..=12u64 {
                if pow(&z, n).expect("bounded integer powers fit in i128") == 1
                    && !with_turn.contains(&z)
                {
                    with_turn.push(z);
                }
            }
        }
        assert_eq!(with_turn, vec![-1, 1]);
        assert_eq!(pow(&-1i128, 0), pow(&-1i128, 2));
        // outside the integers a fourth root exists: the carrier is an input
        assert_eq!(pow(&Gauss { re: 0, im: 1 }, 4), Some(Gauss::one()));
        assert_ne!(pow(&Gauss { re: 0, im: 1 }, 2).unwrap(), Gauss::one());
    }
}
