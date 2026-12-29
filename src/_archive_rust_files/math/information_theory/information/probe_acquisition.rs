//! DER-122, DER-171. Probe acquisition: the exact n(n-1)/2 worst-case cost.
//!
//! Lean module mirrored: `WitnessedDifference.ProbeAcquisition`
//! (`fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean`): `runP`, `mergeAct`, `allPairs`,
//! `allPairs_length`, `uncovered_pair`, `lower_bound`, `run_complete`, `sameT_full`,
//! `complete_table_acquires`, `acquisition_cost_exact`, `fixed_family_cheap`,
//! `empty_transcript_fixes_nothing`, `promised_count_refuted`.
//! DER-171 mirrors the bounded census of `scripts/check_probe_acquisition_census.py`
//! (path (i), memoised minimax over sets of still-consistent partitions), here for n <= 5.
//!
//! Legacy source: new, no legacy Rust source. The Lean module reconstructs
//! 19L57G1@217130a61a1c591d42f746f7508ffa27b6f7b03b
//! `research/actor_institution/lean/ResearchActorInstitution/Acquisition.lean`; this file is
//! written from the Omega Lean module and the census script, not from the legacy tree.
//!
//! Minimum (task, comparison class, cost measure). Task: for every actor `p` on `0..n-1`,
//! fix which pairs `p` treats as the same. Comparison class: adaptive pair-equality probe
//! protocols (next probe chosen from the transcript so far). Cost measure: number of probes
//! asked, worst case over actors. The value is n(n-1)/2.
//!
//! This is a mechanised mirror on finite instances (an operational specification run on
//! fixtures), not a proof of the statement for every n and every protocol.

use std::collections::HashMap;

/// One transcript entry: the probe `(x, y)` and the answer "same".
pub type Entry = (usize, usize, bool);
/// A transcript (Lean `Tr`).
pub type Transcript = Vec<Entry>;

/// Lean `answer`.
pub fn answer(p: &dyn Fn(usize) -> usize, pr: (usize, usize)) -> Entry {
    (pr.0, pr.1, p(pr.0) == p(pr.1))
}

/// Lean `runP`: run protocol `pol` against actor `p` for `k` steps.
pub fn run_p(
    pol: &dyn Fn(&Transcript) -> Option<(usize, usize)>,
    p: &dyn Fn(usize) -> usize,
    k: usize,
) -> Transcript {
    let mut t = Transcript::new();
    for _ in 0..k {
        if let Some(pr) = pol(&t) {
            t.push(answer(p, pr));
        }
    }
    t
}

/// Lean `asked`: was the unordered pair `{x, y}` probed.
pub fn asked(t: &Transcript, x: usize, y: usize) -> bool {
    t.iter().any(|e| (e.0 == x && e.1 == y) || (e.0 == y && e.1 == x))
}

/// Lean `mergeAct x y`: the identity actor with `y` sent to `x`.
pub fn merge_act(x: usize, y: usize) -> impl Fn(usize) -> usize {
    move |z| if z == y { x } else { z }
}

/// Lean `allPairs n`: the pairs `(a, b)` with `a < b < n`, in the Lean order.
pub fn all_pairs(n: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for b in 0..n {
        for a in 0..b {
            out.push((a, b));
        }
    }
    out
}

/// Lean `uncovered_pair`: the first pair of `allPairs n` the transcript did not ask.
/// `Some` whenever the transcript is shorter than `allPairs n`.
pub fn uncovered_pair(n: usize, t: &Transcript) -> Option<(usize, usize)> {
    all_pairs(n).into_iter().find(|&(x, y)| !asked(t, x, y))
}

/// Lean `scripted L`: ask the listed pairs in order, then stop.
pub fn scripted(l: Vec<(usize, usize)>) -> impl Fn(&Transcript) -> Option<(usize, usize)> {
    move |t| l.get(t.len()).copied()
}

/// Lean `sameT`: the verdict read off a transcript.
pub fn same_t(t: &Transcript, a: usize, b: usize) -> bool {
    a == b || t.iter().any(|e| ((e.0 == a && e.1 == b) || (e.0 == b && e.1 == a)) && e.2)
}

/// Lean `Sharp n E p`.
pub fn sharp(n: usize, e: &dyn Fn(usize, usize) -> bool, p: &dyn Fn(usize) -> usize) -> bool {
    (0..n).all(|x| (0..n).all(|y| e(x, y) == (p(x) == p(y))))
}

/// Lean `lower_bound`, as a computed witness: if the run against the identity actor is
/// shorter than `allPairs n`, returns `(x, y)` with `x < y < n` such that the merge actor
/// `mergeAct x y` yields the same transcript.
pub fn lower_bound_witness(
    n: usize,
    pol: &dyn Fn(&Transcript) -> Option<(usize, usize)>,
    k: usize,
) -> Option<(usize, usize)> {
    let id = |z: usize| z;
    let t = run_p(pol, &id, k);
    let (x, y) = uncovered_pair(n, &t)?;
    let m = merge_act(x, y);
    if run_p(pol, &m, k) == t { Some((x, y)) } else { None }
}

/// Lean `promisedCount n N = N(N-1)/2 + (n-N)(N-1)` (truncated subtraction).
pub fn promised_count(n: usize, nn: usize) -> usize {
    nn * nn.saturating_sub(1) / 2 + n.saturating_sub(nn) * nn.saturating_sub(1)
}

/// All set partitions of `0..n` as restricted-growth strings.
pub fn partitions(n: usize) -> Vec<Vec<usize>> {
    fn go(i: usize, n: usize, cur: &mut Vec<usize>, max: usize, out: &mut Vec<Vec<usize>>) {
        if i == n {
            out.push(cur.clone());
            return;
        }
        for c in 0..=max {
            cur.push(c);
            go(i + 1, n, cur, if c == max { max + 1 } else { max }, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    go(0, n, &mut Vec::new(), 0, &mut out);
    out
}

/// Number of classes of a partition.
pub fn class_count(p: &[usize]) -> usize {
    p.iter().copied().max().map_or(0, |m| m + 1)
}

/// DER-171: exact game value. Task: determine the partition within the family `members`
/// (a bitmask over `partitions(n)`, at most 64 members). Comparison class: adaptive
/// pair-equality probe strategies. Cost measure: probes, worst case over the family.
pub fn game_value(n: usize, members: u64) -> u32 {
    let ps = partitions(n);
    assert!(ps.len() <= 64, "family too large for the u64 mask (n <= 5)");
    let pairs = all_pairs(n);
    let same: Vec<u64> = pairs
        .iter()
        .map(|&(a, b)| {
            ps.iter().enumerate().fold(0u64, |m, (i, p)| if p[a] == p[b] { m | (1 << i) } else { m })
        })
        .collect();
    fn val(s: u64, same: &[u64], memo: &mut HashMap<u64, u32>) -> u32 {
        if s.count_ones() <= 1 {
            return 0;
        }
        if let Some(&v) = memo.get(&s) {
            return v;
        }
        let mut best = u32::MAX;
        for &m in same {
            let (a, b) = (s & m, s & !m);
            if a == 0 || b == 0 {
                continue;
            }
            let v = 1 + val(a, same, memo).max(val(b, same, memo));
            best = best.min(v);
        }
        memo.insert(s, best);
        best
    }
    val(members, &same, &mut HashMap::new())
}

/// Bitmask of the partitions of `0..n` satisfying `keep` on the class count.
pub fn family(n: usize, keep: &dyn Fn(usize) -> bool) -> u64 {
    partitions(n)
        .iter()
        .enumerate()
        .fold(0u64, |m, (i, p)| if keep(class_count(p)) { m | (1 << i) } else { m })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_pairs_length() {
        // allPairs_length: 2 * |allPairs n| = n (n - 1).
        for n in 0..12 {
            assert_eq!(2 * all_pairs(n).len(), n * n.saturating_sub(1));
        }
        assert_eq!(all_pairs(3), vec![(0, 1), (0, 2), (1, 2)]);
    }

    #[test]
    fn lower_bound_on_scripted_protocols() {
        // lower_bound / no_acquisition_in_fewer_steps on every scripted protocol that asks
        // the complete table less one pair, n <= 5.
        for n in 2..=5 {
            let full = all_pairs(n);
            for skip in 0..full.len() {
                let mut l = full.clone();
                l.remove(skip);
                let k = l.len();
                let pol = scripted(l);
                let (x, y) = lower_bound_witness(n, &pol, k).expect("merge adversary");
                assert!(x < y && y < n);
                // the identity and the merge actor share a transcript but differ on (x, y)
                let id = |z: usize| z;
                let m = merge_act(x, y);
                let t = run_p(&pol, &id, k);
                assert_eq!(t, run_p(&pol, &m, k));
                let verdict = |a: usize, b: usize| same_t(&t, a, b);
                assert!(!(sharp(n, &verdict, &id) && sharp(n, &verdict, &m)));
            }
        }
    }

    #[test]
    fn lower_bound_instance() {
        // lower_bound_instance: zero steps of probe01 are shorter than allPairs 2.
        let probe01 = |_: &Transcript| Some((0usize, 1usize));
        let id = |z: usize| z;
        assert!(run_p(&probe01, &id, 0).len() < all_pairs(2).len());
        assert_eq!(lower_bound_witness(2, &probe01, 0), Some((0, 1)));
    }

    #[test]
    fn complete_table_acquires() {
        // complete_table_acquires: on every actor 0..n -> 0..n (n <= 4) the complete table
        // read through sameT is sharp.
        for n in 0..=4usize {
            let total = n.pow(n as u32).max(1);
            for code in 0..total {
                let img: Vec<usize> = (0..n)
                    .scan(code, |c, _| {
                        let d = *c % n;
                        *c /= n;
                        Some(d)
                    })
                    .collect();
                let p = |z: usize| img.get(z).copied().unwrap_or(z);
                let pol = scripted(all_pairs(n));
                let t = run_p(&pol, &p, all_pairs(n).len());
                assert_eq!(t.len(), all_pairs(n).len());
                assert!(sharp(n, &|a, b| same_t(&t, a, b), &p));
            }
        }
    }

    #[test]
    fn fixed_family_cheap() {
        // fixed_family_cheap: one probe separates the identity from mergeAct 0 1 at n = 2.
        let probe01 = |_: &Transcript| Some((0usize, 1usize));
        let id = |z: usize| z;
        let m = merge_act(0, 1);
        let (t1, t2) = (run_p(&probe01, &id, 1), run_p(&probe01, &m, 1));
        assert!(sharp(2, &|a, b| same_t(&t1, a, b), &id));
        assert!(sharp(2, &|a, b| same_t(&t2, a, b), &m));
        assert_ne!(t1, t2);
    }

    #[test]
    fn promised_count_refuted() {
        // promised_count_refuted: the promised count at n = N = 2 is 1, yet the one-member
        // family "exactly 2 classes on 2 points" needs 0 probes.
        assert_eq!(promised_count(2, 2), 1);
        assert_eq!(game_value(2, family(2, &|c| c == 2)), 0);
    }

    #[test]
    fn census_all_partitions() {
        // DER-171: family of all partitions, values 0,1,3,6,10 for n = 1..5 (= n(n-1)/2).
        // n = 6 (203 partitions) exceeds the u64 mask and is not run here.
        assert_eq!(partitions(5).len(), 52);
        for (n, want) in [(1usize, 0u32), (2, 1), (3, 3), (4, 6), (5, 10)] {
            assert_eq!(game_value(n, family(n, &|_| true)), want);
            assert_eq!(want as usize, n * (n - 1) / 2);
        }
    }

    #[test]
    fn census_exactly_and_at_most() {
        // DER-171 finite observations at n <= 5: exactly-N is 0 on the diagonal and the
        // promised count off it; at-most-N equals the promised count in every cell.
        for n in 1..=5usize {
            for nn in 1..=n {
                let exact = game_value(n, family(n, &|c| c == nn));
                let want = if nn == n { 0 } else { promised_count(n, nn) as u32 };
                assert_eq!(exact, want, "exactly n={n} N={nn}");
                let at_most = game_value(n, family(n, &|c| c <= nn));
                assert_eq!(at_most, promised_count(n, nn) as u32, "at most n={n} N={nn}");
            }
        }
    }

    #[test]
    fn empty_transcript_fixes_nothing() {
        // empty_transcript_fixes_nothing: with no probe both partitions of 2 points remain.
        assert_eq!(game_value(2, family(2, &|_| true)), 1);
        assert_eq!(uncovered_pair(2, &Vec::new()), Some((0, 1)));
    }
}
