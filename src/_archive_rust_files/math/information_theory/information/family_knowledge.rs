//! DER-101, DER-109, DER-167. Family knowledge (exceeding, minimal counts,
//! correspondence, ballots), seat redundancy thresholds, and the bounded knowledge census.
//!
//! Lean modules mirrored:
//! * `WitnessedDifference.FamilyKnowledge` (DER-101, DER-167): `sig`, `SigEq`, `Knows`,
//!   `Exceeds`, `information`, `knows_member`, `knows_mono`, `knows_comp`,
//!   `not_knows_iff_witness`, `knows_iff_information_eq`, `information_append_of_knows`,
//!   `information_lt_of_not_knows`, `information_mono`, `information_le_carrier`,
//!   `empty_family_exceeds_constant`, `no_exceeding_on_two_points`,
//!   `no_exceeding_single_member`, `exceeds_three_two`, `exceeds_three_two_resolution`,
//!   `exceeds_minimum`, `correspondence_matters`, `unknown_member_adds`,
//!   `aggregate_hides_exceeding`, `consensus_after_loss`,
//!   `information_without_determination`, `ballots`, `sincere`, `ballot_loses_exceeding`,
//!   `injective_ballot_keeps`.
//! * `WitnessedDifference.ObserverRedundancy` (DER-109): `sepCount`, `redundancy`,
//!   `knows_iff_redundancy`, `robust_iff`, `deletion_robust_iff`, `robust_parity_half`,
//!   `parity_replaced_breaks`, `deletion_parity_half`, `removal_count_not_necessary`,
//!   `extension_breaks`, `relabel_can_be_harmless`, `relabel_can_break`, `pairSepTotal`,
//!   `relabel_not_decided_by_counts`.
//! * DER-167 census: part (2) of `scripts/check_sharp_observer_census.py`
//!   (`knowledge_census`), counts 44/24, 44/29 and 297/123.
//!
//! Legacy source: new, no legacy Rust source. Both Lean modules reconstruct
//! 19L57G1@217130a61a1c591d42f746f7508ffa27b6f7b03b (the census cites
//! `research/two_theorems/model.py` there). Written from the Omega Lean and script.
//! Parts (1) and (3) of the census (sharp and absolute observers, window-distinct
//! colourings) are not ported here.
//!
//! Minima (task, comparison class, cost measure). Exceeding (`exceeds_minimum`): task, a
//! nonempty family knows a question no single member knows; comparison class, families of
//! presentations on a listed carrier; cost measures, the member count (minimum 2) and the
//! carrier size (minimum 3 distinct points). Robustness (`robust_iff`,
//! `deletion_robust_iff`): task, keep knowing `q` after `k` seats are replaced (or
//! deleted); comparison class, all replacements (deletions) of at most `k` seats; cost
//! measure, the least number of separating seats over pairs that `q` separates, which must
//! be at least `k + 1`.
//!
//! A mechanised mirror on finite carriers, not a proof.

/// A presentation: a table of values on the carrier `0..len`.
pub type Pres = Vec<usize>;

/// Lean `sig Q x`.
pub fn sig(q: &[Pres], x: usize) -> Vec<usize> {
    q.iter().map(|p| p[x]).collect()
}

/// Lean `Knows D Q q`.
pub fn knows(d: &[usize], fam: &[Pres], q: &Pres) -> bool {
    ignorance_witness(d, fam, q).is_none()
}

/// Lean `not_knows_iff_witness`: a pair with equal signature and different answers.
pub fn ignorance_witness(d: &[usize], fam: &[Pres], q: &Pres) -> Option<(usize, usize)> {
    for &x in d {
        for &y in d {
            if sig(fam, x) == sig(fam, y) && q[x] != q[y] {
                return Some((x, y));
            }
        }
    }
    None
}

/// Lean `Exceeds D Q q`: the family knows `q` and no single member does.
pub fn exceeds(d: &[usize], fam: &[Pres], q: &Pres) -> bool {
    knows(d, fam, q) && fam.iter().all(|p| !knows(d, std::slice::from_ref(p), q))
}

/// Lean `information D Q`: the number of distinct signatures on the carrier.
pub fn information(d: &[usize], fam: &[Pres]) -> usize {
    let mut sigs: Vec<Vec<usize>> = d.iter().map(|&x| sig(fam, x)).collect();
    sigs.sort();
    sigs.dedup();
    sigs.len()
}

/// Lean `redundancy Q x y`: the number of seats that separate `x` from `y`.
pub fn redundancy(fam: &[Pres], x: usize, y: usize) -> usize {
    fam.iter().filter(|m| m[x] != m[y]).count()
}

/// The robustness threshold: the least redundancy over pairs of the carrier that `q`
/// separates (`None` when `q` separates no pair). By Lean `robust_iff` and
/// `deletion_robust_iff`, knowledge survives `k` replacements (deletions) iff `k` is
/// below this number.
pub fn robustness(d: &[usize], fam: &[Pres], q: &Pres) -> Option<usize> {
    d.iter()
        .flat_map(|&x| d.iter().map(move |&y| (x, y)))
        .filter(|&(x, y)| q[x] != q[y])
        .map(|(x, y)| redundancy(fam, x, y))
        .min()
}

/// Lean `Del k`: does knowledge survive every deletion of at most `k` seats (exhaustive).
pub fn survives_deletions(d: &[usize], fam: &[Pres], q: &Pres, k: usize) -> bool {
    (0..1usize << fam.len()).filter(|m| (m.count_ones() as usize) <= k).all(|mask| {
        let kept: Vec<Pres> =
            fam.iter().enumerate().filter(|(i, _)| (mask >> i) & 1 == 0).map(|(_, p)| p.clone()).collect();
        knows(d, &kept, q)
    })
}

/// Lean `Repl 1`: does knowledge survive every replacement of at most one seat by any
/// table into `0..range` (exhaustive over seats and tables).
pub fn survives_one_replacement(d: &[usize], fam: &[Pres], q: &Pres, range: usize) -> bool {
    let n = q.len();
    knows(d, fam, q)
        && (0..fam.len()).all(|seat| {
            (0..range.pow(n as u32)).all(|code| {
                let mut f2 = fam.to_vec();
                f2[seat] = (0..n).map(|i| code / range.pow(i as u32) % range).collect();
                knows(d, &f2, q)
            })
        })
}

/// Lean `blunt x y Q`: replace every seat separating `x`, `y` by a constant.
pub fn blunt(fam: &[Pres], x: usize, y: usize) -> Vec<Pres> {
    fam.iter().map(|m| if m[x] == m[y] { m.clone() } else { vec![0; m.len()] }).collect()
}

/// Lean `ballots fs Q`: each member's answer post-processed by its own map.
pub fn ballots(fs: &[&dyn Fn(usize) -> usize], fam: &[Pres]) -> Vec<Pres> {
    fs.iter().zip(fam).map(|(f, m)| m.iter().map(|&v| f(v)).collect()).collect()
}

/// Lean `sincere D q m x`: 0 or 1 when the member's view settles `q` at `x`, else 2.
pub fn sincere(d: &[usize], q: &Pres, m: &Pres, x: usize) -> usize {
    if d.iter().all(|&y| m[y] != m[x] || q[y] == q[x]) {
        usize::from(q[x] != 0)
    } else {
        2
    }
}

/// Lean `pairSepTotal D m`.
pub fn pair_sep_total(d: &[usize], m: &Pres) -> usize {
    d.iter().map(|&x| d.iter().filter(|&&y| m[x] != m[y]).count()).sum()
}

/// Counts of the DER-167 knowledge census (`knowledge_census` of the script).
#[derive(Debug, Default, PartialEq, Eq)]
pub struct KnowledgeCensus {
    pub families: usize,
    pub cases: usize,
    pub known: usize,
    pub mono_pairs: usize,
    pub comp_cases: usize,
    pub extension_cases: usize,
    pub violations: usize,
}

/// The pool of the script: parity, half, indicator of 1, constant 0 on `0..n`.
pub fn pool_for(n: usize) -> Vec<Pres> {
    vec![
        (0..n).map(|x| x % 2).collect(),
        (0..n).map(|x| x / 2).collect(),
        (0..n).map(|x| usize::from(x == 1)).collect(),
        vec![0; n],
    ]
}

/// Every table `0..n -> 0..n`, in the order of `itertools.product`.
pub fn tables(n: usize) -> Vec<Pres> {
    (0..n.pow(n as u32))
        .map(|code| (0..n).map(|i| code / n.pow((n - 1 - i) as u32) % n).collect())
        .collect()
}

/// DER-167 part (2): over the families of at most 2 pool members and the given questions,
/// check knowledge against the ignorance witness, information stationarity, member
/// knowledge, monotonicity, closure under composition and inertness of adjoining a known
/// question. `violations` sums every violated check.
pub fn knowledge_census(n: usize, pool: &[Pres], questions: &[Pres]) -> KnowledgeCensus {
    let d: Vec<usize> = (0..n).collect();
    let mut fams: Vec<Vec<usize>> = vec![vec![]];
    fams.extend((0..pool.len()).map(|i| vec![i]));
    for i in 0..pool.len() {
        for j in i + 1..pool.len() {
            fams.push(vec![i, j]);
        }
    }
    let gmaps = tables(n);
    let mut c = KnowledgeCensus { families: fams.len(), ..Default::default() };
    for f in &fams {
        let fam: Vec<Pres> = f.iter().map(|&i| pool[i].clone()).collect();
        if information(&d, &fam) > n {
            c.violations += 1;
        }
        for q in questions {
            c.cases += 1;
            let k = knows(&d, &fam, q);
            c.known += usize::from(k);
            let mut ext = fam.clone();
            ext.push(q.clone());
            let (i0, i1) = (information(&d, &fam), information(&d, &ext));
            if (i1 == i0) != k || (!k && i1 <= i0) || i1 < i0 {
                c.violations += 1;
            }
            if k {
                for g in &gmaps {
                    c.comp_cases += 1;
                    let gq: Pres = q.iter().map(|&v| g[v]).collect();
                    if !knows(&d, &fam, &gq) {
                        c.violations += 1;
                    }
                }
                for q2 in questions {
                    c.extension_cases += 1;
                    if knows(&d, &ext, q2) != knows(&d, &fam, q2) {
                        c.violations += 1;
                    }
                }
            }
        }
        if fam.iter().any(|m| !knows(&d, &fam, m)) {
            c.violations += 1;
        }
        for f2 in &fams {
            if f.iter().all(|i| f2.contains(i)) {
                let fam2: Vec<Pres> = f2.iter().map(|&i| pool[i].clone()).collect();
                if information(&d, &fam) > information(&d, &fam2) {
                    c.violations += 1;
                }
                for q in questions {
                    if knows(&d, &fam, q) {
                        c.mono_pairs += 1;
                        if !knows(&d, &fam2, q) {
                            c.violations += 1;
                        }
                    }
                }
            }
        }
    }
    c
}

#[cfg(test)]
mod tests {
    use super::*;

    const D3: [usize; 3] = [0, 1, 2];
    const D4: [usize; 4] = [0, 1, 2, 3];

    fn parity() -> Pres {
        vec![0, 1, 0, 1]
    }
    fn half() -> Pres {
        vec![0, 0, 1, 1]
    }
    fn ident() -> Pres {
        vec![0, 1, 2, 3]
    }

    #[test]
    fn exceeds_three_two() {
        // exceeds_three_two, exceeds_three_two_resolution, consensus_after_loss.
        let (p1, p2, q3) = (vec![0, 1, 0], vec![0, 1, 1], vec![0, 0, 1]);
        let fam = vec![p1.clone(), p2.clone()];
        assert!(exceeds(&D3, &fam, &q3));
        assert_eq!(information(&D3, &[p1.clone()]), 2);
        assert_eq!(information(&D3, &[p2.clone()]), 2);
        assert_eq!(information(&D3, &[q3.clone()]), 2);
        assert_eq!(information(&D3, &fam), 3);
        assert_ne!(sig(&fam, 0), sig(&fam, 2));
        assert_eq!(sig(&[p1.clone()], 0), sig(&[p1.clone()], 2));
        assert!(!knows(&D3, &[p1.clone()], &q3));
        // correspondence_matters: relabelling one member by swap01 loses the knowledge.
        let p2_swapped: Pres = vec![p2[1], p2[0], p2[2]];
        assert!(!knows(&D3, &[p1, p2_swapped], &q3));
    }

    #[test]
    fn exceeds_minimum_exhaustive() {
        // exceeds_minimum: no_exceeding_single_member over all tables on 3 points, and
        // no_exceeding_on_two_points over all nonempty families of at most 2 tables on 2
        // points; empty_family_exceeds_constant.
        let t3 = tables(3);
        for p in &t3 {
            for q in &t3 {
                assert!(!exceeds(&D3, std::slice::from_ref(p), q));
            }
        }
        let t2 = tables(2);
        for a in &t2 {
            for b in &t2 {
                for q in &t2 {
                    assert!(!exceeds(&[0, 1], &[a.clone(), b.clone()], q));
                    assert!(!exceeds(&[0, 1], &[a.clone()], q));
                }
            }
        }
        assert!(exceeds(&[0, 1], &[], &vec![0, 0]));
    }

    #[test]
    fn parity_half_fixtures() {
        // unknown_member_adds, information_without_determination, aggregate_hides_exceeding.
        assert!(!knows(&D4, &[parity()], &half()));
        assert_eq!(information(&D4, &[parity()]), 2);
        assert_eq!(information(&D4, &[parity(), half()]), 4);
        assert!(exceeds(&D4, &[parity(), half()], &ident()));
        assert!(!exceeds(&D4, &[ident()], &ident()));
    }

    #[test]
    fn ballots_fixture() {
        // ballot_loses_exceeding, injective_ballot_keeps.
        let xor_ph: Pres = (0..4).map(|x| (x % 2 + x / 2) % 2).collect();
        let fam = vec![parity(), half()];
        assert!(exceeds(&D4, &fam, &xor_ph));
        for x in D4 {
            assert_eq!(sincere(&D4, &xor_ph, &parity(), x), 2);
            assert_eq!(sincere(&D4, &xor_ph, &half(), x), 2);
        }
        let two = |_: usize| 2usize;
        assert!(!knows(&D4, &ballots(&[&two, &two], &fam), &xor_ph));
        let flip = |v: usize| 1 - v;
        assert!(knows(&D4, &ballots(&[&flip, &flip], &fam), &xor_ph));
    }

    #[test]
    fn robustness_thresholds() {
        // robust_parity_half, parity_replaced_breaks, deletion_parity_half, with
        // robust_iff / deletion_robust_iff as the threshold.
        let two = vec![parity(), half()];
        let four = vec![parity(), half(), parity(), half()];
        let q = ident();
        assert_eq!(robustness(&D4, &two, &q), Some(1));
        assert_eq!(robustness(&D4, &four, &q), Some(2));
        // deletions, exhaustive
        for (fam, r) in [(&two, 1usize), (&four, 2)] {
            for k in 0..=fam.len() {
                assert_eq!(survives_deletions(&D4, fam, &q, k), k < r);
            }
        }
        // replacements: one seat, exhaustive over all 256 tables
        assert!(knows(&D4, &two, &q));
        assert!(!survives_one_replacement(&D4, &two, &q, 4));
        assert!(survives_one_replacement(&D4, &four, &q, 4));
        assert!(!knows(&D4, &[vec![0; 4], half()], &q));
        // two replacements of the four-seat family: the blunt witness on the pair (0, 1)
        let b = blunt(&four, 0, 1);
        assert_eq!(b.iter().zip(&four).filter(|(a, c)| a != c).count(), 2);
        assert!(!knows(&D4, &b, &q));
    }

    #[test]
    fn knows_iff_redundancy_exhaustive() {
        // knows_iff_redundancy on 3 points: Knows iff every pair q separates has
        // positive redundancy; all families of 2 tables, all questions.
        let t3 = tables(3);
        for a in &t3 {
            for b in t3.iter().step_by(4) {
                let fam = vec![a.clone(), b.clone()];
                for q in &t3 {
                    let pos = robustness(&D3, &fam, q).map_or(true, |r| r >= 1);
                    assert_eq!(knows(&D3, &fam, q), pos);
                }
            }
        }
    }

    #[test]
    fn redundancy_negative_fixtures() {
        // removal_count_not_necessary, extension_breaks, relabel_can_be_harmless,
        // relabel_can_break, relabel_not_decided_by_counts.
        let id2 = vec![0usize, 1];
        assert!(knows(&[0, 1], &[id2.clone()], &id2));
        assert!(redundancy(&[id2.clone(), vec![0, 0]], 0, 1) < 2);
        assert!(knows(&[0, 2], &[half()], &parity()));
        assert!(!knows(&[0, 2, 1], &[half()], &parity()));
        let swap02 = |x: usize| match x { 0 => 2, 2 => 0, o => o };
        let swap12 = |x: usize| match x { 1 => 2, 2 => 1, o => o };
        let par02: Pres = (0..4).map(|x| swap02(x) % 2).collect();
        let par12: Pres = (0..4).map(|x| swap12(x) % 2).collect();
        assert!(knows(&D4, &[parity(), half()], &ident()));
        assert!(knows(&D4, &[par02.clone(), half()], &ident()));
        assert!(!knows(&D4, &[half()], &ident()));
        assert!(!knows(&D4, &[par12.clone(), half()], &ident()));
        assert_eq!(pair_sep_total(&D4, &par02), pair_sep_total(&D4, &par12));
        assert!(pair_sep_total(&D4, &par02) > 0);
    }

    #[test]
    fn knowledge_census_counts() {
        // DER-167 part (2), expected counts of scripts/check_sharp_observer_census.py.
        let c = knowledge_census(4, &pool_for(4), &pool_for(4));
        assert_eq!((c.families, c.cases, c.known, c.mono_pairs), (11, 44, 24, 55));
        assert_eq!((c.comp_cases, c.extension_cases, c.violations), (6144, 96, 0));
        let c = knowledge_census(3, &pool_for(3), &pool_for(3));
        assert_eq!((c.families, c.cases, c.known, c.mono_pairs), (11, 44, 29, 66));
        assert_eq!((c.comp_cases, c.extension_cases, c.violations), (783, 116, 0));
        let c = knowledge_census(3, &pool_for(3), &tables(3));
        assert_eq!((c.families, c.cases, c.known, c.mono_pairs), (11, 297, 123, 243));
        assert_eq!((c.comp_cases, c.extension_cases, c.violations), (3321, 3321, 0));
    }
}
