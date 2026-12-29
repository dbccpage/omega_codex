//! DER-149 (H3V-ADDITIVE-REACH-CONTAINMENT).
//!
//! Lean module mirrored on finite instances:
//! `fm/lean/Math/WitnessedDifference/AdditiveReachContainment.lean` (`step_size`, `reach_size`,
//! `reach_length_unique`, `reach_antisymm`, `reach_no_return`, `step_contains`,
//! `reach_iff_contains`, `reach_iff_contains_size`, `exact_length`, `step4_size`,
//! `reach4_mult_le`, `reach4_iff_contains`, `exact_length4`, `contains4_iff_contains`,
//! `size_supp`, `reach4_iff_reach`, and the fixtures `third_example`, `counted_example`,
//! `not_simple_length_differs`, `loop_unreachable`, `dangling_unreachable`,
//! `loop_unreachable4`, `dangling_unreachable4`, `source_simple_needed`,
//! `big_term_unreachable`, `restricted_size_jump`).
//!
//! Legacy source: new, no legacy Rust source. The Lean module is itself a core-only
//! reconstruction of H3V7N5QF@e38945d `lean4/Third/Cost.lean`, `Fourth/Cost.lean`,
//! `Fourth/Contain.lean`, `Fourth/Compare.lean`; that repository was not read here.
//!
//! Carrier difference from the Lean: Lean states are functions on all of `Nat`; here a state
//! is a table on a finite grid `0..GRID` (`GRID = 6`, enough to hold the off-bound term 5 of
//! `gBig`). The bound `N` of the Lean is a separate parameter, as in the Lean.
//!
//! Minimum stated by the Lean (`exact_length`, `exact_length4`): task = reach `t` from `s`;
//! comparison class = additions-only step sequences; cost measure = number of steps.
//! `reach_exact` decides `Reach N s t n` by breadth-first enumeration of all step sequences of
//! length `n`. `reachable` decides `∃ n` by trying the single length the size law allows;
//! that reduction is the Lean theorem `reach_size`, which the tests also check step by step.
//! A mirror, not a proof.

use std::collections::BTreeSet;

/// Grid side for the finite tables.
pub const GRID: usize = 6;

/// Third-seed state `St`: term predicate, assertion predicate, two names.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct St {
    pub t: [bool; GRID],
    pub a: [[bool; GRID]; GRID],
    pub na: usize,
    pub nb: usize,
}

/// Counted-seed state `MSt`: term predicate, multiplicity function, two names.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct MSt {
    pub t: [bool; GRID],
    pub m: [[u32; GRID]; GRID],
    pub na: usize,
    pub nb: usize,
}

impl St {
    /// A state from a term list and an assertion list, with names `0` and `1`.
    pub fn new(terms: &[usize], assertions: &[(usize, usize)]) -> Self {
        let mut s = St { t: [false; GRID], a: [[false; GRID]; GRID], na: 0, nb: 1 };
        for &i in terms {
            s.t[i] = true;
        }
        for &(x, y) in assertions {
            s.a[x][y] = true;
        }
        s
    }

    /// `size N s`: terms below `N` plus assertions on the `N × N` grid.
    pub fn size(&self, n: usize) -> usize {
        (0..n).filter(|&i| self.t[i]).count()
            + (0..n).map(|x| (0..n).filter(|&y| self.a[x][y]).count()).sum::<usize>()
    }

    /// `Contains s g`.
    pub fn contains(&self, g: &St) -> bool {
        (0..GRID).all(|i| !self.t[i] || g.t[i])
            && (0..GRID).all(|x| (0..GRID).all(|y| !self.a[x][y] || g.a[x][y]))
            && self.na == g.na
            && self.nb == g.nb
    }

    /// `Legal g`: no loop assertion.
    pub fn legal(&self) -> bool {
        (0..GRID).all(|x| !self.a[x][x])
    }

    /// `Closed s`: every assertion is between present terms.
    pub fn closed(&self) -> bool {
        (0..GRID).all(|x| (0..GRID).all(|y| !self.a[x][y] || (self.t[x] && self.t[y])))
    }

    /// `Wf N g`: terms below `N`, and closed.
    pub fn wf(&self, n: usize) -> bool {
        (0..GRID).all(|i| !self.t[i] || i < n) && self.closed()
    }

    /// All `Step N` successors.
    pub fn steps(&self, n: usize) -> Vec<St> {
        let mut out = Vec::new();
        for t in 0..n {
            if !self.t[t] {
                let mut s = self.clone();
                s.t[t] = true;
                out.push(s);
            }
        }
        for x in 0..n {
            for y in 0..n {
                if self.t[x] && self.t[y] && x != y && !self.a[x][y] {
                    let mut s = self.clone();
                    s.a[x][y] = true;
                    out.push(s);
                }
            }
        }
        out
    }
}

impl MSt {
    /// A state from a term list and a list of `(x, y, multiplicity)`, with names `0` and `1`.
    pub fn new(terms: &[usize], mults: &[(usize, usize, u32)]) -> Self {
        let mut s = MSt { t: [false; GRID], m: [[0; GRID]; GRID], na: 0, nb: 1 };
        for &i in terms {
            s.t[i] = true;
        }
        for &(x, y, k) in mults {
            s.m[x][y] = k;
        }
        s
    }

    /// `size4 N s`: terms below `N` plus multiplicity mass on the `N × N` grid.
    pub fn size4(&self, n: usize) -> usize {
        (0..n).filter(|&i| self.t[i]).count()
            + (0..n).map(|x| (0..n).map(|y| self.m[x][y] as usize).sum::<usize>()).sum::<usize>()
    }

    /// `restrictedSize N s`: the legacy size, counting mass only between present terms.
    pub fn restricted_size(&self, n: usize) -> usize {
        (0..n).filter(|&i| self.t[i]).count()
            + (0..n)
                .map(|x| {
                    (0..n)
                        .map(|y| if self.t[x] && self.t[y] { self.m[x][y] as usize } else { 0 })
                        .sum::<usize>()
                })
                .sum::<usize>()
    }

    /// `Contains4 s g`.
    pub fn contains4(&self, g: &MSt) -> bool {
        (0..GRID).all(|i| !self.t[i] || g.t[i])
            && (0..GRID).all(|x| (0..GRID).all(|y| self.m[x][y] <= g.m[x][y]))
            && self.na == g.na
            && self.nb == g.nb
    }

    /// `Legal4 g`.
    pub fn legal4(&self) -> bool {
        (0..GRID).all(|x| self.m[x][x] == 0)
    }

    /// `Closed4 s`.
    pub fn closed4(&self) -> bool {
        (0..GRID).all(|x| (0..GRID).all(|y| self.m[x][y] == 0 || (self.t[x] && self.t[y])))
    }

    /// `Wf4 N g`.
    pub fn wf4(&self, n: usize) -> bool {
        (0..GRID).all(|i| !self.t[i] || i < n) && self.closed4()
    }

    /// `Simple s`: every multiplicity is at most one.
    pub fn simple(&self) -> bool {
        self.m.iter().all(|row| row.iter().all(|&k| k <= 1))
    }

    /// `supp s`: the third-seed state of positive multiplicities.
    pub fn supp(&self) -> St {
        let mut s = St { t: self.t, a: [[false; GRID]; GRID], na: self.na, nb: self.nb };
        for x in 0..GRID {
            for y in 0..GRID {
                s.a[x][y] = self.m[x][y] > 0;
            }
        }
        s
    }

    /// `addTerm`, unguarded as in the Lean definition.
    pub fn add_term(&self, t: usize) -> MSt {
        let mut s = self.clone();
        s.t[t] = true;
        s
    }

    /// All `Step4 N` successors.
    pub fn steps4(&self, n: usize) -> Vec<MSt> {
        let mut out = Vec::new();
        for t in 0..n {
            if !self.t[t] {
                out.push(self.add_term(t));
            }
        }
        for x in 0..n {
            for y in 0..n {
                if self.t[x] && self.t[y] && x != y {
                    let mut s = self.clone();
                    s.m[x][y] += 1;
                    out.push(s);
                }
            }
        }
        out
    }
}

fn level<T: Ord + Clone>(start: &T, len: usize, succ: impl Fn(&T) -> Vec<T>) -> BTreeSet<T> {
    let mut cur: BTreeSet<T> = BTreeSet::new();
    cur.insert(start.clone());
    for _ in 0..len {
        cur = cur.iter().flat_map(&succ).collect();
    }
    cur
}

/// `Reach N s t len`, by enumeration of every additions-only sequence of that length.
pub fn reach_exact(n: usize, s: &St, t: &St, len: usize) -> bool {
    level(s, len, |x| x.steps(n)).contains(t)
}

/// `Reach4 N s t len`, by enumeration.
pub fn reach4_exact(n: usize, s: &MSt, t: &MSt, len: usize) -> bool {
    level(s, len, |x| x.steps4(n)).contains(t)
}

/// `∃ len, Reach N s t len`, returning the length. Only `size t - size s` can be a length
/// (`reach_size`), so only that length is enumerated.
pub fn reachable(n: usize, s: &St, t: &St) -> Option<usize> {
    let len = t.size(n).checked_sub(s.size(n))?;
    reach_exact(n, s, t, len).then_some(len)
}

/// `∃ len, Reach4 N s t len`, returning the length (`reach4_size`).
pub fn reachable4(n: usize, s: &MSt, t: &MSt) -> Option<usize> {
    let len = t.size4(n).checked_sub(s.size4(n))?;
    reach4_exact(n, s, t, len).then_some(len)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s0() -> St {
        St::new(&[0], &[])
    }
    fn g0() -> St {
        St::new(&[0, 1], &[(0, 1)])
    }
    fn m0() -> MSt {
        MSt::new(&[0, 1], &[])
    }
    fn m1() -> MSt {
        MSt::new(&[0, 1], &[(0, 1, 2)])
    }
    fn n0() -> MSt {
        MSt::new(&[0], &[])
    }

    #[test]
    fn third_example() {
        assert!(s0().contains(&g0()) && g0().legal() && g0().wf(3));
        assert!(reach_exact(3, &s0(), &g0(), 2));
        assert!(!reach_exact(3, &s0(), &g0(), 3));
        assert_eq!((s0().size(3), g0().size(3)), (1, 3));
        assert_eq!(reachable(3, &s0(), &g0()), Some(2));
    }

    #[test]
    fn counted_example_and_not_simple_length_differs() {
        assert!(m0().contains4(&m1()) && m1().legal4() && m1().wf4(3));
        assert!(reach4_exact(3, &m0(), &m1(), 2));
        assert!(!reach4_exact(3, &m0(), &m1(), 1));
        assert_eq!((m0().size4(3), m1().size4(3)), (2, 4));
        assert!(!m1().simple());
        assert!(reach_exact(3, &m0().supp(), &m1().supp(), 1));
        assert!(!reach_exact(3, &m0().supp(), &m1().supp(), 2));
    }

    #[test]
    fn loop_and_dangling_are_contained_and_unreachable() {
        let g_loop = St::new(&[0, 1], &[(0, 0)]);
        assert!(s0().contains(&g_loop) && g_loop.wf(3) && !g_loop.legal());
        assert_eq!(reachable(3, &s0(), &g_loop), None);
        let g_dangling = St::new(&[0], &[(0, 1)]);
        assert!(s0().contains(&g_dangling) && g_dangling.legal() && !g_dangling.closed());
        assert_eq!(reachable(3, &s0(), &g_dangling), None);

        let m_loop = MSt::new(&[0, 1], &[(0, 0, 1)]);
        assert!(n0().contains4(&m_loop) && m_loop.wf4(3) && !m_loop.legal4());
        assert_eq!(reachable4(3, &n0(), &m_loop), None);
        let m_dangling = MSt::new(&[0], &[(0, 1, 1)]);
        assert!(n0().contains4(&m_dangling) && m_dangling.legal4() && !m_dangling.closed4());
        assert_eq!(reachable4(3, &n0(), &m_dangling), None);
    }

    #[test]
    fn source_simple_needed_and_big_term_and_restricted_size_jump() {
        let ss = MSt::new(&[0, 1], &[(0, 1, 2)]);
        let tt = MSt::new(&[0, 1], &[(0, 1, 1)]);
        assert!(tt.simple() && tt.legal4() && tt.wf4(3) && !ss.simple());
        assert!(reach_exact(3, &ss.supp(), &tt.supp(), 0));
        assert!(!reach4_exact(3, &ss, &tt, 0));

        let g_big = St::new(&[0, 5], &[]);
        assert!(s0().contains(&g_big) && g_big.legal() && g_big.closed() && !g_big.wf(3));
        // No length can work: the size on the bound-3 grid does not see term 5.
        for len in 0..=4 {
            assert!(!reach_exact(3, &s0(), &g_big, len));
        }

        let s = MSt::new(&[0], &[(0, 1, 1)]);
        assert_eq!(s.add_term(1).restricted_size(2), s.restricted_size(2) + 2);
        assert_eq!(s.add_term(1).size4(2), s.size4(2) + 1);
    }

    #[test]
    fn reach_is_containment_with_unique_length_on_bound_three() {
        // Every state reachable from s0 at N = 3, level by level.
        let mut levels: Vec<BTreeSet<St>> = vec![[s0()].into_iter().collect()];
        loop {
            let next: BTreeSet<St> = levels.last().unwrap().iter().flat_map(|x| x.steps(3)).collect();
            if next.is_empty() {
                break;
            }
            levels.push(next);
        }
        // Three terms and six ordered pairs: the longest sequence from s0 has 2 + 6 steps.
        assert_eq!(levels.len(), 9);
        let mut total = 0;
        for (len, lv) in levels.iter().enumerate() {
            for g in lv {
                total += 1;
                // step_size, reach_size, reach_contains, reach_legal, reach_closed
                assert_eq!(g.size(3), s0().size(3) + len);
                assert!(s0().contains(g) && g.legal() && g.wf(3));
                for h in g.steps(3) {
                    assert_eq!(h.size(3), g.size(3) + 1);
                    assert!(g.contains(&h));
                }
            }
            // reach_length_unique: levels are disjoint.
            for other in levels.iter().skip(len + 1) {
                assert!(lv.is_disjoint(other));
            }
        }
        // reach_iff_contains: the reachable states are exactly the legal well-formed
        // states containing s0. Terms {0} + subset of {1,2}; assertions closed and loop-free:
        // 1 + 2 * 2^2 + 2^6 = 73.
        assert_eq!(total, 73);
        // reach_antisymm / reach_no_return: nothing at a positive level reaches s0.
        for lv in levels.iter().skip(1) {
            for g in lv {
                assert_eq!(reachable(3, g, &s0()), None);
            }
        }
    }

    #[test]
    fn counted_reach_matches_support_reach_on_simple_states() {
        // contains4_iff_contains, size_supp, reach4_iff_reach on all simple legal closed
        // targets over terms {0,1,2} at N = 3, from m0.
        let pairs = [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)];
        for third in [false, true] {
            for mask in 0u32..64 {
                let terms: Vec<usize> = if third { vec![0, 1, 2] } else { vec![0, 1] };
                let mults: Vec<(usize, usize, u32)> = (0..6)
                    .filter(|i| mask >> i & 1 == 1)
                    .map(|i| (pairs[i].0, pairs[i].1, 1))
                    .collect();
                let t = MSt::new(&terms, &mults);
                if !t.wf4(3) {
                    assert_eq!(reachable4(3, &m0(), &t), None);
                    continue;
                }
                assert!(t.simple() && t.legal4());
                assert_eq!(t.supp().size(3), t.size4(3));
                assert_eq!(m0().contains4(&t), m0().supp().contains(&t.supp()));
                let r4 = reachable4(3, &m0(), &t);
                assert_eq!(r4, reachable(3, &m0().supp(), &t.supp()));
                // exact_length4: the length is the size difference.
                assert_eq!(r4, Some(t.size4(3) - m0().size4(3)));
                // reach4_mult_le holds by containment.
                assert!(m0().contains4(&t));
            }
        }
    }
}
