//! DER-147 (H3V-CARRYING-MAP-OBSTRUCTION-SPLIT-MONO).
//!
//! Lean module mirrored on finite instances:
//! `fm/lean/WitnessedDifference/CarryingMapObstruction.lean` (`Carries.id`, `Carries.comp`,
//! `mem_identify_iff`, `Step3.carries`, `Reach.carries`, `no_return_to_legal`, `Step3.legal`,
//! `Reach.legal_iff`, `obstruction_persists`, `identify_images_obstructed`,
//! `Step3.ne_remove`, `names_stay_apart`, `removal_answer_unreachable`, `Carries.split`,
//! `split_mono`, `least_split_mono`, `split_zero_false`, `step_path_tri`,
//! `fixture_split_rises`, `fixture_removal_lowers_split`, `least_split_path`,
//! `least_split_tri`, `fixture_least_split`, `fixture_instance`,
//! `fixture_removal_reachable_without_pair`), with `merge`, `Legal`, `Image` of
//! `fm/lean/Math/WitnessedDifference/IdentificationObstruction.lean`.
//!
//! Legacy source: new, no legacy Rust source. The Lean module is a core-only reconstruction
//! of H3V7N5QF@e38945d `lean4/Second/Carry.lean`, `Step.lean`, `Answers.lean`; that
//! repository was not read here.
//!
//! Layer: structural obstruction. The change system has no removal; every change has a
//! carrying map, so an asserted pair persists (as its image) and the split number never
//! falls. The split number is a minimum: task = give the terms labels so that no asserted
//! pair has equal labels; comparison class = all labelings `Nat → Fin k`; cost measure = the
//! number of labels `k`. It is computed by exhaustive labeling of the terms that occur.
//! Carrier difference: the Lean lists are compared here up to order and repetition, since
//! every notion in the module reads membership only. Reachability is explored over term
//! names below a stated bound. A mirror, not a proof.

use std::collections::BTreeSet;

/// A state: terms, asserted pairs, two names. Sets, since only membership is read.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct St {
    pub t: BTreeSet<u32>,
    pub a: BTreeSet<(u32, u32)>,
    pub na: u32,
    pub nb: u32,
}

/// `merge u v x`: `v` is replaced by `u`.
pub fn merge(u: u32, v: u32, x: u32) -> u32 {
    if x == v {
        u
    } else {
        x
    }
}

impl St {
    /// A state from lists.
    pub fn new(t: &[u32], a: &[(u32, u32)], na: u32, nb: u32) -> Self {
        St { t: t.iter().copied().collect(), a: a.iter().copied().collect(), na, nb }
    }

    /// `St.Legal`: no asserted loop.
    pub fn legal(&self) -> bool {
        self.a.iter().all(|p| p.0 != p.1)
    }

    /// `St.identify s u v`.
    pub fn identify(&self, u: u32, v: u32) -> St {
        St {
            t: self.t.iter().copied().filter(|&z| z != v).collect(),
            a: self.a.iter().map(|p| (merge(u, v, p.0), merge(u, v, p.1))).collect(),
            na: merge(u, v, self.na),
            nb: merge(u, v, self.nb),
        }
    }

    /// Every `Step3` successor with its carrying map, new terms drawn from `0..bound`.
    pub fn steps(&self, bound: u32) -> Vec<(St, Vec<u32>)> {
        let id: Vec<u32> = (0..bound).collect();
        let mut out = Vec::new();
        for x in 0..bound {
            if !self.t.contains(&x) {
                let mut s = self.clone();
                s.t.insert(x);
                out.push((s, id.clone()));
            }
        }
        for &x in &self.t {
            for &y in &self.t {
                if x == y {
                    continue;
                }
                if !self.a.contains(&(x, y)) {
                    let mut s = self.clone();
                    s.a.insert((x, y));
                    out.push((s, id.clone()));
                }
                if !self.a.contains(&(x, y)) && !self.a.contains(&(y, x)) {
                    out.push((self.identify(x, y), (0..bound).map(|z| merge(x, y, z)).collect()));
                }
            }
        }
        out
    }

    /// `Carries q s t`.
    pub fn carries(&self, q: &[u32], t: &St) -> bool {
        self.t.iter().all(|&x| t.t.contains(&q[x as usize]))
            && self.a.iter().all(|p| t.a.contains(&(q[p.0 as usize], q[p.1 as usize])))
            && q[self.na as usize] == t.na
            && q[self.nb as usize] == t.nb
    }

    /// `Removes s t p`: `t` is `s` without the asserted pair `p`.
    pub fn removes(&self, t: &St, p: (u32, u32)) -> bool {
        t.t == self.t
            && t.a == self.a.iter().copied().filter(|&q| q != p).collect()
            && t.na == self.na
            && t.nb == self.nb
    }

    /// `Split s k`: some labeling with `k` labels separates every asserted pair.
    pub fn split(&self, k: u32) -> bool {
        if k == 0 {
            return false;
        }
        let verts: Vec<u32> = self.a.iter().flat_map(|p| [p.0, p.1]).collect::<BTreeSet<_>>().into_iter().collect();
        let n = verts.len() as u32;
        (0..(k as u64).pow(n)).any(|code| {
            let label = |x: u32| {
                let i = verts.iter().position(|&v| v == x).unwrap() as u32;
                code / (k as u64).pow(i) % k as u64
            };
            self.a.iter().all(|p| label(p.0) != label(p.1))
        })
    }

    /// `LeastSplit s k`: the least `k`, `None` when a loop makes every labeling fail.
    pub fn least_split(&self) -> Option<u32> {
        if !self.legal() {
            return None;
        }
        (1..=self.t.len() as u32 + 1).find(|&k| self.split(k))
    }
}

/// All states reachable from `s` in at most `depth` changes, with a composed carrying map.
pub fn reachable(s: &St, bound: u32, depth: usize) -> Vec<(St, Vec<u32>)> {
    let id: Vec<u32> = (0..bound).collect();
    let mut seen: Vec<(St, Vec<u32>)> = vec![(s.clone(), id)];
    let mut frontier = seen.clone();
    for _ in 0..depth {
        let mut next = Vec::new();
        for (t, q) in &frontier {
            for (u, q2) in t.steps(bound) {
                if !seen.iter().any(|(v, _)| *v == u) {
                    let comp: Vec<u32> = q.iter().map(|&x| q2[x as usize]).collect();
                    seen.push((u.clone(), comp.clone()));
                    next.push((u, comp));
                }
            }
        }
        frontier = next;
    }
    seen
}

#[cfg(test)]
mod tests {
    use super::*;

    fn path() -> St {
        St::new(&[0, 1, 2], &[(0, 1), (1, 2)], 0, 1)
    }
    fn tri() -> St {
        St::new(&[0, 1, 2], &[(0, 2), (0, 1), (1, 2)], 0, 1)
    }

    #[test]
    fn split_fixtures() {
        // step_path_tri
        assert!(path().steps(3).iter().any(|(t, _)| *t == tri()));
        // fixture_split_rises
        assert!(path().split(2) && !tri().split(2) && tri().split(3));
        // fixture_removal_lowers_split
        assert!(tri().removes(&path(), (0, 2)));
        // least_split_path, least_split_tri, split_zero_false
        assert_eq!((path().least_split(), tri().least_split()), (Some(2), Some(3)));
        assert!(!path().split(0) && !St::new(&[0], &[], 0, 0).split(0));
    }

    #[test]
    fn instance_fixtures() {
        let state_a = St::new(&[0, 1, 2], &[(0, 1)], 0, 1);
        // fixture_instance
        assert!(state_a.legal() && state_a.a.contains(&(state_a.na, state_a.nb)));
        assert!(state_a.steps(3).iter().any(|(t, _)| *t == state_a.identify(0, 2)));
        // fixture_removal_reachable_without_pair: with no pair between the names, "remove
        // it" changes nothing and the identification of the names is a change.
        let state_n = St::new(&[0, 1], &[], 0, 1);
        assert!(state_n.removes(&state_n, (0, 1)));
        assert!(state_n.steps(2).iter().any(|(t, _)| *t == state_n.identify(0, 1)));
    }

    #[test]
    fn every_change_carries_and_nothing_is_removed() {
        for start in [path(), tri(), St::new(&[0, 1, 2], &[(0, 1)], 0, 1), St::new(&[0, 1], &[], 0, 1)] {
            let reach = reachable(&start, 4, 3);
            assert!(reach.len() > 10);
            let start_split = start.least_split();
            for (t, q) in &reach {
                // Reach.carries
                assert!(start.carries(q, t));
                // Reach.legal_iff (the start states are legal)
                assert!(t.legal());
                // obstruction_persists
                for p in &start.a {
                    assert!(t.a.contains(&(q[p.0 as usize], q[p.1 as usize])));
                    // identify_images_obstructed: merging the two images makes a loop
                    let (u, v) = (q[p.0 as usize], q[p.1 as usize]);
                    assert!(!t.identify(u, v).legal());
                }
                // names_stay_apart
                if start.a.contains(&(start.na, start.nb)) {
                    assert_ne!(t.na, t.nb);
                    // removal_answer_unreachable
                    let mut removed = start.clone();
                    removed.a.remove(&(start.na, start.nb));
                    assert_ne!(*t, removed.identify(start.na, start.nb));
                }
                // split_mono / least_split_mono
                assert!(start_split <= t.least_split());
                for k in 1..=4 {
                    assert!(!t.split(k) || start.split(k));
                }
                for (u, q2) in t.steps(4) {
                    // Step3.carries, Step3.legal
                    assert!(t.carries(q2.as_slice(), &u) && u.legal());
                    // Step3.ne_remove
                    for &p in &t.a {
                        assert!(!t.removes(&u, p));
                    }
                }
            }
        }
    }

    #[test]
    fn a_loop_never_goes_away() {
        // no_return_to_legal
        let looped = St::new(&[0, 1], &[(0, 0)], 0, 1);
        for (t, _) in reachable(&looped, 3, 3) {
            assert!(!t.legal());
            assert_eq!(t.least_split(), None);
        }
    }

    #[test]
    fn carrying_maps_compose() {
        let id: Vec<u32> = (0..4).collect();
        let s = path();
        assert!(s.carries(&id, &s));
        for (t, q) in s.steps(4) {
            for (u, q2) in t.steps(4) {
                let comp: Vec<u32> = q.iter().map(|&x| q2[x as usize]).collect();
                assert!(s.carries(&comp, &u));
            }
        }
    }
}
