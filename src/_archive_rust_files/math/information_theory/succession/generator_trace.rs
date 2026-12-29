//! DER-23 (SLICE-IX-SUPPLIED-GENERATOR-TRACE-AND-RADIUS-PROFILE-COLLISION).
//!
//! Lean module mirrored on finite instances: `fm/lean/Studies/ProfilePreorderAndGenerator.lean`, the
//! generator sections (`stepM_lower_bound_two_steps`, `min_witnessed_route_closes`,
//! `reflective_chain_growth`, `reflective_chain_is_initial_segment`,
//! `reflective_chain_successor_relation`, `reflective_chain_irreflexive_facts`,
//! `reflective_chain_tags`, `chain_tagged_iff`, `chain_hasIn_iff`, `chain_hasOut_iff`,
//! `middle_profile`, `endpoint0_profile`, `endpointN_profile`,
//! `depth1_obstructions_are_exactly_middle_pairs`, `generation_never_dries`,
//! `automark_presence_vacuous`, `finite_marks_outrun`, `valued_marks_collapse_generation`,
//! `middle_swap_not_relation_preserving`, `depth2_separates_near_ends_n4`,
//! `depth2_obstruction_n5`, `ball_length`, `profileD_deep`, `depth_d_outrun`,
//! `depth_d_obstruction`, `incoming_edges_interior`, `outgoing_edges_interior`,
//! `profile2_interior`, `profileD_radius_one`, `radius_one_agrees_with_sealed_depth2`).
//! `bridge_facts_not_law` is an existence statement about an arbitrary relation and has no
//! kernel here.
//!
//! Legacy source: new, no legacy source (written from the Lean statements).
//!
//! Status carried from the DAG entry: derived conditionally. The item type, the rules
//! `stepM` and `stepRefl` and the round index are supplied from outside; nothing here
//! acquires or repairs a rule (OWE-07 and OWE-13 stay open). The lower bound is: task = reach
//! a state of `stepM` with a recorded off-diagonal pair from the empty state; comparison
//! class = `stepM` traces; cost measure = number of steps; two steps close it and one does
//! not. Universal statements are checked for rounds `n ≤ 14`. A mirror, not a proof.

/// `MItem`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MItem {
    Tok(u64),
    Receipt(u64),
}

/// `MState`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MState {
    pub data: Vec<MItem>,
    pub rel: Vec<(MItem, MItem)>,
}

/// `stepM s t`.
pub fn step_m(s: &MState, t: u64) -> MState {
    let mut out = s.clone();
    if s.data.contains(&MItem::Tok(t)) {
        let r = MItem::Receipt(s.data.len() as u64);
        out.data.push(r);
        out.rel.push((MItem::Tok(t), r));
    } else {
        out.data.push(MItem::Tok(t));
    }
    out
}

/// `PState`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PState {
    pub data: Vec<usize>,
    pub tags: Vec<usize>,
    pub rel: Vec<(usize, usize)>,
}

/// `stepRefl`.
pub fn step_refl(s: &PState) -> PState {
    let (t, r) = (s.data.len().saturating_sub(1), s.data.len());
    let mut out = s.clone();
    out.data.push(r);
    out.tags.push(r);
    out.rel.push((t, r));
    out
}

/// `reflState n`.
pub fn refl_state(n: usize) -> PState {
    let mut s = PState { data: vec![0], tags: Vec::new(), rel: Vec::new() };
    for _ in 0..n {
        s = step_refl(&s);
    }
    s
}

/// A depth-1 profile: `(tagged, has an incoming pair, has an outgoing pair)`.
pub type Profile1 = (bool, bool, bool);

/// `profile1 s i`.
pub fn profile1(s: &PState, i: usize) -> Profile1 {
    (s.tags.contains(&i), s.rel.iter().any(|p| p.1 == i), s.rel.iter().any(|p| p.0 == i))
}

/// `profile2 s i`: own profile, profiles of predecessors, profiles of successors.
pub fn profile2(s: &PState, i: usize) -> (Profile1, Vec<Profile1>, Vec<Profile1>) {
    (
        profile1(s, i),
        s.rel.iter().filter(|p| p.1 == i).map(|p| profile1(s, p.0)).collect(),
        s.rel.iter().filter(|p| p.0 == i).map(|p| profile1(s, p.1)).collect(),
    )
}

/// `ball i d`, with the Lean's natural subtraction `i - d`.
pub fn ball(i: usize, d: usize) -> Vec<usize> {
    (0..2 * d + 1).map(|k| i.saturating_sub(d) + k).collect()
}

/// `profileD n i d`.
pub fn profile_d(n: usize, i: usize, d: usize) -> Vec<Profile1> {
    let s = refl_state(n);
    ball(i, d).into_iter().map(|j| profile1(&s, j)).collect()
}

/// `swap12`.
pub fn swap12(k: usize) -> usize {
    match k {
        1 => 2,
        2 => 1,
        other => other,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const ROUNDS: usize = 14;

    #[test]
    fn two_step_closure_and_one_step_lower_bound() {
        let empty = MState::default();
        for t in 0..5 {
            // stepM_lower_bound_two_steps: no single step from the empty state records a pair.
            let one = step_m(&empty, t);
            assert!(empty.rel.is_empty() && one.data.len() == 1 && one.rel.is_empty());
        }
        // min_witnessed_route_closes
        let s = step_m(&step_m(&empty, 0), 0);
        assert_eq!(s.data, vec![MItem::Tok(0), MItem::Receipt(1)]);
        assert_eq!(s.rel, vec![(MItem::Tok(0), MItem::Receipt(1))]);
        assert!(s.rel.iter().all(|p| p.0 != p.1));
        // Two steps with different tokens do not close.
        assert!(step_m(&step_m(&empty, 0), 1).rel.is_empty());
    }

    #[test]
    fn reflective_chain_shape() {
        for n in 0..=ROUNDS {
            let s = refl_state(n);
            assert_eq!(s.data, (0..=n).collect::<Vec<_>>());
            assert_eq!(s.rel, (0..n).map(|k| (k, k + 1)).collect::<Vec<_>>());
            assert_eq!(s.tags, (1..=n).collect::<Vec<_>>());
            assert!(s.rel.iter().all(|p| p.0 != p.1));
            for i in 0..=n + 2 {
                assert_eq!(s.tags.contains(&i), 1 <= i && i <= n);
                assert_eq!(s.rel.iter().any(|p| p.1 == i), 1 <= i && i <= n);
                assert_eq!(s.rel.iter().any(|p| p.0 == i), i < n);
                if n >= 1 {
                    // incoming_edges_interior / outgoing_edges_interior
                    if 0 < i && i <= n {
                        assert_eq!(s.rel.iter().filter(|p| p.1 == i).collect::<Vec<_>>(), vec![&(i - 1, i)]);
                    }
                    if i < n {
                        assert_eq!(s.rel.iter().filter(|p| p.0 == i).collect::<Vec<_>>(), vec![&(i, i + 1)]);
                    }
                }
            }
        }
    }

    #[test]
    fn depth_one_collisions_are_exactly_the_middle_pairs() {
        for n in 1..=ROUNDS {
            let s = refl_state(n);
            assert_eq!(profile1(&s, 0), (false, false, true));
            assert_eq!(profile1(&s, n), (true, true, false));
            for i in 0..=n {
                if 1 <= i && i < n {
                    assert_eq!(profile1(&s, i), (true, true, true));
                }
                for j in 0..=n {
                    if i != j {
                        assert_eq!(profile1(&s, i) == profile1(&s, j), 1 <= i && i < n && 1 <= j && j < n);
                        // valued_marks_collapse_generation: with the value attached, no collision
                        assert_ne!((profile1(&s, i), i), (profile1(&s, j), j));
                    }
                }
            }
            if n >= 3 {
                // generation_never_dries / automark_presence_vacuous
                assert_eq!(profile1(&s, 1), profile1(&s, 2));
                assert!((1..=n).all(|i| s.tags.contains(&i)));
            }
            if n >= 2 {
                // middle_swap_not_relation_preserving
                assert!(s.rel.contains(&(0, 1)) && !s.rel.contains(&(swap12(0), swap12(1))));
            }
        }
    }

    #[test]
    fn finite_marks_are_outrun() {
        // For each finite mark set, the round n = max + 3 has an unmarked colliding pair.
        for marks in [vec![], vec![1, 2, 3], vec![0, 7, 4], vec![10]] {
            let m = marks.iter().copied().max().unwrap_or(0);
            let (n, i, j) = (m + 3, m + 1, m + 2);
            let s = refl_state(n);
            assert!(1 <= i && j < n && i != j && !marks.contains(&i) && !marks.contains(&j));
            assert_eq!(profile1(&s, i), profile1(&s, j));
        }
    }

    #[test]
    fn depth_two_fixtures_and_radius_profiles() {
        // depth2_separates_near_ends_n4, depth2_obstruction_n5
        assert_ne!(profile2(&refl_state(4), 1), profile2(&refl_state(4), 3));
        assert_eq!(profile2(&refl_state(5), 2), profile2(&refl_state(5), 3));
        for n in 1..=ROUNDS {
            let s = refl_state(n);
            for i in 1..n {
                // profile2_interior, profileD_radius_one
                assert_eq!(
                    profile2(&s, i),
                    (profile1(&s, i), vec![profile1(&s, i - 1)], vec![profile1(&s, i + 1)])
                );
                assert_eq!(
                    profile_d(n, i, 1),
                    vec![profile1(&s, i - 1), profile1(&s, i), profile1(&s, i + 1)]
                );
                for j in 1..n {
                    // radius_one_agrees_with_sealed_depth2
                    assert_eq!(profile2(&s, i) == profile2(&s, j), profile_d(n, i, 1) == profile_d(n, j, 1));
                }
            }
        }
    }

    #[test]
    fn radius_d_collision_for_deep_interior_vertices() {
        for d in 0..=4 {
            assert_eq!(ball(7, d).len(), 2 * d + 1);
            for n in 0..=ROUNDS {
                let deep: Vec<usize> = (0..=n).filter(|&i| d < i && i + d < n).collect();
                for &i in &deep {
                    // profileD_deep
                    assert_eq!(profile_d(n, i, d), vec![(true, true, true); 2 * d + 1]);
                    for &j in &deep {
                        // depth_d_outrun
                        assert_eq!(profile_d(n, i, d), profile_d(n, j, d));
                    }
                }
                // depth_d_obstruction: two distinct deep vertices exist once n >= 2d + 3,
                // and only then.
                assert_eq!(deep.len() >= 2, n >= 2 * d + 3);
            }
        }
    }
}
