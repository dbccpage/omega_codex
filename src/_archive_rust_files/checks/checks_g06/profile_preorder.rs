//! Independent finite models for Slice 6 (ProfilePreorderAndGenerator).
//!
//! Exhaustive finite computations only: every count below is obtained by
//! enumeration over the stated finite carrier, not taken from the Lean side.
//!
//! 1. ProfileEquiv vs. MutualComp vs. E across all binary relations on an
//!    n-element carrier (n = 3: 512 relations, 29 preorders, 5 equivalences).
//! 2. Ten-stick reflection: involution, raw Hamming vs. reflection residual,
//!    orbit census over {0,1}^10, and the carrier threshold over n in {1,2,3,4,10}.
//! 3. Four-step cyclic lift vs. two-step trivial lift, and the 16-map
//!    two-sheet holonomy census.
//! 4. One-token refusal-reification bridge, depth-1 collisions on the
//!    reflective chain, and radius-d thresholds.
//! 5. Graph-profile separation threshold, adaptive radius, and a small
//!    exhaustive pigeonhole count.

use crate::jobj;
use crate::pyjson::J;

pub type Rel = Vec<Vec<bool>>;

pub fn is_reflexive(rel: &Rel) -> bool {
    (0..rel.len()).all(|x| rel[x][x])
}

pub fn is_symmetric(rel: &Rel) -> bool {
    let n = rel.len();
    (0..n).all(|x| (0..n).all(|y| rel[x][y] == rel[y][x]))
}

pub fn is_transitive(rel: &Rel) -> bool {
    let n = rel.len();
    (0..n).all(|x| (0..n).all(|y| (0..n).all(|z| !(rel[x][y] && rel[y][z]) || rel[x][z])))
}

pub fn is_preorder(rel: &Rel) -> bool {
    is_reflexive(rel) && is_transitive(rel)
}

pub fn is_equivalence(rel: &Rel) -> bool {
    is_preorder(rel) && is_symmetric(rel)
}

pub fn profile_equiv(rel: &Rel) -> Rel {
    let n = rel.len();
    (0..n)
        .map(|x| {
            (0..n)
                .map(|y| (0..n).all(|z| rel[x][z] == rel[y][z]) && (0..n).all(|z| rel[z][x] == rel[z][y]))
                .collect()
        })
        .collect()
}

pub fn mutual_comp(rel: &Rel) -> Rel {
    let n = rel.len();
    (0..n).map(|x| (0..n).map(|y| rel[x][y] && rel[y][x]).collect()).collect()
}

pub fn check_profile_preorder_hierarchy(n: usize) -> Result<J, String> {
    let mut total_relations = 0u64;
    let mut preorder_count = 0u64;
    let mut equivalence_count = 0u64;
    let mut non_preorder_profile_differs = 0u64;

    for code in 0u64..(1u64 << (n * n)) {
        let rel: Rel = (0..n).map(|x| (0..n).map(|y| (code >> (x * n + y)) & 1 == 1).collect()).collect();
        total_relations += 1;
        let peq = profile_equiv(&rel);
        let mcomp = mutual_comp(&rel);

        if !is_equivalence(&peq) {
            return Err("ProfileEquiv failed equivalence laws".into());
        }
        if is_preorder(&rel) {
            preorder_count += 1;
            if !is_equivalence(&mcomp) {
                return Err("MutualComp failed equivalence laws on a preorder".into());
            }
            if peq != mcomp {
                return Err("ProfileEquiv != MutualComp on a preorder".into());
            }
        } else if peq != mcomp {
            non_preorder_profile_differs += 1;
        }
        if is_equivalence(&rel) {
            equivalence_count += 1;
            if peq != rel || mcomp != rel {
                return Err("ProfileEquiv or MutualComp != E on an equivalence".into());
            }
        }
    }

    if n == 3 && (total_relations != 512 || preorder_count != 29 || equivalence_count != 5) {
        return Err(format!(
            "Unexpected 3-element relation counts: total={total_relations}, preorders={preorder_count}, equivalences={equivalence_count}"
        ));
    }

    // The three `all_*` flags are true because the loop above returns an error
    // on the first counterexample.
    Ok(jobj! {
        "carrier_size" => n,
        "total_relations" => total_relations,
        "preorder_count" => preorder_count,
        "equivalence_count" => equivalence_count,
        "all_profile_equiv_are_equivalences" => true,
        "all_preorders_match_mutual_comp" => true,
        "all_equivalences_match_rel" => true,
        "non_preorder_profile_differs_count" => non_preorder_profile_differs,
    })
}

fn bits(code: u32, n: usize) -> Vec<u8> {
    // First coordinate is the most significant bit, as in itertools.product.
    (0..n).map(|i| ((code >> (n - 1 - i)) & 1) as u8).collect()
}

fn hamming(a: &[u8], b: &[u8]) -> usize {
    a.iter().zip(b).filter(|(x, y)| x != y).count()
}

fn reversed(a: &[u8]) -> Vec<u8> {
    a.iter().rev().copied().collect()
}

fn refl_residual(a: &[u8], b: &[u8]) -> usize {
    hamming(a, b).min(hamming(a, &reversed(b)))
}

pub fn check_ten_stick_reflection() -> Result<J, String> {
    let configs: Vec<Vec<u8>> = (0..1024u32).map(|c| bits(c, 10)).collect();
    let mut palindromes = 0u64;
    let mut non_palindromic = 0u64;
    let mut orbits = std::collections::BTreeSet::new();

    for s in &configs {
        let rev = reversed(s);
        if &reversed(&rev) != s {
            return Err("Ten-stick reflection is not involutive".into());
        }
        let raw = hamming(s, &rev);
        // Residual of a configuration against its own mirror.
        if refl_residual(s, &rev) != 0 {
            return Err("Reflection residual with own mirror must be 0".into());
        }
        if s == &rev {
            palindromes += 1;
        } else {
            if raw == 0 {
                return Err("Non-palindromic configuration had zero raw distance to mirror".into());
            }
            non_palindromic += 1;
        }
        orbits.insert(s.clone().min(rev));
    }

    let mut stick_left = vec![0u8; 10];
    stick_left[0] = 1;
    let mut stick_right = vec![0u8; 10];
    stick_right[9] = 1;
    let mut stick_mid = vec![0u8; 10];
    stick_mid[1] = 1;

    let raw_lr = hamming(&stick_left, &stick_right);
    let res_lr = refl_residual(&stick_left, &stick_right);
    let raw_lm = hamming(&stick_left, &stick_mid);
    let res_lm = refl_residual(&stick_left, &stick_mid);

    if (raw_lr, res_lr, raw_lm, res_lm) != (2, 0, 2, 2) {
        return Err("Ten-stick witness distances mismatch".into());
    }
    if configs.len() != 1024 || palindromes != 32 || orbits.len() != 528 {
        return Err("Ten-stick Burnside orbit counts mismatch".into());
    }

    Ok(jobj! {
        "total_configs" => configs.len(),
        "palindromes" => palindromes,
        "non_palindromic_mirror_configs" => non_palindromic,
        "reflection_orbits" => orbits.len(),
        "stick_left_right_raw" => raw_lr,
        "stick_left_right_residual" => res_lr,
        "stick_left_mid_raw" => raw_lm,
        "stick_left_mid_residual" => res_lm,
    })
}

struct StickInfo {
    all_residual_eq_hamming: bool,
    mirror_collapse_pairs: Vec<(usize, usize)>,
    positive_residual_pairs: Vec<(usize, usize)>,
    max_single_stick_residual: usize,
}

pub fn check_stick_carrier_threshold() -> Result<J, String> {
    let ns = [1usize, 2, 3, 4, 10];
    let mut infos: Vec<(usize, StickInfo)> = Vec::new();
    for &n in &ns {
        let configs: Vec<Vec<u8>> = (0..(1u32 << n)).map(|c| bits(c, n)).collect();
        let single: Vec<Vec<u8>> = (0..n).map(|k| (0..n).map(|i| u8::from(i == k)).collect()).collect();
        let all_residual_eq_hamming =
            configs.iter().all(|a| configs.iter().all(|b| refl_residual(a, b) == hamming(a, b)));
        let mut mirror_collapse_pairs = Vec::new();
        let mut positive_residual_pairs = Vec::new();
        for j in 0..n {
            for k in (j + 1)..n {
                let r = refl_residual(&single[j], &single[k]);
                if hamming(&single[j], &single[k]) > 0 && r == 0 {
                    mirror_collapse_pairs.push((j, k));
                }
                if r > 0 {
                    positive_residual_pairs.push((j, k));
                }
            }
        }
        let max_single_stick_residual =
            (0..n).flat_map(|j| (0..n).map(move |k| (j, k))).map(|(j, k)| refl_residual(&single[j], &single[k])).max().unwrap_or(0);
        infos.push((
            n,
            StickInfo { all_residual_eq_hamming, mirror_collapse_pairs, positive_residual_pairs, max_single_stick_residual },
        ));
    }
    let info = |n: usize| &infos.iter().find(|(m, _)| *m == n).expect("n present").1;

    if !info(1).all_residual_eq_hamming || !info(1).mirror_collapse_pairs.is_empty() {
        return Err("n=1 must have reflResidual == hamming and no mirror collapse".into());
    }
    if info(2).mirror_collapse_pairs.is_empty()
        || info(2).max_single_stick_residual != 0
        || !info(2).positive_residual_pairs.is_empty()
    {
        return Err("n=2 must have mirror collapse on (0,1) but zero max 1-stick residual".into());
    }
    if info(3).mirror_collapse_pairs != [(0, 2)]
        || info(3).positive_residual_pairs != [(0, 1), (1, 2)]
        || info(3).max_single_stick_residual != 2
    {
        return Err("n=3 must be the minimal threshold with mirror collapse (0,2) and residual 2 on (0,1)".into());
    }
    for n_hi in [4usize, 10] {
        if info(n_hi).mirror_collapse_pairs.is_empty()
            || info(n_hi).positive_residual_pairs.is_empty()
            || info(n_hi).max_single_stick_residual != 2
        {
            return Err(format!("n={n_hi} must exhibit both 1-stick mirror collapse and positive residual 2"));
        }
    }
    // Minimum over the sampled carrier sizes {1, 2, 3, 4, 10} only.
    let minimal_both_n = infos
        .iter()
        .filter(|(_, i)| !i.mirror_collapse_pairs.is_empty() && !i.positive_residual_pairs.is_empty())
        .map(|(n, _)| *n)
        .min()
        .ok_or("no sampled carrier has both collapse and positive residual")?;
    if minimal_both_n != 3 {
        return Err(format!("Expected minimal carrier threshold n=3, got {minimal_both_n}"));
    }

    let by_n = J::Obj(
        infos
            .iter()
            .map(|(n, i)| {
                (
                    n.to_string(),
                    jobj! {
                        "all_residual_eq_hamming" => i.all_residual_eq_hamming,
                        "has_single_stick_mirror_collapse" => !i.mirror_collapse_pairs.is_empty(),
                        "mirror_collapse_pairs" => i.mirror_collapse_pairs.clone(),
                        "has_positive_single_stick_residual" => !i.positive_residual_pairs.is_empty(),
                        "positive_residual_pairs" => i.positive_residual_pairs.clone(),
                        "max_single_stick_residual" => i.max_single_stick_residual,
                    },
                )
            })
            .collect(),
    );
    Ok(jobj! { "by_n" => by_n, "minimal_threshold_n" => minimal_both_n })
}

type Sheet = (bool, bool);

pub fn check_two_sheet_holonomy_census() -> Result<J, String> {
    let states: [Sheet; 4] = [(false, false), (true, false), (false, true), (true, true)];
    let idx = |s: Sheet| states.iter().position(|t| *t == s).expect("state");
    let mut intertwining_maps = 0usize;
    let mut period_two_maps: Vec<[bool; 4]> = Vec::new();
    let mut period_four_maps: Vec<[bool; 4]> = Vec::new();
    let mut four_step_return_maps = 0usize;
    let mut pointwise_non_return_witness_maps = 0usize;

    for code in 0u32..16 {
        // First coordinate most significant, False before True (itertools.product order).
        let sheet_bits: [bool; 4] = std::array::from_fn(|i| (code >> (3 - i)) & 1 == 1);
        let step = |s: Sheet| -> Sheet { (!s.0, sheet_bits[idx(s)]) };
        intertwining_maps += 1;

        for &s in &states {
            let s1 = step(s);
            let s2 = step(s1);
            let s3 = step(s2);
            if s1.0 == s.0 {
                return Err("Map failed to intertwine counterpart".into());
            }
            if s2.0 != s.0 {
                return Err("Two-step base return failed".into());
            }
            if s1 == s || s3 == s {
                return Err("Odd step had a fixed point".into());
            }
            if !(s2 == s || s2 == (s.0, !s.1)) {
                return Err("Two-step fiber holonomy dichotomy failed".into());
            }
        }

        let two = |s: Sheet| step(step(s));
        let four = |s: Sheet| two(two(s));
        let is_period_two = states.iter().all(|&s| two(s) == s);
        let is_trivial_holonomy = states.iter().all(|&s| two(s).1 == s.1);
        if is_period_two != is_trivial_holonomy {
            return Err("period_two_iff_trivial_sheet_holonomy mismatch".into());
        }
        if is_period_two {
            period_two_maps.push(sheet_bits);
        }

        let is_period_four = states.iter().all(|&s| two(s) != s && four(s) == s);
        let no_two_step_fixed = states.iter().all(|&s| two(s) != s);
        let is_sheet_flip_pair = states.iter().all(|&s| two(s) == (s.0, !s.1));
        let is_sheet_flip_snd = states.iter().all(|&s| two(s).1 != s.1);
        if !(is_period_four == no_two_step_fixed
            && no_two_step_fixed == is_sheet_flip_pair
            && is_sheet_flip_pair == is_sheet_flip_snd)
        {
            return Err("period_four_iff_sheet_flip_holonomy mismatch".into());
        }
        if is_period_four {
            period_four_maps.push(sheet_bits);
        }
        if states.iter().all(|&s| four(s) == s) {
            four_step_return_maps += 1;
        }
        if states.iter().any(|&s| two(s) != s && four(s) != s) {
            pointwise_non_return_witness_maps += 1;
        }
    }

    let expected_period_two = vec![[false, false, true, true], [true, true, false, false]];
    let expected_period_four = vec![[false, true, true, false], [true, false, false, true]];

    if intertwining_maps != 16 {
        return Err(format!("Expected 16 base-intertwining maps, got {intertwining_maps}"));
    }
    if period_two_maps != expected_period_two {
        return Err(format!("Unexpected period-2 maps: {period_two_maps:?}"));
    }
    if period_four_maps != expected_period_four {
        return Err(format!("Unexpected period-4 maps: {period_four_maps:?}"));
    }
    if four_step_return_maps != 4 || pointwise_non_return_witness_maps != 12 {
        return Err(format!(
            "Expected 4 global 4-step-return maps and 12 pointwise non-return maps, got {four_step_return_maps} and {pointwise_non_return_witness_maps}"
        ));
    }

    // Equivariant bijection between (Fin 4, +1, parity) and (Bool x Bool, step4Sheet, fst).
    let fin4_to_sheet = |x: usize| -> Sheet { (x % 2 == 1, x >= 2) };
    let sheet_to_fin4 = |s: Sheet| -> usize { usize::from(s.0) + 2 * usize::from(s.1) };
    let step4_sheet = |s: Sheet| -> Sheet { (!s.0, if s.0 { !s.1 } else { s.1 }) };
    for x in 0..4usize {
        let s = fin4_to_sheet(x);
        if sheet_to_fin4(s) != x {
            return Err("sheet_to_fin4(fin4_to_sheet(x)) != x".into());
        }
        if fin4_to_sheet((x + 1) % 4) != step4_sheet(s) {
            return Err("fin4_to_sheet failed to intertwine step4 with step4Sheet".into());
        }
    }
    for &s in &states {
        if fin4_to_sheet(sheet_to_fin4(s)) != s {
            return Err("fin4_to_sheet(sheet_to_fin4(s)) != s".into());
        }
    }

    Ok(jobj! {
        "total_intertwining_maps" => intertwining_maps,
        "period_two_count" => period_two_maps.len(),
        "period_four_count" => period_four_maps.len(),
        "four_step_return_count" => four_step_return_maps,
        "pointwise_non_return_witness_count" => pointwise_non_return_witness_maps,
        "mixed_non_bijective_count" => intertwining_maps - period_two_maps.len() - period_four_maps.len(),
        "all_satisfy_dichotomy" => true,
        "all_match_period_two_iff" => true,
        "all_match_period_four_iff" => true,
        "fin4_sheet_equivariant_bijection" => true,
    })
}

pub fn check_four_step_lift() -> Result<J, String> {
    for x in 0..4usize {
        let s1 = (x + 1) % 4;
        let s2 = (x + 2) % 4;
        let s4 = (x + 4) % 4;
        if s1 % 2 != 1 - (x % 2) {
            return Err("step4 failed to intertwine visible counterpart".into());
        }
        if s2 % 2 != x % 2 || s2 == x {
            return Err("two steps of step4 must restore visible parity while flipping sheet".into());
        }
        if s4 != x {
            return Err("four steps of step4 must restore lifted state".into());
        }
    }
    for b in 0..2usize {
        for sheet in 0..2usize {
            let t1 = (1 - b, sheet);
            let t2 = (1 - t1.0, t1.1);
            if t1.0 != 1 - b || t2 != (b, sheet) {
                return Err("trivial 2-step lift check failed".into());
            }
        }
    }
    let holonomy_census = check_two_sheet_holonomy_census()?;
    Ok(jobj! {
        "lifted_carrier_size" => 4,
        "single_step_intertwines_counterpart" => true,
        "two_steps_visible_id_sheet_flipped" => true,
        "four_steps_period_four" => true,
        "trivial_lift_period_two" => true,
        "two_sheet_holonomy_census" => holonomy_census,
    })
}

/// The reflective chain 0 -> 1 -> ... -> n with tags on 1..=n.
pub struct ReflState {
    pub tags: Vec<i64>,
    pub rel: Vec<(i64, i64)>,
}

pub fn refl_state(n: i64) -> ReflState {
    ReflState { tags: (1..=n).collect(), rel: (0..n).map(|k| (k, k + 1)).collect() }
}

pub fn profile1(state: &ReflState, i: i64) -> (bool, bool, bool) {
    (
        state.tags.contains(&i),
        state.rel.iter().any(|&(_, dst)| dst == i),
        state.rel.iter().any(|&(src, _)| src == i),
    )
}

pub fn profile_d(n: i64, i: i64, d: i64) -> Vec<(bool, bool, bool)> {
    let state = refl_state(n);
    (0..=2 * d).map(|k| profile1(&state, i - d + k)).collect()
}

pub fn check_reflective_generator_and_depth_d() -> Result<J, String> {
    // 1. One-token refusal-reification route: offering the same token twice
    //    yields the token, then a receipt related to it.
    #[derive(Clone, PartialEq)]
    enum Item {
        Tok(u32),
        Receipt(usize),
    }
    let mut m_data: Vec<Item> = Vec::new();
    let mut m_rel: Vec<(Item, Item)> = Vec::new();
    for tok in [0u32, 0] {
        let item = Item::Tok(tok);
        if m_data.contains(&item) {
            let rec = Item::Receipt(m_data.len());
            m_data.push(rec.clone());
            m_rel.push((item, rec));
        } else {
            m_data.push(item);
        }
    }
    if m_data.len() != 2 || m_rel.len() != 1 || m_rel[0].0 == m_rel[0].1 {
        return Err("One-token refusal-reification minimum route failed".into());
    }

    // 2. Depth-1 collisions for n = 1..8.
    let mut depth1 = Vec::new();
    for n in 1..9i64 {
        let state = refl_state(n);
        let mut colliding = Vec::new();
        let mut expected = Vec::new();
        for i in 0..=n {
            for j in (i + 1)..=n {
                if profile1(&state, i) == profile1(&state, j) {
                    colliding.push((i, j));
                }
            }
        }
        for i in 1..n {
            for j in (i + 1)..n {
                expected.push((i, j));
            }
        }
        if colliding != expected {
            return Err(format!("Depth-1 obstruction mismatch at n={n}"));
        }
        depth1.push((n.to_string(), J::from(colliding.len())));
    }

    // 3. Radius-d thresholds for d = 0..4.
    let mut thresholds = Vec::new();
    for d in 0..5i64 {
        let threshold = 2 * d + 3;
        let mut deep_pairs = Vec::new();
        for i in (d + 1)..(threshold - d) {
            for j in (i + 1)..(threshold - d) {
                deep_pairs.push((i, j));
            }
        }
        if deep_pairs != [(d + 1, d + 2)] {
            return Err(format!("Unexpected minimal deep pair at d={d}"));
        }
        if profile_d(threshold, d + 1, d) != profile_d(threshold, d + 2, d) {
            return Err(format!("Radius-{d} profile collision failed at threshold {threshold}"));
        }
        thresholds.push((d.to_string(), J::from(threshold)));
    }

    Ok(jobj! {
        "one_token_bridge_carrier_size" => m_data.len(),
        "one_token_bridge_rel_size" => m_rel.len(),
        "depth1_obstruction_counts" => J::Obj(depth1),
        "radius_d_thresholds" => J::Obj(thresholds),
    })
}

pub fn backward_hit(i: i64, d: i64) -> Option<i64> {
    (i <= d).then_some(i)
}

pub fn forward_hit(n: i64, i: i64, d: i64) -> Option<i64> {
    (n <= i + d).then_some(n - i)
}

pub fn graph_profile_d(n: i64, i: i64, d: i64) -> (Option<i64>, Option<i64>) {
    (backward_hit(i, d), forward_hit(n, i, d))
}

pub fn adaptive_radius(state: &ReflState) -> i64 {
    state.tags.len() as i64 / 2
}

pub fn compress_below(f_map: &[usize], n_idx: usize, x: usize) -> usize {
    if f_map[x] < f_map[n_idx] {
        f_map[x]
    } else {
        f_map[x] - 1
    }
}

/// All maps `{0..len} -> {0..base}` as tuples.
fn all_maps(base: usize, len: usize) -> Vec<Vec<usize>> {
    let mut out = vec![Vec::new()];
    for _ in 0..len {
        out = out.into_iter().flat_map(|p| (0..base).map(move |v| [p.clone(), vec![v]].concat())).collect();
    }
    out
}

fn distinct(values: &[usize]) -> usize {
    values.iter().collect::<std::collections::BTreeSet<_>>().len()
}

pub fn check_multi_round_capacity_and_adaptive_horizon() -> Result<J, String> {
    // 1. graph_profile_d separates all of 0..=n exactly when n <= 2d + 2 (d = 0..4, n = 0..14).
    let mut max_sep = Vec::new();
    for d in 0..5i64 {
        for n in 0..15i64 {
            let mut colliding = Vec::new();
            for i in 0..=n {
                for j in (i + 1)..=n {
                    if graph_profile_d(n, i, d) == graph_profile_d(n, j, d) {
                        colliding.push((i, j));
                    }
                }
            }
            if colliding.is_empty() != (n <= 2 * d + 2) {
                return Err(format!("Threshold iff failed at d={d}, n={n}"));
            }
            if n >= 2 * d + 3 {
                if !colliding.contains(&(d + 1, d + 2)) {
                    return Err(format!("Missing deep collision (d+1, d+2) at d={d}, n={n}"));
                }
                if graph_profile_d(n, d + 1, d) != (None, None) || graph_profile_d(n, d + 2, d) != (None, None) {
                    return Err(format!("Expected (None, None) deep profile at d={d}, n={n}"));
                }
            }
        }
        max_sep.push((d.to_string(), J::from(2 * d + 2)));
    }

    // 2. Adaptive radius len(tags) // 2 separates for n = 0..16.
    let mut adaptive = Vec::new();
    for n in 0..17i64 {
        let state = refl_state(n);
        let d_adapt = adaptive_radius(&state);
        if d_adapt != n / 2 || n > 2 * d_adapt + 2 {
            return Err(format!("Adaptive radius bound failed at n={n}"));
        }
        for i in 0..=n {
            for j in (i + 1)..=n {
                if graph_profile_d(n, i, d_adapt) == graph_profile_d(n, j, d_adapt) {
                    return Err(format!("Adaptive radius collision at n={n}, ({i}, {j})"));
                }
            }
        }
        adaptive.push((n.to_string(), J::from(d_adapt)));
    }

    // 3. Exhaustive pigeonhole for N = 2 and N = 4 histories, and compress_below.
    let mut pigeon = Vec::new();
    for (k, n_hist) in [(1usize, 2usize), (2, 4)] {
        let sub_m = n_hist - 1;
        let sub_injective = all_maps(sub_m, n_hist).iter().filter(|f| distinct(f) == n_hist).count();
        if sub_injective != 0 {
            return Err(format!("Unexpected injective map for N={n_hist}, M={sub_m}"));
        }
        let mut eq_injective = 0usize;
        for f in all_maps(n_hist, n_hist) {
            if distinct(&f) == n_hist {
                eq_injective += 1;
                let compressed: Vec<usize> = (0..n_hist - 1).map(|x| compress_below(&f, n_hist - 1, x)).collect();
                if compressed.iter().any(|&y| y >= n_hist - 1) || distinct(&compressed) != n_hist - 1 {
                    return Err(format!("compress_below failed on {f:?}"));
                }
            }
        }
        pigeon.push((
            k.to_string(),
            jobj! {
                "histories" => n_hist,
                "injective_at_2k_minus_1" => sub_injective,
                "injective_at_2k" => eq_injective,
            },
        ));
    }

    Ok(jobj! {
        "max_separated_n_by_d" => J::Obj(max_sep),
        "adaptive_radii" => J::Obj(adaptive),
        "all_adaptive_rounds_separated" => true,
        "pigeonhole_capacity_checks" => J::Obj(pigeon),
    })
}

pub fn run_all_checks() -> Result<J, String> {
    Ok(jobj! {
        "profile_preorder_hierarchy" => check_profile_preorder_hierarchy(3)?,
        "ten_stick_reflection" => check_ten_stick_reflection()?,
        "stick_carrier_threshold" => check_stick_carrier_threshold()?,
        "four_step_lift" => check_four_step_lift()?,
        "two_sheet_holonomy_census" => check_two_sheet_holonomy_census()?,
        "reflective_generator_and_depth_d" => check_reflective_generator_and_depth_d()?,
        "multi_round_capacity_and_adaptive_horizon" => check_multi_round_capacity_and_adaptive_horizon()?,
    })
}
