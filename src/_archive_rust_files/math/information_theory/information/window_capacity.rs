//! DER-26, DER-100. The exact radius-d separation threshold on the reflective chain, the
//! adaptive horizon and the 2^k memory bound; coloured radius-d window capacity and the
//! exclusion of finite-alphabet local strategies.
//!
//! Lean modules mirrored:
//! * `ProfilePreorderAndGenerator` (DER-26, `fm/lean/Studies/ProfilePreorderAndGenerator.lean`):
//!   `reflState` (through its closed forms `chain_tagged_iff` etc.), `profile1`,
//!   `backwardHit`, `forwardHit`, `graphProfileD`, `graphProfileD_obstruction_of_ge`,
//!   `graphProfileD_inj_of_le`, `graphProfileD_separates_all_iff`, `adaptiveRadius`,
//!   `adaptiveRadius_reflState_bound`, `adaptive_radius_retains_full_separation_all_rounds`,
//!   `pigeonhole_inj_le`, `multi_round_memory_capacity_lower_bound`,
//!   `multi_round_memory_collision_of_lt_pow2`.
//! * `LocalStrategyCapacity` (DER-100, `fm/lean/LocalStrategyCapacity.lean`):
//!   `collision_of_lt`, `collision_forced_iff`, `encode`, `encode_inj`, `colourBall`,
//!   `colour_window_collision`, `capacity_bound`, `deBruijnColour`,
//!   `radius_one_separates_below_threshold`, `baseObstructed_iff`, `structuralColour`,
//!   `bare`, `depthTwo`, `stagewiseFreshMark`, `bare_clearsOn_iff`,
//!   `depthTwo_clearsOn_iff`, `stagewise_classification` (the clearing half),
//!   `radius_zero_minimum_alphabet`, `radiusTwoColour`, `radiusTwo_classification`,
//!   `signature_capacity`, `signature_capacity_exact`.
//!   The window construction and the forced-collision search follow part (3) of
//!   `scripts/check_sharp_observer_census.py` (`lyndon_de_bruijn`, `build_colouring`,
//!   `capacity_census`, `forced_collision_census`).
//!   Not mirrored: the `presence` and `valued` strategies and `class_nonvacuity`.
//!
//! Legacy source: new, no legacy Rust source. DER-100 reconstructs
//! 19L57G1@217130a61a1c591d42f746f7508ffa27b6f7b03b
//! `lean4/Derivation/{Pigeonhole,CapacityBound,LocalStrategy,G1Class}.lean`; the DER-26
//! Lean module records no pinned legacy revision.
//!
//! Bounds (task, comparison class, cost measure).
//! * Window capacity: task, separate every pair of distinct deep indices `d < i`,
//!   `i + d < n` of the chain; comparison class, views that factor through the radius-`d`
//!   colour window of a colouring with values below `k`; cost measure, the alphabet size
//!   `k` at fixed radius `d`. Clearing chain length `n` needs
//!   `n < k^(2d+1) + 2d + 2`.
//! * Radius threshold: task, separate all pairs of `{0..n}` by the endpoint-distance
//!   profile; comparison class, that profile at radius `d`; cost measure, the radius;
//!   exactly `n <= 2d + 2`.
//! * Memory: task, keep all `2^k` binary histories of length `k` distinct; comparison
//!   class, encoders into a memory carrier of `m` states; cost measure, `m`; needs
//!   `2^k <= m`.
//!
//! A mechanised mirror at the tested sizes only, not a proof of the general statements.

/// Lean `graphProfileD n i d = (backwardHit i d, forwardHit n i d)`.
pub fn graph_profile_d(n: usize, i: usize, d: usize) -> (Option<usize>, Option<usize>) {
    (if i <= d { Some(i) } else { None }, if n <= i + d { Some(n - i) } else { None })
}

/// Does the radius-`d` profile separate all pairs of `{0..n}`.
pub fn profile_separates_all(n: usize, d: usize) -> bool {
    (0..=n).all(|i| (0..i).all(|j| graph_profile_d(n, i, d) != graph_profile_d(n, j, d)))
}

/// Lean `adaptiveRadius (reflState n)`: half the tag count, and `reflState n` has `n` tags.
pub fn adaptive_radius(n: usize) -> usize {
    n / 2
}

/// Lean `collision_of_lt`: the first pair `p < q < len` with equal values, if any.
pub fn first_collision<T: PartialEq>(f: &[T]) -> Option<(usize, usize)> {
    (0..f.len()).find_map(|q| (0..q).find(|&p| f[p] == f[q]).map(|p| (p, q)))
}

/// Lean `encode k l`: base-`k` code of a list, first entry least significant.
pub fn encode(k: usize, l: &[usize]) -> usize {
    l.iter().rev().fold(0, |acc, x| acc * k + x)
}

/// Lean `colourBall colour i d`: the colours at `i - d, ..., i - d + 2d` (truncated
/// subtraction, as `ball`); positions beyond the list read `outside`.
pub fn colour_ball(colours: &[usize], outside: usize, i: usize, d: usize) -> Vec<usize> {
    (0..=2 * d).map(|t| colours.get(i.saturating_sub(d) + t).copied().unwrap_or(outside)).collect()
}

/// The windows of the deep indices `d < i`, `i + d < n` with `n = colours.len()`.
pub fn deep_windows(colours: &[usize], d: usize) -> Vec<Vec<usize>> {
    let n = colours.len();
    (d + 1..n.saturating_sub(d)).map(|i| colour_ball(colours, 0, i, d)).collect()
}

/// The capacity threshold `k^(2d+1) + 2d + 2`: from this chain length on two deep
/// windows coincide (Lean `colour_window_collision`).
pub fn threshold(k: usize, d: usize) -> usize {
    k.pow(2 * d as u32 + 1) + 2 * d + 2
}

/// A cyclic sequence of length `k^w` in which every word of length `w` occurs once
/// (Lyndon-word concatenation; the script's `lyndon_de_bruijn`).
pub fn lyndon_de_bruijn(k: usize, w: usize) -> Vec<usize> {
    let mut a: Vec<i64> = vec![-1];
    let mut out = Vec::new();
    while !a.is_empty() {
        *a.last_mut().unwrap() += 1;
        let m = a.len();
        if w % m == 0 {
            out.extend(a.iter().map(|&x| x as usize));
        }
        while a.len() < w {
            let v = a[a.len() - m];
            a.push(v);
        }
        while a.last() == Some(&(k as i64 - 1)) {
            a.pop();
        }
    }
    out
}

/// A colouring of `threshold(k, d) - 1` positions whose deep windows are pairwise distinct
/// (the script's `build_colouring`).
pub fn build_colouring(k: usize, d: usize) -> Vec<usize> {
    let cyc = lyndon_de_bruijn(k, 2 * d + 1);
    std::iter::once(0).chain((0..cyc.len() + 2 * d).map(|t| cyc[t % cyc.len()])).collect()
}

/// Lean `structuralColour n i = profileCode (profile1 (reflState n) i)`: tagged
/// (`1 <= i <= n`), has a predecessor (`1 <= i <= n`), has a successor (`i < n`).
pub fn structural_colour(n: usize, i: usize) -> usize {
    let inner = 1 <= i && i <= n;
    usize::from(inner) + 2 * usize::from(inner) + 4 * usize::from(i < n)
}

/// Lean `ClearsOn S n` through `baseObstructed_iff`: the view differs on every pair of
/// distinct middle points `1 <= i, j < n`.
pub fn clears_on(n: usize, view: &dyn Fn(usize) -> usize) -> bool {
    (1..n).all(|i| (1..i).all(|j| view(i) != view(j)))
}

/// Lean `radiusTwoColour`.
pub fn radius_two_colour(x: usize) -> usize {
    if x < 64 { ((4_980_111_296u64 >> x) & 1) as usize } else { 0 }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn radius_threshold() {
        // graphProfileD_separates_all_iff, graphProfileD_obstruction_of_ge,
        // adaptiveRadius_reflState_bound, adaptive_radius_retains_full_separation_all_rounds.
        for d in 0..=6usize {
            for n in 0..=20usize {
                assert_eq!(profile_separates_all(n, d), n <= 2 * d + 2, "n={n} d={d}");
                if n >= 2 * d + 3 {
                    assert_eq!(graph_profile_d(n, d + 1, d), (None, None));
                    assert_eq!(graph_profile_d(n, d + 2, d), (None, None));
                }
            }
        }
        for n in 0..=40usize {
            assert!(n <= 2 * adaptive_radius(n) + 2);
            assert!(profile_separates_all(n, adaptive_radius(n)));
        }
    }

    #[test]
    fn pigeonhole_and_memory() {
        // collision_forced_iff / pigeonhole_inj_le on every map N -> M with N, M <= 4;
        // multi_round_memory_capacity_lower_bound for k = 2 (4 histories).
        for n in 0..=4usize {
            for m in 1..=4usize {
                let all_collide = (0..m.pow(n as u32)).all(|code| {
                    let f: Vec<usize> = (0..n).map(|i| code / m.pow(i as u32) % m).collect();
                    first_collision(&f).is_some()
                });
                assert_eq!(all_collide, m < n, "N={n} M={m}");
            }
        }
        // signature_capacity_exact at w <= 2: signatures of w bits collide iff 2^w < n.
        for w in 0..=2usize {
            for n in 0..=5usize {
                let sigs = 1usize << w;
                let all_collide = (0..sigs.pow(n as u32)).all(|code| {
                    let f: Vec<usize> = (0..n).map(|i| code / sigs.pow(i as u32) % sigs).collect();
                    first_collision(&f).is_some()
                });
                assert_eq!(all_collide, sigs < n);
            }
        }
    }

    #[test]
    fn encode_injective() {
        // encode_lt and encode_inj on all lists of length 3 over 0..3.
        let lists: Vec<Vec<usize>> = (0..27usize).map(|c| vec![c % 3, c / 3 % 3, c / 9]).collect();
        let codes: Vec<usize> = lists.iter().map(|l| encode(3, l)).collect();
        assert!(codes.iter().all(|c| *c < 27));
        assert_eq!(first_collision(&codes), None);
        assert_eq!(encode(8, &[1, 2, 3]), 1 + 8 * 2 + 64 * 3);
    }

    #[test]
    fn capacity_census() {
        // DER-167 part (3) / DER-100: for the 12 pairs (k, d) with k <= 4, d <= 2,
        // k^(2d+1) <= 1100, a colouring of threshold - 1 positions has pairwise distinct
        // deep windows (1410 windows in all); one more position is refused.
        let mut lengths = Vec::new();
        let mut windows = 0;
        for k in 1..=4usize {
            for d in 0..=2usize {
                if k.pow(2 * d as u32 + 1) > 1100 {
                    continue;
                }
                let lst = build_colouring(k, d);
                assert_eq!(lst.len(), threshold(k, d) - 1);
                assert!(lst.iter().all(|c| *c < k));
                let ws = deep_windows(&lst, d);
                assert_eq!(ws.len(), k.pow(2 * d as u32 + 1));
                assert_eq!(first_collision(&ws), None, "k={k} d={d}");
                windows += ws.len();
                lengths.push(lst.len());
                let mut longer = lst.clone();
                longer.push(0);
                assert!(first_collision(&deep_windows(&longer, d)).is_some());
            }
        }
        assert_eq!(lengths, vec![2, 4, 6, 3, 11, 37, 4, 30, 248, 5, 67, 1029]);
        assert_eq!(windows, 1410);
    }

    #[test]
    fn forced_collisions() {
        // colour_window_collision at n = threshold, exhaustively: 8454 colourings over the
        // 7 pairs of the script, none with pairwise distinct deep windows.
        let mut total = 0usize;
        for (k, d) in [(1usize, 0usize), (1, 1), (1, 2), (2, 0), (3, 0), (4, 0), (2, 1)] {
            let n = threshold(k, d);
            for code in 0..k.pow(n as u32) {
                let lst: Vec<usize> = (0..n).map(|i| code / k.pow(i as u32) % k).collect();
                assert!(first_collision(&deep_windows(&lst, d)).is_some());
                total += 1;
            }
        }
        assert_eq!(total, 8454);
    }

    #[test]
    fn radius_one_fixture() {
        // radius_one_separates_below_threshold: deBruijnColour on the chain of length 11
        // (11 + 1 = 2^3 + 2 + 2) has 8 pairwise distinct deep windows 1 < i, i + 1 < 11.
        let colours: Vec<usize> = (0..11).map(|x| usize::from([4, 6, 7, 8].contains(&x))).collect();
        assert_eq!(11 + 1, threshold(2, 1));
        let ws = deep_windows(&colours, 1);
        assert_eq!(ws.len(), 8);
        assert_eq!(first_collision(&ws), None);
    }

    #[test]
    fn strategy_clearing_ranges() {
        // bare_clearsOn_iff (n < 3), depthTwo_clearsOn_iff (n <= 4), stagewise clears at
        // every n, radius_zero_minimum_alphabet (the colouring x mod k clears iff
        // n < k + 2 is attained; no colouring with k values clears beyond), and
        // radiusTwo_classification (clears iff n < 2^5 + 4 + 2 = 38).
        for n in 0..=12usize {
            assert_eq!(clears_on(n, &|i| structural_colour(n, i)), n < 3, "bare n={n}");
            let colours: Vec<usize> = (0..=n + 2).map(|x| structural_colour(n, x)).collect();
            let depth_two = |i: usize| encode(8, &colour_ball(&colours, 0, i, 1));
            assert_eq!(clears_on(n, &depth_two), n <= 4, "depthTwo n={n}");
            assert!(clears_on(n, &|x| if n >= 2 { x % (n - 1) } else { 0 }));
        }
        for k in 1..=3usize {
            for n in 0..=6usize {
                // every radius-0 view with k colours: view = colour
                let middle = n.saturating_sub(1);
                let exists = (0..k.pow(middle as u32)).any(|code| {
                    clears_on(n, &|i| code / k.pow(i as u32 - 1) % k)
                });
                assert_eq!(exists, n < k + 2, "k={k} n={n}");
            }
        }
        let colours: Vec<usize> = (0..64).map(radius_two_colour).collect();
        for n in 0..=44usize {
            let view = |i: usize| {
                if 2 < i && i + 2 < n { encode(2, &colour_ball(&colours, 0, i, 2)) } else { 32 + i }
            };
            assert_eq!(clears_on(n, &view), n < threshold(2, 2), "radiusTwo n={n}");
        }
        assert_eq!(threshold(2, 2), 38);
    }
}
