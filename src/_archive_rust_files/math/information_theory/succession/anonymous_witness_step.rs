//! DER-16118 (`ANONYMOUS-WITNESS-STEP`).
//!
//! Finite census of `fm/lean/Math/WitnessedDifference/AnonymousWitnessStep.lean`:
//! `swap_twice`, `fixed_of_third_site`, `no_new_observation`, and
//! `bool_escape_ends`.
//!
//! Task: decide whether one deterministic unary update that commutes with
//! every transposition moves a site, and whether a later observation then
//! differs from the initial value. Comparison class: carriers `0..n` for
//! `n` from `0` through `5`, every total step on that carrier, and every
//! observation of that carrier into `{0, 1}`, read along runs of length
//! `0` through `8`. Cost measure: the number of sites. A carrier of size
//! `2` has no third site, so fixedness is not claimed there. The census
//! does not replace the statement for every carrier.
//!
//! Task: on `Bool`, decide whether the second iterate equals the start or
//! equals the first iterate. Comparison class: all four endomaps of `Bool`
//! and both points. Cost measure: two applications of the step. This check
//! is exhaustive for `Bool` and is not stated for another carrier.
//!
//! This node prices `OWE-07` and does not discharge it. A supplied
//! allocator, order, or active update stays a term.

/// Largest carrier in the census. Size `6` and above are not scanned.
pub const CENSUS_SITES_MAX: usize = 5;

/// Longest run read by the observation census, inclusive.
pub const RUN_STEPS_MAX: usize = 8;

/// Observation labels are `0..OBSERVATION_LABELS`.
pub const OBSERVATION_LABELS: usize = 2;

/// Lean `swap` on the carrier `0..n`. A site outside that carrier is refused.
pub fn swap(n: usize, a: usize, b: usize, x: usize) -> Option<usize> {
    if a >= n || b >= n || x >= n {
        return None;
    }
    Some(if x == a {
        b
    } else if x == b {
        a
    } else {
        x
    })
}

/// `swap a b (swap a b x) = x` for every triple of sites on `0..n`.
pub fn swap_twice_holds(n: usize) -> bool {
    for a in 0..n {
        for b in 0..n {
            for x in 0..n {
                let Some(once) = swap(n, a, b, x) else {
                    return false;
                };
                let Some(twice) = swap(n, a, b, once) else {
                    return false;
                };
                if twice != x {
                    return false;
                }
            }
        }
    }
    true
}

/// Lean third-site hypothesis: every distinct pair has a site outside both.
/// Vacuous on the empty carrier and on a singleton. False exactly at size `2`
/// among the sizes this census can name without a further bound.
pub fn has_third_site(n: usize) -> bool {
    for x in 0..n {
        for y in 0..n {
            if x != y && !(0..n).any(|z| z != x && z != y) {
                return false;
            }
        }
    }
    true
}

/// The identity table on `0..n`.
pub fn identity(n: usize) -> Vec<usize> {
    (0..n).collect()
}

/// The transposition of `a` and `b` as a step table. `None` outside the carrier.
pub fn transposition(n: usize, a: usize, b: usize) -> Option<Vec<usize>> {
    let mut step = Vec::with_capacity(n);
    for x in 0..n {
        step.push(swap(n, a, b, x)?);
    }
    Some(step)
}

/// Lean `Commutes`: `step (swap a b x) = swap a b (step x)` for every `a, b, x`.
pub fn commutes_with_every_transposition(step: &[usize]) -> bool {
    let n = step.len();
    if step.iter().any(|&y| y >= n) {
        return false;
    }
    for a in 0..n {
        for b in 0..n {
            for x in 0..n {
                let Some(swapped) = swap(n, a, b, x) else {
                    return false;
                };
                let Some(right) = swap(n, a, b, step[x]) else {
                    return false;
                };
                if step[swapped] != right {
                    return false;
                }
            }
        }
    }
    true
}

/// `step x = x` at every site of the table.
pub fn fixes_every_site(step: &[usize]) -> bool {
    step.iter().enumerate().all(|(x, &y)| y == x)
}

/// Visit every total step `0..n → 0..n`, in odometer order. One empty step when `n = 0`.
pub fn each_step(n: usize, mut visit: impl FnMut(&[usize])) {
    if n == 0 {
        visit(&[]);
        return;
    }
    let mut step = vec![0usize; n];
    loop {
        visit(&step);
        let mut i = 0;
        while i < n {
            step[i] += 1;
            if step[i] < n {
                break;
            }
            step[i] = 0;
            i += 1;
        }
        if i == n {
            return;
        }
    }
}

/// Visit every observation `0..n → 0..OBSERVATION_LABELS`. Refuses a carrier above the census.
pub fn each_binary_observation(n: usize, mut visit: impl FnMut(&[usize])) {
    if n > CENSUS_SITES_MAX {
        return;
    }
    if n == 0 {
        visit(&[]);
        return;
    }
    let mut obs = vec![0usize; n];
    loop {
        visit(&obs);
        let mut i = 0;
        while i < n {
            obs[i] += 1;
            if obs[i] < OBSERVATION_LABELS {
                break;
            }
            obs[i] = 0;
            i += 1;
        }
        if i == n {
            return;
        }
    }
}

/// Lean `fixed_of_third_site` on one census carrier.
///
/// `Some(true)` when the carrier has a third site for every distinct pair and
/// every commuting step is the identity, including the identity itself.
/// `Some(false)` when the third site is missing or a commuting step moves.
/// `None` above [`CENSUS_SITES_MAX`], which this function does not scan.
pub fn commuting_steps_fix_sites(n: usize) -> Option<bool> {
    if n > CENSUS_SITES_MAX {
        return None;
    }
    if !has_third_site(n) {
        return Some(false);
    }
    let mut saw_identity = false;
    let mut all_fixed = true;
    each_step(n, |step| {
        if !commutes_with_every_transposition(step) {
            return;
        }
        if fixes_every_site(step) {
            saw_identity = true;
        } else {
            all_fixed = false;
        }
    });
    Some(all_fixed && saw_identity)
}

/// Lean `run`. `None` when `x` or a step image leaves the carrier.
pub fn run(step: &[usize], x: usize, k: usize) -> Option<usize> {
    let n = step.len();
    if x >= n || step.iter().any(|&image| image >= n) {
        return None;
    }
    let mut site = x;
    for _ in 0..k {
        site = step[site];
    }
    Some(site)
}

/// `obs (run step x k) = obs x`. `None` when the run or the observation leaves the carrier.
pub fn observation_unchanged(step: &[usize], obs: &[usize], x: usize, k: usize) -> Option<bool> {
    let site = run(step, x, k)?;
    if obs.len() != step.len() || x >= obs.len() || site >= obs.len() {
        return None;
    }
    Some(obs[site] == obs[x])
}

/// Lean `no_new_observation` on one census carrier whose commuting steps are fixed.
///
/// The observation class is every map into `{0, 1}`. Runs stop at [`RUN_STEPS_MAX`].
/// `None` when the carrier is outside the census or has no third site, so this
/// function does not claim the observation law there.
pub fn observations_stay(n: usize) -> Option<bool> {
    if n > CENSUS_SITES_MAX || !has_third_site(n) {
        return None;
    }
    if commuting_steps_fix_sites(n) != Some(true) {
        return Some(false);
    }
    let step = identity(n);
    let mut ok = true;
    each_binary_observation(n, |obs| {
        for x in 0..n {
            for k in 0..=RUN_STEPS_MAX {
                if run(&step, x, k) != Some(x) || observation_unchanged(&step, obs, x, k) != Some(true)
                {
                    ok = false;
                }
            }
        }
    });
    Some(ok)
}

/// Lean `bool_escape_ends` for one endomap of `Bool`, at both points.
/// `step_false` and `step_true` are the two values of the step.
pub fn bool_escape_ends(step_false: bool, step_true: bool) -> bool {
    let step = |x: bool| if x { step_true } else { step_false };
    [false, true].into_iter().all(|x| {
        let once = step(x);
        let twice = step(once);
        twice == x || twice == once
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn swap_twice_returns_the_point() {
        for n in 0..=CENSUS_SITES_MAX {
            assert!(swap_twice_holds(n), "carrier {n}");
        }
        assert_eq!(swap(1, 0, 0, 1), None);
        assert_eq!(swap(CENSUS_SITES_MAX, 0, 1, 0), Some(1));
        assert_eq!(swap(CENSUS_SITES_MAX, 0, 1, 1), Some(0));
        assert_eq!(swap(CENSUS_SITES_MAX, 0, 1, 2), Some(2));
    }

    #[test]
    fn commuting_step_with_a_third_site_fixes_every_site() {
        for n in 0..=CENSUS_SITES_MAX {
            if has_third_site(n) {
                assert_ne!(n, 2, "size 2 has no third site");
                assert_eq!(commuting_steps_fix_sites(n), Some(true), "carrier {n}");
            }
        }
        assert!(!has_third_site(2));
        assert_eq!(commuting_steps_fix_sites(2), Some(false));
        assert_eq!(commuting_steps_fix_sites(CENSUS_SITES_MAX + 1), None);
        let moved = transposition(2, 0, 1).expect("both sites lie on the two-site carrier");
        assert!(commutes_with_every_transposition(&moved));
        assert!(!fixes_every_site(&moved));
        assert!(commutes_with_every_transposition(&identity(2)));
    }

    #[test]
    fn observations_along_the_run_stay_at_the_initial_value() {
        for n in 0..=CENSUS_SITES_MAX {
            if has_third_site(n) {
                assert_eq!(observations_stay(n), Some(true), "carrier {n}");
            }
        }
        assert_eq!(observations_stay(2), None);
        let moved = transposition(2, 0, 1).expect("both sites lie on the two-site carrier");
        assert_eq!(observation_unchanged(&moved, &[0, 1], 0, 1), Some(false));
        assert_eq!(run(&identity(0), 0, 0), None);
    }

    #[test]
    fn bool_second_iterate_equals_the_start_or_the_first_iterate() {
        for code in 0..4u8 {
            let step_false = code & 1 == 1;
            let step_true = code & 2 == 2;
            assert!(bool_escape_ends(step_false, step_true), "code {code}");
        }
        assert!(bool_escape_ends(true, false));
        let negation = |x: bool| !x;
        assert_eq!(negation(negation(false)), false);
        let constant_false = |_x: bool| false;
        assert_eq!(constant_false(constant_false(true)), constant_false(true));
        assert!(!commutes_with_every_transposition(&[0, 0]));
    }
}
