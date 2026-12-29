//! DER-344. The path sum on finite paths and its composition law.
//!
//! This mirror uses checked integer arithmetic on a supplied kernel and list
//! of configurations. Repeated entries contribute with their multiplicity.

/// A one-step amplitude on the configurations `0..n`: `k[a][b]`.
pub type Kernel = Vec<Vec<i128>>;

fn entry(k: &Kernel, a: usize, b: usize) -> Option<i128> {
    k.get(a)?.get(b).copied()
}

fn valid_inputs(k: &Kernel, cfg: &[usize], a: usize, b: usize) -> bool {
    a < k.len()
        && b < k.len()
        && cfg.iter().all(|&x| x < k.len())
        && k.iter().all(|row| row.len() == k.len())
}

/// The amplitude from `a` to `b` with `n` middle configurations.
/// Invalid indices and overflowing intermediate arithmetic return `None`.
pub fn amp(k: &Kernel, cfg: &[usize], n: usize, a: usize, b: usize) -> Option<i128> {
    if !valid_inputs(k, cfg, a, b) {
        return None;
    }
    if n == 0 {
        return entry(k, a, b);
    }
    if cfg.is_empty() {
        return Some(0);
    }

    // At each step, retain the amplitudes from each source to the fixed end b.
    let mut column: Vec<_> = k.iter().map(|row| row[b]).collect();
    let mut next = vec![0; k.len()];
    for step in 0..n {
        let sum_from = |source: usize| {
            cfg.iter().try_fold(0i128, |sum, &x| {
                sum.checked_add(k[source][x].checked_mul(column[x])?)
            })
        };
        if step == n - 1 {
            return sum_from(a);
        }
        // Only configurations occurring in the declared sum feed the next step.
        for &source in cfg {
            next[source] = sum_from(source)?;
        }
        std::mem::swap(&mut column, &mut next);
    }
    unreachable!("a positive number of middle configurations yields a sum")
}

/// Enumerate the words with `n` entries drawn from `cfg`.
/// Counts or allocations outside the representation return `None`.
pub fn words(cfg: &[usize], n: usize) -> Option<Vec<Vec<usize>>> {
    if n == 0 {
        return Some(vec![Vec::new()]);
    }
    if cfg.is_empty() {
        return Some(Vec::new());
    }
    let count = cfg.len().checked_pow(u32::try_from(n).ok()?)?;
    let mut out = Vec::new();
    out.try_reserve_exact(count).ok()?;
    for index in 0..count {
        let mut word = Vec::new();
        word.try_reserve_exact(n).ok()?;
        word.resize(n, cfg[0]);
        let mut rest = index;
        for value in word.iter_mut().rev() {
            *value = cfg[rest % cfg.len()];
            rest /= cfg.len();
        }
        out.push(word);
    }
    Some(out)
}

/// Weight of the path from `a` through `mids` to `b`.
pub fn path_weight(k: &Kernel, a: usize, mids: &[usize], b: usize) -> Option<i128> {
    let mut at = b;
    let mut weight = 1i128;
    for from in mids.iter().rev().copied().chain(std::iter::once(a)) {
        weight = entry(k, from, at)?.checked_mul(weight)?;
        at = from;
    }
    Some(weight)
}

/// The explicit sum over words used to check the dynamic evaluation.
pub fn sum_over_paths(k: &Kernel, cfg: &[usize], n: usize, a: usize, b: usize) -> Option<i128> {
    if !valid_inputs(k, cfg, a, b) {
        return None;
    }
    words(cfg, n)?.iter().try_fold(0i128, |sum, word| {
        sum.checked_add(path_weight(k, a, word, b)?)
    })
}

/// The sign `(-1)^s`.
pub fn sign(s: u64) -> i128 {
    if s % 2 == 0 {
        1
    } else {
        -1
    }
}

/// The squared difference of two configurations. Widen before squaring.
pub fn sq(x: u64, y: u64) -> u128 {
    let d = u128::from(x.abs_diff(y));
    d * d
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every kernel on `0..n` with entries drawn from `vals`, by index.
    fn kernel(n: usize, vals: &[i128], mut code: usize) -> Kernel {
        let mut k = vec![vec![0i128; n]; n];
        for row in k.iter_mut() {
            for e in row.iter_mut() {
                *e = vals[code % vals.len()];
                code /= vals.len();
            }
        }
        k
    }

    /// `amp_compose` on all 625 kernels on two configurations with entries in
    /// {-2, -1, 0, 1, 3}, for all `m, n <= 3` and all ends; also with a listed set that
    /// repeats and one that omits a configuration (the Lean statement takes any list).
    #[test]
    fn composition_is_exact_on_two_configurations() {
        let vals = [-2i128, -1, 0, 1, 3];
        let lists: [&[usize]; 3] = [&[0, 1], &[1, 1, 0], &[1]];
        let mut cases = 0u64;
        for code in 0..625 {
            let k = kernel(2, &vals, code);
            for cfg in lists {
                for m in 0..=3 {
                    for n in 0..=3 {
                        for a in 0..2 {
                            for b in 0..2 {
                                let cut: i128 = cfg
                                    .iter()
                                    .map(|&x| {
                                        amp(&k, cfg, m, a, x).unwrap()
                                            * amp(&k, cfg, n, x, b).unwrap()
                                    })
                                    .sum();
                                assert_eq!(amp(&k, cfg, m + n + 1, a, b), Some(cut));
                                cases += 1;
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(cases, 625 * 3 * 16 * 4);
    }

    /// `amp_compose` and `amp_eq_sum_over_paths` on all 512 kernels on three configurations
    /// with entries in {-1, 1} (signs), `m + n + 1 <= 4`.
    #[test]
    fn composition_and_path_sum_on_three_sign_configurations() {
        let cfg = [0usize, 1, 2];
        for code in 0..512 {
            let k = kernel(3, &[-1, 1], code);
            for a in 0..3 {
                for b in 0..3 {
                    for n in 0..=4 {
                        assert_eq!(
                            amp(&k, &cfg, n, a, b).unwrap(),
                            sum_over_paths(&k, &cfg, n, a, b).unwrap()
                        );
                    }
                    for m in 0..=1 {
                        for n in 0..=2 {
                            let cut: i128 = cfg
                                .iter()
                                .map(|&x| {
                                    amp(&k, &cfg, m, a, x).unwrap()
                                        * amp(&k, &cfg, n, x, b).unwrap()
                                })
                                .sum();
                            assert_eq!(amp(&k, &cfg, m + n + 1, a, b), Some(cut));
                        }
                    }
                }
            }
        }
    }

    /// `amp_eq_sum_over_paths` on all 625 kernels on two configurations, `n <= 5`; the
    /// number of paths is `|cfg|^n`.
    #[test]
    fn amplitude_is_the_sum_over_paths() {
        let vals = [-2i128, -1, 0, 1, 3];
        let cfg = [0usize, 1];
        for n in 0..=5 {
            assert_eq!(words(&cfg, n).unwrap().len(), 1 << n);
        }
        for code in 0..625 {
            let k = kernel(2, &vals, code);
            for n in 0..=5 {
                for a in 0..2 {
                    for b in 0..2 {
                        assert_eq!(
                            amp(&k, &cfg, n, a, b).unwrap(),
                            sum_over_paths(&k, &cfg, n, a, b).unwrap()
                        );
                    }
                }
            }
        }
    }

    /// The amplitude is not the weight of any single path in general: for the all-ones
    /// kernel it counts the paths.
    #[test]
    fn all_ones_kernel_counts_paths() {
        let k = vec![vec![1i128; 3]; 3];
        let cfg = [0usize, 1, 2];
        for n in 0..=5u32 {
            assert_eq!(amp(&k, &cfg, n as usize, 0, 2), Some(3i128.pow(n)));
        }
    }

    /// Lean `sign_two_step`, `sign_single_sum_zero`, `sign_linear_cancels`.
    #[test]
    fn sign_fixtures() {
        let k: Kernel = (0..2u64)
            .map(|x| (0..2u64).map(|y| sign((sq(x, y) % 2) as u64)).collect())
            .collect();
        let cfg = [0usize, 1];
        for a in 0..2 {
            for b in 0..2 {
                assert_eq!(amp(&k, &cfg, 1, a, b), Some(2 * k[a][b]));
            }
        }
        assert_eq!((0..2u64).map(|y| sign(y * y)).sum::<i128>(), 0);
        assert_eq!((0..2u64).map(sign).sum::<i128>(), 0);
    }

    #[test]
    fn path_sum_rejects_invalid_input_and_overflow() {
        let malformed = vec![vec![1, 2]];
        let huge = vec![vec![i128::MAX]];
        let ones = vec![vec![1, 1], vec![1, 1]];

        assert_eq!(amp(&malformed, &[0], 1, 0, 0), None);
        assert_eq!(amp(&ones, &[2], 1, 0, 0), None);
        assert_eq!(amp(&ones, &[0], 1, 0, 2), None);
        assert_eq!(amp(&ones, &[], 1, 0, 0), Some(0));
        assert_eq!(amp(&huge, &[0], 1, 0, 0), None);
        assert_eq!(sum_over_paths(&huge, &[0], 1, 0, 0), None);
        assert_eq!(amp(&ones, &[0, 1], 127, 0, 0), None);
        assert_eq!(path_weight(&ones, 0, &[2], 0), None);
        assert!(words(&[0, 1], usize::BITS as usize).is_none());
        assert_eq!(sq(0, u64::MAX), u128::from(u64::MAX).pow(2));
        assert_eq!(words(&[1, 1, 0], 1), Some(vec![vec![1], vec![1], vec![0]]));
    }

    /// Beyond the Lean fixture: on `0..n` with the squared-difference cost and signs, the
    /// middle sum is `n` times the sign of the direct step. The reason is parity:
    /// `(x - a)^2 + (b - x)^2` has the parity of `a + b`, so no term depends on `x`.
    /// Witnessed for `n = 2, 3, 4, 6` only.
    #[test]
    fn sign_middle_sum_on_larger_sets() {
        for n in [2usize, 3, 4, 6] {
            let k: Kernel = (0..n as u64)
                .map(|x| (0..n as u64).map(|y| sign((sq(x, y) % 2) as u64)).collect())
                .collect();
            let cfg: Vec<usize> = (0..n).collect();
            for a in 0..n {
                for b in 0..n {
                    assert_eq!(amp(&k, &cfg, 1, a, b), Some(n as i128 * k[a][b]));
                }
            }
        }
    }
}
