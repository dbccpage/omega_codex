//! Myrheim-Meyer ordering fraction, tie-reporting dimension classifier, Hasse cover, and Mobius inversion (`DER-12612`).
//!
//! Mirrors `fm/lean/Math/WitnessedDifference/MyrheimMeyer.lean`:
//! - exact strict relation count on the `n x n` 2D causal diamond (`N = n^2` vertices):
//!   `4 * C_strict(n) = n^2 (n - 1) (n + 3)`, total unordered pairs `P(n) = n^2 (n^2 - 1) / 2`,
//!   and exact ordering fraction `r(n) = (n + 3) / (2 (n + 1))` for `n >= 2`;
//! - tie-reporting rational classifier against `[1, 1/2, 8/35, 1/10]` (`d = 1, 2, 3, 4`):
//!   `n = 2 -> [1]`, `n = 3 -> [1, 2]`, `n >= 4 -> [2]`;
//! - unique Hasse cover (`hasse`) and transitive closure reconstruction on finite strict posets;
//! - exact integer Mobius matrix `mu` with `(mu * zeta)(u, v) = [u == v]`.
//! Exact integer and `BigRational` arithmetic only; zero floating point.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Signed;

pub fn rat_i64(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

pub fn rat_frac(num: i64, den: i64) -> BigRational {
    BigRational::new(BigInt::from(num), BigInt::from(den))
}

fn assert_square_rel(n: usize, rel: &[Vec<bool>], caller: &str) {
    assert_eq!(rel.len(), n, "{caller}: outer length must equal n");
    assert!(
        rel.iter().all(|row| row.len() == n),
        "{caller}: every row length must equal n"
    );
}

/// Direct enumeration of strict pairs `(u1, v1) <_strict (u2, v2)` (`u1 <= u2, v1 <= v2`, not equal)
/// in `{0..n-1} x {0..n-1}`.
pub fn diamond_strict_count_enum(n: usize) -> u64 {
    let mut count = 0u64;
    for u1 in 0..n {
        for v1 in 0..n {
            for u2 in u1..n {
                for v2 in v1..n {
                    if u1 != u2 || v1 != v2 {
                        count = count
                            .checked_add(1)
                            .expect("diamond_strict_count_enum overflow");
                    }
                }
            }
        }
    }
    count
}

pub fn diamond_total_pairs(n: usize) -> u64 {
    let n64 = u64::try_from(n).expect("diamond_total_pairs n overflow");
    let nv = n64.checked_mul(n64).expect("diamond_total_pairs n^2 overflow");
    nv.checked_mul(nv.saturating_sub(1))
        .expect("diamond_total_pairs nv*(nv-1) overflow")
        / 2
}

/// Exact ordering fraction `C_strict(n) / P(n)` (`n >= 2`).
pub fn diamond_ordering_fraction_enum(n: usize) -> BigRational {
    assert!(n >= 2);
    BigRational::new(
        BigInt::from(diamond_strict_count_enum(n)),
        BigInt::from(diamond_total_pairs(n)),
    )
}

/// Closed-form ordering fraction `(n + 3) / (2 * (n + 1))` (`diamond_ordering_fraction`).
pub fn diamond_ordering_fraction_closed(n: usize) -> BigRational {
    assert!(n >= 2);
    let nb = BigInt::from(n);
    BigRational::new(&nb + BigInt::from(3), BigInt::from(2) * (&nb + BigInt::from(1)))
}

pub fn mm_reference_fraction(d: usize) -> BigRational {
    match d {
        1 => rat_i64(1),
        2 => rat_frac(1, 2),
        3 => rat_frac(8, 35),
        4 => rat_frac(1, 10),
        _ => rat_i64(0),
    }
}

/// Returns all `d in [1, 2, 3, 4]` minimizing `|r - mm_reference_fraction(d)|`, reporting ties explicitly.
pub fn classify_dim(r: &BigRational) -> Vec<usize> {
    let dims = [1usize, 2, 3, 4];
    let dists: Vec<(usize, BigRational)> = dims
        .iter()
        .map(|&d| (d, (r - mm_reference_fraction(d)).abs()))
        .collect();
    dims.into_iter()
        .filter(|&d| {
            let my_dist = &dists.iter().find(|(dd, _)| *dd == d).unwrap().1;
            dists.iter().all(|(_, other)| my_dist <= other)
        })
        .collect()
}

/// Hasse cover links `u -> v`: `rel[u][v]` with no `w` satisfying `rel[u][w] && rel[w][v]`.
pub fn hasse_cover(n: usize, rel: &[Vec<bool>]) -> Vec<Vec<bool>> {
    assert_square_rel(n, rel, "hasse_cover");
    (0..n)
        .map(|u| {
            (0..n)
                .map(|v| rel[u][v] && !(0..n).any(|w| rel[u][w] && rel[w][v]))
                .collect()
        })
        .collect()
}

/// Transitive closure of a boolean relation on `0..n` via Warshall steps.
pub fn transitive_closure(n: usize, sub: &[Vec<bool>]) -> Vec<Vec<bool>> {
    assert_square_rel(n, sub, "transitive_closure");
    let mut reach = sub.to_vec();
    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                if reach[i][k] && reach[k][j] {
                    reach[i][j] = true;
                }
            }
        }
    }
    reach
}

/// Exact Mobius matrix `mu[u][v]` on a topologically ordered strict poset `rel` (`rel[u][v] => u < v`).
pub fn mobius_matrix_topological(n: usize, rel: &[Vec<bool>]) -> Vec<Vec<i64>> {
    assert_square_rel(n, rel, "mobius_matrix_topological");
    for u in 0..n {
        for v in 0..=u {
            assert!(
                !rel[u][v],
                "mobius_matrix_topological: relation must be strictly upper-triangular (rel[{u}][{v}] is true)"
            );
        }
    }
    let mut mu = vec![vec![0i64; n]; n];
    for i in 0..n {
        mu[i][i] = 1;
    }
    for gap in 1..n {
        for u in 0..(n - gap) {
            let v = u + gap;
            if rel[u][v] {
                let mut s = -mu[u][u];
                for w in (u + 1)..v {
                    if rel[u][w] && rel[w][v] {
                        s = s
                            .checked_sub(mu[u][w])
                            .expect("mobius_matrix_topological overflow");
                    }
                }
                mu[u][v] = s;
            }
        }
    }
    mu
}

/// Zeta matrix `zeta[u][v] = 1` iff `u == v || rel[u][v]`.
pub fn zeta_matrix(n: usize, rel: &[Vec<bool>]) -> Vec<Vec<i64>> {
    assert_square_rel(n, rel, "zeta_matrix");
    (0..n)
        .map(|u| {
            (0..n)
                .map(|v| i64::from(u == v || rel[u][v]))
                .collect()
        })
        .collect()
}
