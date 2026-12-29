//! Causal order, boost invariance of the forward cone, and spacelike non-transitivity (`DER-12610`).
//!
//! Mirrors `fm/lean/Math/WitnessedDifference/CausalOrder.lean`:
//! - finite strict posets and bounded step reachability (`reach_in`), rank-increasing acyclicity,
//!   and the 3-vertex cycle counterexample;
//! - `(1+1)` rational events `(t, x)` with lightcone factorization `dt^2 - dx^2 = (dt - dx)(dt + dx)`;
//! - strict future-timelike relation `timelike_lt` preserved under every orthochronous normalized
//!   rational boost `(a, b)` (`a^2 - b^2 == 1` and `a + b > 0`);
//! - spacelike separation (`dt^2 - dx^2 < 0`): boost-invariant, non-transitive (`(0,0) ~ (1,2) ~ (2,0)`
//!   while `(2,0)` is future-timelike to `(0,0)`), and coordinate-time-reversing under `(5/4, 3/4)`.
//! Exact integer and `BigRational` arithmetic only; zero floating point.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed};

pub type Event = (BigRational, BigRational);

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

/// Bounded reachability in `k + 1` steps on `0..n`.
pub fn reach_in(n: usize, step: &[Vec<bool>], k: usize, u: usize, v: usize) -> bool {
    assert_square_rel(n, step, "reach_in");
    assert!(u < n && v < n, "reach_in: vertex index out of bounds");
    fn rec(n: usize, step: &[Vec<bool>], k: usize, u: usize, v: usize) -> bool {
        if k == 0 {
            return step[u][v];
        }
        (0..n).any(|w| step[u][w] && rec(n, step, k - 1, w, v))
    }
    rec(n, step, k, u, v)
}

/// Checks `irrefl` and `trans` of a boolean relation on `0..n`.
pub fn is_strict_poset(n: usize, rel: &[Vec<bool>]) -> bool {
    assert_square_rel(n, rel, "is_strict_poset");
    let irrefl = (0..n).all(|i| !rel[i][i]);
    let trans = (0..n).all(|i| {
        (0..n).all(|j| (0..n).all(|k| !(rel[i][j] && rel[j][k]) || rel[i][k]))
    });
    irrefl && trans
}

pub fn squared_interval(dt: &BigRational, dx: &BigRational) -> BigRational {
    dt * dt - dx * dx
}

pub fn is_normalized_orthochronous_boost(a: &BigRational, b: &BigRational) -> bool {
    a * a - b * b == BigRational::one() && (a + b).is_positive()
}

pub fn apply_boost(a: &BigRational, b: &BigRational, e: &Event) -> Event {
    (a * &e.0 - b * &e.1, a * &e.1 - b * &e.0)
}

/// Strict future-timelike order: `dt - dx > 0` and `dt + dx > 0`.
pub fn timelike_lt(e1: &Event, e2: &Event) -> bool {
    let dt = &e2.0 - &e1.0;
    let dx = &e2.1 - &e1.1;
    (&dt - &dx).is_positive() && (&dt + &dx).is_positive()
}

/// Spacelike separation: `(t2 - t1)^2 - (x2 - x1)^2 < 0`.
pub fn spacelike(e1: &Event, e2: &Event) -> bool {
    let dt = &e2.0 - &e1.0;
    let dx = &e2.1 - &e1.1;
    squared_interval(&dt, &dx).is_negative()
}
