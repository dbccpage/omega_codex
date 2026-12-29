//! Born weight readout and Mermin-Peres contextuality obstruction (`DER-12410`).
//!
//! Mirrors `fm/lean/Math/WitnessedDifference/BornPresentationBridge.lean`:
//! - exact presentation map `(a1, a2) -> a1^2 + a2^2` with `c = 2` Parseval balance under `H_2`;
//! - phase-erasing single-step insufficiency: `(1, 0)` and `(-1, 0)` share Born weight `1` yet
//!   produce distinct post-mix Born pairs `(4, 0)` and `(0, 4)` when paired with `(1, 0)`;
//! - Mermin-Peres `3 x 3` observable square on `Z[i]^4`: nine Hermitian involutions commuting
//!   within each row and column, row products `+I`, column products `+I, +I, -I`, and exhaustive
//!   refutation over all `2^9 = 512` context-independent `{+1, -1}` assignments.
//! Exact integer arithmetic only; zero floating point.

/// Gaussian integer `(re, im)` in `Z[i]`.
pub type Gi = (i64, i64);

#[inline]
pub fn gi_add(a: Gi, b: Gi) -> Gi {
    (
        a.0.checked_add(b.0).expect("gi_add real overflow"),
        a.1.checked_add(b.1).expect("gi_add imag overflow"),
    )
}

#[inline]
pub fn gi_sub(a: Gi, b: Gi) -> Gi {
    (
        a.0.checked_sub(b.0).expect("gi_sub real overflow"),
        a.1.checked_sub(b.1).expect("gi_sub imag overflow"),
    )
}

#[inline]
pub fn gi_mul(a: Gi, b: Gi) -> Gi {
    let (ar, ai, br, bi) = (
        i128::from(a.0),
        i128::from(a.1),
        i128::from(b.0),
        i128::from(b.1),
    );
    let re = (ar * br)
        .checked_sub(ai * bi)
        .and_then(|v| i64::try_from(v).ok())
        .expect("gi_mul real overflow");
    let im = (ar * bi)
        .checked_add(ai * br)
        .and_then(|v| i64::try_from(v).ok())
        .expect("gi_mul imag overflow");
    (re, im)
}

#[inline]
pub fn gi_conj(a: Gi) -> Gi {
    (a.0, a.1.checked_neg().expect("gi_conj imag overflow"))
}

/// Born quadratic weight `|z|^2 = re^2 + im^2`.
#[inline]
pub fn born_weight(z: Gi) -> i64 {
    let (zr, zi) = (i128::from(z.0), i128::from(z.1));
    (zr * zr)
        .checked_add(zi * zi)
        .and_then(|v| i64::try_from(v).ok())
        .expect("born_weight overflow")
}

/// Two-path balanced mixer `(a + b, a - b)`.
#[inline]
pub fn h2_step(a: Gi, b: Gi) -> (Gi, Gi) {
    (gi_add(a, b), gi_sub(a, b))
}

/// `4 x 4` matrix over `Z[i]`.
pub type Mat4Gi = [[Gi; 4]; 4];

pub fn mat4_id() -> Mat4Gi {
    let mut m = [[(0, 0); 4]; 4];
    for i in 0..4 {
        m[i][i] = (1, 0);
    }
    m
}

pub fn mat4_neg_id() -> Mat4Gi {
    let mut m = [[(0, 0); 4]; 4];
    for i in 0..4 {
        m[i][i] = (-1, 0);
    }
    m
}

pub fn mat4_mul(a: &Mat4Gi, b: &Mat4Gi) -> Mat4Gi {
    let mut out = [[(0, 0); 4]; 4];
    for r in 0..4 {
        for c in 0..4 {
            let mut acc = (0, 0);
            for k in 0..4 {
                acc = gi_add(acc, gi_mul(a[r][k], b[k][c]));
            }
            out[r][c] = acc;
        }
    }
    out
}

pub fn mat4_adj(a: &Mat4Gi) -> Mat4Gi {
    let mut out = [[(0, 0); 4]; 4];
    for r in 0..4 {
        for c in 0..4 {
            out[r][c] = gi_conj(a[c][r]);
        }
    }
    out
}

pub fn kron2(a: [[Gi; 2]; 2], b: [[Gi; 2]; 2]) -> Mat4Gi {
    let mut out = [[(0, 0); 4]; 4];
    for i in 0..2 {
        for j in 0..2 {
            for k in 0..2 {
                for l in 0..2 {
                    out[2 * i + k][2 * j + l] = gi_mul(a[i][j], b[k][l]);
                }
            }
        }
    }
    out
}

/// Returns the nine `4 x 4` `Z[i]` observables of the Mermin-Peres `3 x 3` grid:
/// Row 0: `I⊗Z, Z⊗I, Z⊗Z`
/// Row 1: `X⊗I, I⊗X, X⊗X`
/// Row 2: `X⊗Z, Z⊗X, Y⊗Y`
pub fn mermin_peres_grid() -> [[Mat4Gi; 3]; 3] {
    let i2 = [[(1, 0), (0, 0)], [(0, 0), (1, 0)]];
    let x2 = [[(0, 0), (1, 0)], [(1, 0), (0, 0)]];
    let y2 = [[(0, 0), (0, -1)], [(0, 1), (0, 0)]];
    let z2 = [[(1, 0), (0, 0)], [(0, 0), (-1, 0)]];
    [
        [kron2(i2, z2), kron2(z2, i2), kron2(z2, z2)],
        [kron2(x2, i2), kron2(i2, x2), kron2(x2, x2)],
        [kron2(x2, z2), kron2(z2, x2), kron2(y2, y2)],
    ]
}

/// Exhaustively checks all `2^9 = 512` context-independent `{+1, -1}` value tables against
/// the three row equations (`+1`) and three column equations (`+1, +1, -1`). Returns the count
/// of satisfying tables (`0`).
pub fn count_noncontextual_mermin_peres_assignments() -> usize {
    let mut valid = 0usize;
    for mask in 0u16..512 {
        let val = |r: usize, c: usize| -> i64 {
            let bit = (mask >> (3 * r + c)) & 1;
            if bit == 0 { 1 } else { -1 }
        };
        let rows_ok = (0..3).all(|r| val(r, 0) * val(r, 1) * val(r, 2) == 1);
        let col0_ok = val(0, 0) * val(1, 0) * val(2, 0) == 1;
        let col1_ok = val(0, 1) * val(1, 1) * val(2, 1) == 1;
        let col2_ok = val(0, 2) * val(1, 2) * val(2, 2) == -1;
        if rows_ok && col0_ok && col1_ok && col2_ok {
            valid += 1;
        }
    }
    valid
}
