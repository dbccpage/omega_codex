//! Integer recomputation of sample identities behind Slices S1-S8 (One Way of Seeing).
//!
//! What the code checks, and no more:
//! - S1: counting cost and weighted counting cost of one sample window.
//! - S2: the two-setting table: entries nonnegative, each setting sums to 4, both marginals
//!   are 2, the correlation combination has numerator 16, and the counting defect of the unit
//!   pair is +4.
//! - S3: q * cost([1, 0]) <= |q + p| + |p| for q in 1..7, p in -10..10, and one asymmetry
//!   witness at t = -1.
//! - S4: (x + y)^2 <= 2 (x^2 + y^2) for x, y in -5..5, and (x + y)^2 <= 8 when
//!   x^2 + y^2 <= 4. The two "8 against 4" lines are arithmetic on literals (2^2 + 2^2 = 8 and
//!   2^2 + 0^2 = 4); they restate the witness values and test nothing else.
//! - S5: one quadratic-conserving, quartic-non-conserving sample (1348 against 2402), and one
//!   pair in Z[sqrt 2] whose order relation changes under conjugation.
//! - S6: among 2 x 2 integer matrices with entries in -2..2, exactly 8 preserve the l1 cost on
//!   the four test vectors (1,0), (0,1), (1,1), (1,-1).
//! - S7/S8: on 9 integer pairs, the parallelogram identity, the polarisation identity
//!   P(u, v) = 4 <u, v> and P(u, v)^2 <= 16 N(u) N(v) for N(u) = u0^2 + u1^2.
//!
//! The earlier description of this check also named cone self-duality, a zero-pairing sector
//! split, bi-additivity, Z-homogeneity, reciprocity and uniqueness; none of those is computed
//! here, so they are not claimed.

use crate::pyjson::J;

pub fn cost(pres: &[i64]) -> i64 {
    pres.iter().map(|x| x.abs()).sum()
}

pub fn wcost(weights: &[i64], pres: &[i64]) -> i64 {
    weights.iter().zip(pres).map(|(w, x)| w * x.abs()).sum()
}

/// Entrywise sum; the longer list keeps its tail.
pub fn padd(u: &[i64], v: &[i64]) -> Vec<i64> {
    (0..u.len().max(v.len())).map(|i| u.get(i).unwrap_or(&0) + v.get(i).unwrap_or(&0)).collect()
}

pub fn pneg(u: &[i64]) -> Vec<i64> {
    u.iter().map(|x| -x).collect()
}

pub fn psmul(t: i64, u: &[i64]) -> Vec<i64> {
    u.iter().map(|x| t * x).collect()
}

pub fn tbl(x: bool, y: bool, a: bool, b: bool) -> i64 {
    if (a != b) == (x && y) {
        2
    } else {
        0
    }
}

pub fn corr(x: bool, y: bool) -> i64 {
    tbl(x, y, false, false) - tbl(x, y, false, true) - tbl(x, y, true, false) + tbl(x, y, true, true)
}

/// Elements a + b sqrt 2 of Z[sqrt 2] as (a, b).
pub type Qs2 = (i64, i64);

pub fn qs2_mul(x: Qs2, y: Qs2) -> Qs2 {
    (x.0 * y.0 + 2 * x.1 * y.1, x.0 * y.1 + x.1 * y.0)
}

pub fn qs2_add(x: Qs2, y: Qs2) -> Qs2 {
    (x.0 + y.0, x.1 + y.1)
}

pub fn qs2_sub(x: Qs2, y: Qs2) -> Qs2 {
    (x.0 - y.0, x.1 - y.1)
}

pub fn qs2_conj(x: Qs2) -> Qs2 {
    (x.0, -x.1)
}

pub fn qs2_nonneg(x: Qs2) -> bool {
    let (a, b) = x;
    (a >= 0 && b >= 0) || (a >= 0 && b < 0 && 2 * b * b <= a * a) || (a < 0 && b >= 0 && a * a <= 2 * b * b)
}

pub fn g_half(x: Qs2) -> i64 {
    x.0 * x.0 + 2 * (x.1 * x.1)
}

fn need(cond: bool, what: &str) -> Result<(), String> {
    if cond {
        Ok(())
    } else {
        Err(format!("check failed: {what}"))
    }
}

/// Run every check; the first failure is returned as an error naming it.
pub fn run_all_checks() -> Result<J, String> {
    let bools = [false, true];
    // S1
    let sample = [-3, 0, 4, -2];
    let weights = [2, 5, 3, 7];
    need(cost(&sample) == 9, "S1 cost")?;
    need(wcost(&weights, &sample) == 2 * 3 + 5 * 0 + 3 * 4 + 7 * 2, "S1 weighted cost")?;

    // S2
    for x in bools {
        for y in bools {
            let total: i64 = bools.iter().flat_map(|a| bools.iter().map(move |b| tbl(x, y, *a, *b))).sum();
            need(total == 4, "S2 total")?;
            for a in bools {
                need(tbl(x, y, a, false) + tbl(x, y, a, true) == 2, "S2 first marginal")?;
            }
            for b in bools {
                need(tbl(x, y, false, b) + tbl(x, y, true, b) == 2, "S2 second marginal")?;
                for a in bools {
                    need(tbl(x, y, a, b) >= 0, "S2 nonnegativity")?;
                }
            }
        }
    }
    let chsh_num = corr(false, false) + corr(false, true) + corr(true, false) - corr(true, true);
    need(chsh_num == 16, "S2 correlation numerator")?;
    let (u0, v0) = ([1, 0], [0, 1]);
    let defect = cost(&padd(&u0, &v0)).pow(2) + cost(&padd(&u0, &pneg(&v0))).pow(2)
        - 2 * (cost(&u0).pow(2) + cost(&v0).pow(2));
    need(defect == 4, "S2 counting defect")?;

    // S3
    for q in 1..8i64 {
        for p in -10..11i64 {
            need(q * cost(&[1, 0]) <= (q + p).abs() + p.abs(), "S3 independence")?;
        }
    }
    need(cost(&padd(&[1, -1], &psmul(-1, &[1, 0]))) == 1 && cost(&[1, -1]) == 2, "S3 asymmetry witness")?;

    // S4 (the first two lines are arithmetic on literals, see the module note)
    let (ceiling_e1, ceiling_e2): (i64, i64) = (1 + 1, 1 - (-1));
    need(ceiling_e1.pow(2) + ceiling_e2.pow(2) == 8, "S4 witness value")?;
    let (agree_e1, agree_e2): (i64, i64) = (1 + 1, 1 - 1);
    need(agree_e1.pow(2) + agree_e2.pow(2) == 4, "S4 agreeing value")?;
    for x in -5..6i64 {
        for y in -5..6i64 {
            need((x + y).pow(2) <= 2 * (x * x + y * y), "S4 bound")?;
            if x * x + y * y <= 4 {
                need((x + y).pow(2) <= 8, "S4 capacity bound")?;
            }
        }
    }

    // S5
    let before = [3i64, 4, 0];
    let after = [7i64, -1, 0];
    let quad_before: i64 = before.iter().map(|x| x.pow(2)).sum();
    let quad_after: i64 = after.iter().map(|x| x.pow(2)).sum();
    need(2 * quad_before == 50 && quad_after == 50, "S5 quadratic")?;
    let quart_before: i64 = before.iter().map(|x| x.pow(4)).sum();
    let quart_after: i64 = after.iter().map(|x| x.pow(4)).sum();
    need(4 * quart_before == 1348 && 1348 != quart_after && quart_after == 2402, "S5 quartic")?;

    let w1 = qs2_mul((3, 8), (3, 8));
    let w2 = qs2_mul((12, -2), (12, -2));
    need(w1 == (137, 48), "S5 w1")?;
    need(w2 == (152, -48), "S5 w2")?;
    need(qs2_nonneg(w1) && qs2_nonneg(w2), "S5 nonnegativity")?;
    need(qs2_nonneg(qs2_conj(w1)) && qs2_nonneg(qs2_conj(w2)), "S5 conjugate nonnegativity")?;
    need(qs2_add(w1, w2) == (289, 0), "S5 sum")?;
    need(qs2_add(qs2_conj(w1), qs2_conj(w2)) == (289, 0), "S5 conjugate sum")?;
    need(w1 != qs2_conj(w1), "S5 conjugate differs")?;
    need(qs2_nonneg(qs2_sub(w1, w2)), "S5 order")?;
    need(!qs2_nonneg(qs2_sub(qs2_conj(w1), qs2_conj(w2))), "S5 conjugate order")?;
    need(g_half((1, 1)) == 3, "S5 g_half")?;
    need(g_half(qs2_mul((1, 1), (1, 1))) == 17 && 17 != g_half((1, 1)).pow(2), "S5 g_half not multiplicative")?;

    // S6
    let basis_tests = [(1i64, 0i64), (0, 1), (1, 1), (1, -1)];
    let mut valid = 0;
    for m00 in -2..3i64 {
        for m01 in -2..3i64 {
            for m10 in -2..3i64 {
                for m11 in -2..3i64 {
                    if basis_tests.iter().all(|(u1, u2)| {
                        (m00 * u1 + m01 * u2).abs() + (m10 * u1 + m11 * u2).abs() == u1.abs() + u2.abs()
                    }) {
                        valid += 1;
                    }
                }
            }
        }
    }
    need(valid == 8, "S6 isometry count")?;

    // S7/S8
    let n_quad = |u: (i64, i64)| u.0 * u.0 + u.1 * u.1;
    let polar_quad = |u: (i64, i64), v: (i64, i64)| n_quad((u.0 + v.0, u.1 + v.1)) - n_quad((u.0 - v.0, u.1 - v.1));
    for u in [(-2, 1), (0, 0), (3, -1)] {
        for v in [(1, 2), (-1, -1), (2, 3)] {
            need(
                n_quad((u.0 + v.0, u.1 + v.1)) + n_quad((u.0 - v.0, u.1 - v.1)) == 2 * (n_quad(u) + n_quad(v)),
                "S7 parallelogram",
            )?;
            need(polar_quad(u, v) == 4 * (u.0 * v.0 + u.1 * v.1), "S7 polarisation")?;
            need(polar_quad(u, v).pow(2) <= 16 * n_quad(u) * n_quad(v), "S8 Cauchy-Schwarz")?;
        }
    }

    Ok(crate::jobj! {
        "checked" => true,
        "chsh_ceiling_numerator" => chsh_num,
        "counting_defect" => defect,
        "quartic_before_scaled" => 4 * quart_before,
        "quartic_after" => quart_after,
        "qs2_w1" => vec![w1.0, w1.1],
        "qs2_w2" => vec![w2.0, w2.1],
        "l1_isometry_count_2d" => valid,
    })
}
