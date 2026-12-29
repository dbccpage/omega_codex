//! Independent finite verification of the One Way of Seeing seam (S1..S8, B1..B3).
//!
//! Every check is a finite enumeration over small machine integers (all values
//! stay far inside `i64`).  Elements of Z[sqrt 2] are pairs `(a, b)` standing for
//! `a + b * sqrt(2)`.  A failed check returns `Err` naming the failed condition;
//! nothing here is a statement beyond the stated finite grids.

use crate::jobj;
use crate::pyjson::J;

pub type Pair = (i64, i64);
/// `(a, b)` standing for `a + b * sqrt(2)`.
pub type Rt2 = (i64, i64);
pub type TriCochain = (i64, i64, i64);

macro_rules! ensure {
    ($cond:expr) => {
        if !($cond) {
            return Err(format!("AssertionError: {}", stringify!($cond)));
        }
    };
}

pub fn iabs(z: i64) -> i64 {
    if z >= 0 {
        z
    } else {
        -z
    }
}

pub fn count_cost(u: Pair) -> i64 {
    iabs(u.0) + iabs(u.1)
}

pub fn pairing(z: Pair, u: Pair) -> i64 {
    z.0 * u.0 + z.1 * u.1
}

pub fn prob4(e: i64, a: i64, b: i64) -> i64 {
    1 + a * b * e
}

pub fn chsh(e00: i64, e01: i64, e10: i64, e11: i64) -> i64 {
    e00 + e01 + e10 - e11
}

pub fn rt2_add(x: Rt2, y: Rt2) -> Rt2 {
    (x.0 + y.0, x.1 + y.1)
}

pub fn rt2_sub(x: Rt2, y: Rt2) -> Rt2 {
    (x.0 - y.0, x.1 - y.1)
}

pub fn rt2_mul(x: Rt2, y: Rt2) -> Rt2 {
    (x.0 * y.0 + 2 * x.1 * y.1, x.0 * y.1 + x.1 * y.0)
}

pub fn rt2_conj(x: Rt2) -> Rt2 {
    (x.0, -x.1)
}

pub fn rt2_double(x: Rt2) -> Rt2 {
    (2 * x.0, 2 * x.1)
}

/// Strict positivity of `a + b * sqrt(2)`, decided in integers.
pub fn rt2_pos(x: Rt2) -> bool {
    let (a, b) = x;
    (a > 0 && (b >= 0 || 2 * b * b < a * a)) || (b > 0 && (a >= 0 || a * a < 2 * b * b))
}

pub fn rt2_lt(x: Rt2, y: Rt2) -> bool {
    let diff = rt2_sub(y, x);
    diff != (0, 0) && rt2_pos(diff)
}

pub fn g_quad(x: Rt2) -> Rt2 {
    rt2_mul(x, x)
}

pub fn g_conj(x: Rt2) -> Rt2 {
    let cx = rt2_conj(x);
    rt2_mul(cx, cx)
}

pub fn g_mid2(x: Rt2) -> Rt2 {
    rt2_add(g_quad(x), g_conj(x))
}

/// `sqrt(2) * (x + y)`: the comparison map scaled by 2 to stay in Z[sqrt 2].
pub fn cmp_plus(x: Rt2, y: Rt2) -> Rt2 {
    rt2_mul((0, 1), rt2_add(x, y))
}

pub fn cmp_minus(x: Rt2, y: Rt2) -> Rt2 {
    rt2_mul((0, 1), rt2_sub(x, y))
}

fn pj(p: Pair) -> J {
    J::from(vec![p.0, p.1])
}

pub fn check_counting_account() -> Result<J, String> {
    let e1: Pair = (1, 0);
    let e2: Pair = (0, 1);
    let fplus: Pair = (1, 1);
    let fminus: Pair = (1, -1);

    ensure!(count_cost(e1) == 1);
    ensure!(count_cost(e2) == 1);
    for z in [fplus, fminus] {
        ensure!(iabs(z.0) <= 1 && iabs(z.1) <= 1);
    }

    let corrs = [pairing(fplus, e1), pairing(fplus, e2), pairing(fminus, e1), pairing(fminus, e2)];
    ensure!(corrs == [1, 1, 1, -1]);
    let chsh_value = chsh(corrs[0], corrs[1], corrs[2], corrs[3]);
    ensure!(chsh_value == 4);

    for e in corrs {
        let mut entries = Vec::new();
        for a in [1, -1] {
            for b in [1, -1] {
                entries.push(prob4(e, a, b));
            }
        }
        ensure!(entries.iter().all(|v| *v >= 0));
        ensure!(entries.iter().sum::<i64>() == 4);
        ensure!(prob4(e, 1, 1) + prob4(e, 1, -1) == 2);
        ensure!(prob4(e, -1, 1) + prob4(e, -1, -1) == 2);
        ensure!(prob4(e, 1, 1) + prob4(e, -1, 1) == 2);
        ensure!(prob4(e, 1, -1) + prob4(e, -1, -1) == 2);
    }

    let e1_plus_e2 = (e1.0 + e2.0, e1.1 + e2.1);
    let e1_minus_e2 = (e1.0 - e2.0, e1.1 - e2.1);
    let defect = count_cost(e1_plus_e2).pow(2) + count_cost(e1_minus_e2).pow(2)
        - 2 * (count_cost(e1).pow(2) + count_cost(e2).pow(2));
    ensure!(defect == 4);

    let total_before_unit = count_cost(e1) + count_cost(e2);
    let total_after_unit = count_cost(e1_plus_e2) + count_cost(e1_minus_e2);
    ensure!((total_before_unit, total_after_unit) == (2, 4));

    let diag_plus = (fplus.0 + fminus.0, fplus.1 + fminus.1);
    let diag_minus = (fplus.0 - fminus.0, fplus.1 - fminus.1);
    let total_before_diag = count_cost(fplus) + count_cost(fminus);
    let total_after_diag = count_cost(diag_plus) + count_cost(diag_minus);
    ensure!((total_before_diag, total_after_diag) == (4, 4));

    Ok(jobj! {
        "correlators" => corrs.to_vec(),
        "chsh" => chsh_value,
        "basis_defect" => defect,
        "unit_comparison_totals" => vec![total_before_unit, total_after_unit],
        "diag_comparison_totals" => vec![total_before_diag, total_after_diag],
    })
}

pub fn check_independence(limit: i64) -> Result<J, String> {
    let e1: Pair = (1, 0);
    let fminus: Pair = (1, -1);

    for b in 1..=limit {
        for a in -limit..=limit {
            let comb = (b * e1.0 + a * fminus.0, b * e1.1 + a * fminus.1);
            ensure!(b * count_cost(e1) <= count_cost(comb));
        }
    }

    let (rev_a, rev_b) = (-1, 1);
    let rev_comb = (rev_b * fminus.0 + rev_a * e1.0, rev_b * fminus.1 + rev_a * e1.1);
    ensure!(!(rev_b * count_cost(fminus) <= count_cost(rev_comb)));

    let mut probes: Vec<Pair> = Vec::new();
    for z0 in [-1, 0, 1] {
        for z1 in [-1, 0, 1] {
            probes.push((z0, z1));
        }
    }
    let e1_certs: Vec<Pair> = probes.iter().copied().filter(|z| pairing(*z, e1) == count_cost(e1)).collect();
    let fminus_certs: Vec<Pair> =
        probes.iter().copied().filter(|z| pairing(*z, fminus) == count_cost(fminus)).collect();
    ensure!(e1_certs == vec![(1, -1), (1, 0), (1, 1)]);
    ensure!(fminus_certs == vec![(1, -1)]);

    Ok(jobj! {
        "grid_limit" => limit,
        "e1_certificates" => J::Arr(e1_certs.into_iter().map(pj).collect()),
        "fminus_certificates" => J::Arr(fminus_certs.into_iter().map(pj).collect()),
    })
}

pub fn check_bit_clause() -> Result<J, String> {
    fn bit_lhs(e00: i64, e01: i64, e10: i64, e11: i64) -> i64 {
        (e00 + e10).pow(2) + (e01 - e11).pow(2)
    }

    let pr_val = bit_lhs(1, 1, 1, -1);
    let agree_val = bit_lhs(1, 1, 1, 1);
    ensure!(pr_val == 8 && pr_val > 4);
    ensure!(agree_val == 4);

    for e00 in [-1, 0, 1] {
        for e01 in [-1, 0, 1] {
            for e10 in [-1, 0, 1] {
                for e11 in [-1, 0, 1] {
                    let s_val = chsh(e00, e01, e10, e11);
                    let lhs = bit_lhs(e00, e01, e10, e11);
                    ensure!(s_val * s_val <= 2 * lhs);
                    if lhs <= 4 {
                        ensure!(s_val * s_val <= 8);
                    }
                }
            }
        }
    }

    Ok(jobj! { "pr_bit_lhs" => pr_val, "all_agree_bit_lhs" => agree_val })
}

/// Integer 2 x 2 maps with entries in `-limit..=limit` that preserve the counting
/// cost on the 25 stagings in `{-2..2}^2`; exactly eight survive.
pub fn check_signed_permutations(limit: i64) -> Result<J, String> {
    let mut stagings: Vec<Pair> = Vec::new();
    for u0 in -2..3 {
        for u1 in -2..3 {
            stagings.push((u0, u1));
        }
    }
    let mut survivors: Vec<(Pair, Pair)> = Vec::new();
    for a0 in -limit..=limit {
        for a1 in -limit..=limit {
            for b0 in -limit..=limit {
                for b1 in -limit..=limit {
                    let ok = stagings.iter().all(|&(u0, u1)| {
                        let tu: Pair = (u0 * a0 + u1 * b0, u0 * a1 + u1 * b1);
                        count_cost(tu) == count_cost((u0, u1))
                    });
                    if ok {
                        survivors.push(((a0, a1), (b0, b1)));
                    }
                }
            }
        }
    }
    ensure!(survivors.len() == 8);
    Ok(jobj! {
        "survivor_count" => survivors.len(),
        "survivors" => J::Arr(survivors.into_iter().map(|(s, t)| J::Arr(vec![pj(s), pj(t)])).collect()),
    })
}

/// The three reported numbers are computed here (the earlier script returned
/// them as literals): at amplitudes (3, 4) the quartic readout is 337/625 before
/// comparison and 9608/10000 after it, both put over the denominator 2500.
pub fn check_pair_scalars() -> Result<J, String> {
    ensure!(3 * 3 + 4 * 4 == 25);
    let quartic_before: i64 = 3i64.pow(4) + 4i64.pow(4);
    ensure!(quartic_before == 337);
    ensure!(rt2_add(g_quad(cmp_plus((3, 0), (4, 0))), g_quad(cmp_minus((3, 0), (4, 0)))) == (100, 0));
    let q_plus = g_quad(g_quad(cmp_plus((3, 0), (4, 0))));
    let q_minus = g_quad(g_quad(cmp_minus((3, 0), (4, 0))));
    let quartic_after = rt2_add(q_plus, q_minus);
    ensure!(quartic_after == (9608, 0));
    ensure!(337 * 16 != 9608);

    let c1: Rt2 = (-3, -8);
    let c2: Rt2 = (12, -2);
    ensure!(g_quad(c1) == (137, 48));
    ensure!(g_quad(c2) == (152, -48));
    ensure!(rt2_add(g_quad(c1), g_quad(c2)) == (289, 0));
    ensure!(g_conj(c1) == (137, -48));
    ensure!(g_conj(c2) == (152, 48));
    ensure!(rt2_add(g_conj(c1), g_conj(c2)) == (289, 0));
    ensure!(g_mid2(c1) == (274, 0));
    ensure!(g_mid2(c2) == (304, 0));

    ensure!(g_mid2((1, 1)) == (6, 0));
    ensure!(g_mid2((3, 2)) == (34, 0));
    ensure!(rt2_mul(g_mid2((1, 1)), g_mid2((1, 1))) != rt2_double(g_mid2((3, 2))));

    ensure!(!rt2_pos((0, 0)));
    ensure!(rt2_pos((-1, 1)));
    ensure!(rt2_pos((2, -1)));
    ensure!(rt2_pos((2, 2)));
    ensure!(rt2_lt(g_quad((-1, 1)), g_quad((1, 0))));
    ensure!(rt2_lt(g_conj((1, 0)), g_conj((-1, 1))));

    for s in -1000i64..=1000 {
        ensure!(s * s != 2);
    }

    // Normalised quartic readouts over one denominator.  The total (3^2 + 4^2)^2 = 625
    // normalises the "before" value; cmp_plus/cmp_minus carry sqrt(2) where the normalised
    // comparison carries 1/sqrt(2), a factor 2 in amplitude and 16 in the quartic.
    let total_sq: i64 = (3 * 3 + 4 * 4) * (3 * 3 + 4 * 4);
    let denom = 4 * total_sq;
    let before_num = 4 * quartic_before; // 337/625 = 1348/2500
    ensure!((quartic_after.0 * denom) % (16 * total_sq) == 0);
    let after_num = quartic_after.0 * denom / (16 * total_sq); // 9608/10000 = 2402/2500
    ensure!(before_num != after_num);
    Ok(jobj! { "quartic_before_num" => before_num, "quartic_after_num" => after_num, "denom" => denom })
}

fn grid25() -> Vec<Rt2> {
    let mut pts = Vec::new();
    for a in -2..3 {
        for b in -2..3 {
            pts.push((a, b));
        }
    }
    pts
}

pub fn check_conservation_grid() -> Result<J, String> {
    let pts = grid25();
    ensure!(pts.len() == 25);
    let mut count_pairs = 0i64;
    let readouts: [fn(Rt2) -> Rt2; 3] = [g_quad, g_conj, g_mid2];
    for &x in &pts {
        for &y in &pts {
            count_pairs += 1;
            for g in readouts {
                let lhs = rt2_add(g(cmp_plus(x, y)), g(cmp_minus(x, y)));
                let rhs = rt2_double(rt2_double(rt2_add(g(x), g(y))));
                ensure!(lhs == rhs);
            }
        }
    }
    ensure!(count_pairs == 625);

    for &x in &pts {
        let sx = rt2_mul((0, 1), x);
        ensure!(g_quad(sx) == rt2_double(g_quad(x)));
        ensure!(g_conj(sx) == rt2_double(g_conj(x)));
    }

    Ok(jobj! { "grid_pairs_checked" => count_pairs })
}

pub fn check_polarization() -> Result<J, String> {
    for a in -5i64..6 {
        for b in -5i64..6 {
            ensure!((a + b).pow(2) - (a - b).pow(2) == 4 * a * b);
            ensure!((a + b).pow(2) + (a - b).pow(2) == 2 * (a * a + b * b));
        }
    }

    fn quad_cap(u: Pair) -> i64 {
        u.0 * u.0 + u.1 * u.1
    }

    for u0 in -3..4 {
        for u1 in -3..4 {
            for v0 in -3..4 {
                for v1 in -3..4 {
                    let u: Pair = (u0, u1);
                    let v: Pair = (v0, v1);
                    let uv_p: Pair = (u0 + v0, u1 + v1);
                    let uv_m: Pair = (u0 - v0, u1 - v1);
                    ensure!(quad_cap(uv_p) + quad_cap(uv_m) == 2 * (quad_cap(u) + quad_cap(v)));
                }
            }
        }
    }

    let e1: Pair = (1, 0);
    let e2: Pair = (0, 1);
    ensure!(
        count_cost((1, 1)).pow(2) + count_cost((1, -1)).pow(2) != 2 * (count_cost(e1).pow(2) + count_cost(e2).pow(2))
    );
    Ok(jobj! { "polarization_checked" => true })
}

pub fn check_boundaries() -> Result<J, String> {
    for a in 0..7 {
        for b in 0..7 {
            for c in 0..7 {
                let s3 = iabs(a + b + c) - iabs(a + b) - iabs(a + c) - iabs(b + c) + iabs(a) + iabs(b) + iabs(c);
                ensure!(s3 == 0);
            }
        }
    }

    fn indep_cap(u: Pair) -> i64 {
        u.0 * u.0 + 4 * u.0 * u.1 + u.1 * u.1
    }

    let vals = [indep_cap((1, 0)), indep_cap((0, 1)), indep_cap((1, 1)), indep_cap((1, -1))];
    ensure!(vals == [1, 1, 6, -2]);
    ensure!(count_cost((1, 1)) != count_cost((1, 0)));
    Ok(jobj! { "indefinite_capacity_values" => vals.to_vec() })
}

pub fn tri_d0(u: TriCochain) -> TriCochain {
    (u.1 - u.0, u.2 - u.1, u.0 - u.2)
}

pub fn tri_d1(phi: TriCochain) -> i64 {
    phi.0 + phi.1 + phi.2
}

pub fn tri_normal_root0(phi: TriCochain) -> TriCochain {
    let pot: TriCochain = (0, phi.0, phi.0 + phi.1);
    let grad = tri_d0(pot);
    (phi.0 - grad.0, phi.1 - grad.1, phi.2 - grad.2)
}

pub fn tri_weighted_cost(w: TriCochain, phi: TriCochain) -> i64 {
    w.0 * iabs(phi.0) + w.1 * iabs(phi.1) + w.2 * iabs(phi.2)
}

/// Least weighted cost over gauge shifts with potentials `(0, u1, u2)`,
/// `u1, u2` in `-bound..=bound` (a bounded search, not a proof of a minimum).
pub fn tri_residual(w: TriCochain, phi: TriCochain, bound: i64) -> i64 {
    let mut best: Option<i64> = None;
    for u1 in -bound..=bound {
        for u2 in -bound..=bound {
            let grad = tri_d0((0, u1, u2));
            let rep: TriCochain = (phi.0 - grad.0, phi.1 - grad.1, phi.2 - grad.2);
            let cost = tri_weighted_cost(w, rep);
            if best.map_or(true, |b| cost < b) {
                best = Some(cost);
            }
        }
    }
    best.expect("bound >= 0 gives at least one candidate")
}

/// Unreduced fractions `(numerator, denominator)`; `((0, 0), (0, 0))` at zero total.
pub fn counting_readout_weights(u: Pair, w: Pair) -> (Pair, Pair) {
    let n0 = w.0 * iabs(u.0);
    let n1 = w.1 * iabs(u.1);
    let denom = n0 + n1;
    if denom == 0 {
        return ((0, 0), (0, 0));
    }
    ((n0, denom), (n1, denom))
}

pub fn check_glossary_recurrence_controls() -> Result<J, String> {
    // 1. Q1 vs H1: triangle cochain with nonzero closure has a Q1 class and fails H1 inclusion.
    let active_phi: TriCochain = (1, 0, 0);
    ensure!(tri_d1(active_phi) == 1);
    let in_h1_active = tri_d1(active_phi) == 0;
    ensure!(!in_h1_active);
    for u1 in -2..3 {
        for u2 in -2..3 {
            let grad = tri_d0((0, u1, u2));
            let repaired: TriCochain = (active_phi.0 + grad.0, active_phi.1 + grad.1, active_phi.2 + grad.2);
            ensure!(tri_normal_root0(repaired) == tri_normal_root0(active_phi));
            ensure!(tri_normal_root0(active_phi) == (0, 0, 1));
            ensure!(tri_d1(repaired) == 1);
        }
    }

    let closed_phi = tri_d0((0, 1, -1));
    ensure!(tri_d1(closed_phi) == 0);
    ensure!(tri_normal_root0(closed_phi) == (0, 0, 0));

    // 2. Zero-weight triangle negative control vs positive-weight separation.
    let zero_w: TriCochain = (0, 0, 0);
    ensure!(tri_residual(zero_w, active_phi, 4) == 0);
    ensure!(tri_d1(active_phi) != 0);
    ensure!(tri_normal_root0(active_phi) != (0, 0, 0));

    for w0 in [1, 2] {
        for w1 in [1, 2] {
            for w2 in [1, 2] {
                let pos_w: TriCochain = (w0, w1, w2);
                for c0 in [-1, 0, 1] {
                    for c1 in [-1, 0, 1] {
                        for c2 in [-1, 0, 1] {
                            let phi: TriCochain = (c0, c1, c2);
                            let res = tri_residual(pos_w, phi, 3);
                            let circ = iabs(tri_d1(phi));
                            ensure!(res == w0.min(w1).min(w2) * circ);
                            ensure!((res == 0) == (circ == 0));
                            ensure!((circ == 0) == (tri_normal_root0(phi) == (0, 0, 0)));
                        }
                    }
                }
            }
        }
    }

    // 3. Root gauge normalization is non-injective and changes raw l1 cost on C1.
    let base_phi: TriCochain = (0, 0, 0);
    let shifted_phi: TriCochain = tri_d0((0, 1, 0)); // (1, -1, 0)
    ensure!(base_phi != shifted_phi);
    ensure!(tri_normal_root0(base_phi) == tri_normal_root0(shifted_phi));
    ensure!(tri_normal_root0(shifted_phi) == (0, 0, 0));
    let unit_w: TriCochain = (1, 1, 1);
    ensure!(tri_weighted_cost(unit_w, base_phi) == 0);
    ensure!(tri_weighted_cost(unit_w, shifted_phi) == 2);

    // 4. Counting readout weights on signed inputs are nonnegative and sum to 1 when denom > 0.
    let signed_u: Pair = (-1, 1);
    let (p0, p1) = counting_readout_weights(signed_u, (1, 1));
    ensure!(p0 == (1, 2) && p1 == (1, 2));
    ensure!(p0.0 >= 0 && p1.0 >= 0 && p0.0 + p1.0 == p0.1 && p0.1 == 2);
    ensure!(signed_u.0 + signed_u.1 == 0); // raw signed numerators fail normalization

    for w in [(1, 1), (1, 2), (2, 3)] {
        ensure!(counting_readout_weights((0, 0), w) == ((0, 0), (0, 0)));
        for u0 in -3..4 {
            for u1 in -3..4 {
                if (u0, u1) == (0, 0) {
                    continue;
                }
                let (q0, q1) = counting_readout_weights((u0, u1), w);
                ensure!(q0.0 >= 0 && q1.0 >= 0);
                ensure!(q0.1 == q1.1 && q1.1 > 0);
                ensure!(q0.0 + q1.0 == q0.1);
            }
        }
    }

    Ok(jobj! {
        "active_triangle_closure" => tri_d1(active_phi),
        "active_triangle_in_h1" => in_h1_active,
        "zero_weight_active_residual" => tri_residual(zero_w, active_phi, 4),
        "positive_weight_active_residual" => tri_residual(unit_w, active_phi, 4),
        "gauge_shifted_costs" => vec![tri_weighted_cost(unit_w, base_phi), tri_weighted_cost(unit_w, shifted_phi)],
        "signed_readout_weights" => J::Arr(vec![pj(p0), pj(p1)]),
    })
}

/// Nonlinear involution: (2,0)<->(1,1), (-2,0)<->(-1,-1), identity elsewhere.
pub fn nl_swap(u: Pair) -> Pair {
    match u {
        (2, 0) => (1, 1),
        (1, 1) => (2, 0),
        (-2, 0) => (-1, -1),
        (-1, -1) => (-2, 0),
        other => other,
    }
}

/// Recurrence controls for the c38a5ff review (S6 additivity, S5 gConj, scaled CHSH).
pub fn check_review_recurrence_controls() -> Result<J, String> {
    // S6: the nonlinear involution is reversible, sign-respecting, and cost-preserving
    // on the 81 stagings in {-4..4}^2; it fixes e1 and e2 and moves (2, 0) = e1 + e1,
    // so it is not additive.
    let mut stagings: Vec<Pair> = Vec::new();
    for a in -4..5 {
        for b in -4..5 {
            stagings.push((a, b));
        }
    }
    for &u in &stagings {
        ensure!(nl_swap(nl_swap(u)) == u);
        let n = nl_swap(u);
        ensure!(nl_swap((-u.0, -u.1)) == (-n.0, -n.1));
        ensure!(count_cost(nl_swap(u)) == count_cost(u));
    }
    let e1: Pair = (1, 0);
    let e2: Pair = (0, 1);
    ensure!(nl_swap(e1) == e1 && nl_swap(e2) == e2);
    ensure!(nl_swap((2, 0)) == (1, 1));
    ensure!(counting_readout_weights((2, 0), (1, 1)) == ((2, 2), (0, 2)));
    ensure!(counting_readout_weights(nl_swap((2, 0)), (1, 1)) == ((1, 2), (1, 2)));

    // S5: the conjugate readout is multiplicative; the midpoint mixture is not.
    let pts = grid25();
    let mut pairs = 0i64;
    for &x in &pts {
        for &y in &pts {
            pairs += 1;
            ensure!(g_conj(rt2_mul(x, y)) == rt2_mul(g_conj(x), g_conj(y)));
        }
    }
    ensure!(pairs == 625);
    let c = (1, 1);
    ensure!(rt2_double(g_mid2(rt2_mul(c, c))) != rt2_mul(g_mid2(c), g_mid2(c)));

    // S4/S7 scaled: the rational example at d = 10.
    let d: i64 = 10;
    let f = |u: Pair| 7 * (u.0 + u.1);
    let g = |u: Pair| 7 * (u.0 - u.1);
    let cap = |u: Pair| 100 * (u.0 * u.0 + u.1 * u.1);
    for &u in &stagings {
        ensure!(f(u) * f(u) <= cap(u) && g(u) * g(u) <= cap(u));
    }
    let (e00, e01, e10, e11) = (f(e1), g(e1), f(e2), g(e2));
    let bit_num = (e00 + e10).pow(2) + (e01 - e11).pow(2);
    let s_num = e00 + e01 + e10 - e11;
    ensure!((e00, e01, e10, e11) == (7, 7, 7, -7));
    ensure!(bit_num == 392 && bit_num <= 4 * d * d);
    ensure!(s_num * s_num == 784 && s_num * s_num <= 8 * d * d);
    ensure!(s_num * s_num > 4 * d * d); // S = 14/5 > 2
    Ok(jobj! {
        "nl_swap_stagings" => stagings.len(),
        "gconj_multiplicative_pairs" => pairs,
        "rational_chsh" => jobj! { "d" => d, "bit_numerator" => bit_num, "s_numerator" => s_num },
    })
}

/// All ten checks, in report order.
pub fn run_all() -> Result<J, String> {
    Ok(jobj! {
        "S2_counting_account" => check_counting_account()?,
        "S3_independence" => check_independence(20)?,
        "S4_bit_clause" => check_bit_clause()?,
        "S6_signed_permutations" => check_signed_permutations(2)?,
        "S5_pair_scalars" => check_pair_scalars()?,
        "S5_S7_conservation_grid" => check_conservation_grid()?,
        "S8_polarization" => check_polarization()?,
        "B1_B2_B3_boundaries" => check_boundaries()?,
        "glossary_recurrence_controls" => check_glossary_recurrence_controls()?,
        "review_recurrence_controls" => check_review_recurrence_controls()?,
    })
}
