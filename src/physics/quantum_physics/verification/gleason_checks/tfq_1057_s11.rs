//! TFQ-1057 section 11: zero-weight frame cancellation, multi-axis drift cancellation,
//! equatorial trapping at `witness_123`, and the `Theta(1/k)` quartic counterexample.
//!
//! AuthorityEffect: None. Exact checks on fixed rays, frames and grids.

use crate::exact::{q, q0, q1, qabs, qi, qmax, qmin, qs, Q};
use crate::gauss::{herm_cross, is_frame, proj_scalar, ray_sin_sq, GVec, GaussRat};
use crate::herm_form::{quad_ray, ray_proj};
use crate::json::Json;
use crate::padic::*;
use crate::rays::*;
use crate::tfq_1057_s9::radial_scale_factor;
use crate::{ensure, fail, obj, Check};

/// `quarticRayProfile`: `raySinSq(u, tomo_e1)^2`.
pub fn quartic_ray_profile(u: &GVec) -> Check<Q> {
    let s = ray_sin_sq(u, &tomo_e1())?;
    Ok(&s * &s)
}

/// Verify section 11.
pub fn verify() -> Check<Json> {
    let residuals = crate::finite::residuals();
    let fifteen = fifteen_rays();
    let gz = GaussRat::zero();

    // 11A: single-frame completion sign change.
    let seeds = [tomo_e1(), tomo_e2(), tomo_e3(), GVec::ints(1, 2, -1)];
    let probes = [
        witness_111(),
        witness_neg211(),
        witness_123(),
        witness_p7(),
        witness_p11(),
        probe_120(),
        probe_2m15(),
        crt_approach_e1(0),
    ];
    let mut sign_checks = 0usize;
    for x in &probes {
        let Some(u) = seeds.iter().map(|s| herm_cross(x, s)).find(GVec::is_non_zero) else {
            fail!("Could not find orthogonal completion for {}", x.repr());
        };
        let v = herm_cross(x, &u);
        ensure!(is_frame(x, &u, &v), "Invalid completion frame for {}", x.repr());
        for (name, f) in &residuals {
            let vals = [f(x), f(&u), f(&v)];
            ensure!(
                vals.iter().fold(q0(), |a, b| a + b) == q0(),
                "Zero-weight frame sum failed for {name} at {}",
                x.repr()
            );
            let nonneg = vals.iter().all(|v| *v >= q0());
            let nonpos = vals.iter().all(|v| *v <= q0());
            let zero = vals.iter().all(|v| *v == q0());
            ensure!(
                (nonneg || nonpos) == zero,
                "zero_of_nonneg_zeroWeightFrameFunction dichotomy failed for {name} at {}",
                x.repr()
            );
            sign_checks += 1;
        }
    }

    // 11B.1: two-step planar cancellation.
    let mut planar = 0usize;
    for (b, a1, a2) in [(tomo_e3(), tomo_e1(), tomo_e2()), (tomo_e1(), tomo_e2(), tomo_e3()), (tomo_e2(), tomo_e3(), tomo_e1())] {
        for t in [q(1, 2), q(1, 5), q(2, 7), q(-1, 3)] {
            let y1 = a2.rmul(&t);
            let y2 = a1.rmul(&-&t);
            let p1 = a1.add(&y1);
            let p2 = a2.add(&y2);
            ensure!(
                a1.inner(&y1) == gz && a2.inner(&y2) == gz && p1.inner(&b) == gz && p2.inner(&b) == gz && p1.inner(&p2) == gz,
                "Planar orthogonal polar probe construction failed"
            );
            let o1 = anchor_meridian_ortho(&a1, &y1);
            let o2 = anchor_meridian_ortho(&a2, &y2);
            for (name, f) in &residuals {
                ensure!(
                    f(&y1) - f(&o1) + (f(&y2) - f(&o2)) == q0(),
                    "two_step_planar_canceled_meridian_drift_eq_zero failed for {name}"
                );
                planar += 1;
            }
        }
    }

    // 11B.2: three-step orthogonal-frame cancellation.
    let y1 = GVec::real(q0(), q(1, 10), q0());
    let y2 = GVec::real(q(-1, 10), q0(), q(1, 10));
    let y3 = GVec::real(q(1, 101), q(-10, 101), q0());
    ensure!(
        is_frame(&tomo_e1().add(&y1), &tomo_e2().add(&y2), &tomo_e3().add(&y3)),
        "Expected 3-step polar probes (p1_3, p2_3, p3_3) to form a frame"
    );
    let mut three = 0usize;
    for (name, f) in &residuals {
        let d1 = f(&y1) - f(&anchor_meridian_ortho(&tomo_e1(), &y1));
        let d2 = f(&y2) - f(&anchor_meridian_ortho(&tomo_e2(), &y2));
        let d3 = f(&y3) - f(&anchor_meridian_ortho(&tomo_e3(), &y3));
        ensure!(d1 + d2 + d3 == q0(), "three_step_frame_canceled_meridian_drift_eq_zero failed for {name}");
        three += 1;
    }

    // 11B.3: same-anchor collar probes are never orthogonal.
    let mut non_ortho = 0usize;
    for a in fifteen.iter().take(6) {
        let pa = a.add(&herm_cross(a, &GVec::ints(1, 2, 3)).rmul(&q(1, 10)));
        let pb = a.add(&herm_cross(a, &GVec::ints(2, -1, 4)).rmul(&q(1, 10)));
        ensure!(
            ray_sin_sq(&pa, a)? < q(1, 3) && ray_sin_sq(&pb, a)? < q(1, 3) && ray_sin_sq(&pa, &pb)? < q1() && pa.inner(&pb) != gz,
            "collar_probes_not_ortho_of_raySinSq_anchors_lt same-anchor check failed"
        );
        non_ortho += 1;
    }

    // 11B.4: equatorial trapping at witness_123.
    let w123 = witness_123();
    let mut trapping = Vec::new();
    let mut min_eq = q1();
    for a in &fifteen {
        let y = w123.sub(&a.smul(&proj_scalar(a, &w123)));
        ensure!(y.is_non_zero() && a.inner(&y) == gz, "Expected non-zero orthogonal projection of witness_123 onto a^perp");
        let s = ray_sin_sq(&w123, &y)?;
        ensure!(
            s == q1() - ray_sin_sq(&w123, a)? && s >= q(1, 28),
            "witness123_raySinSq_fifteen_equators_ge_one_twentyeighth failed for anchor {}: {}",
            a.repr(),
            qs(&s)
        );
        min_eq = qmin(min_eq, s.clone());
        trapping.push(obj![("anchor", a.repr()), ("min_equatorial_ray_sin_sq", qs(&s))]);
        let yc = y.rmul(&radial_scale_factor(a, &y, &q(1, 28)));
        let out = anchor_meridian_ortho(a, &yc);
        ensure!(
            ray_sin_sq(&a.add(&yc), a)? < q(1, 28) && ray_sin_sq(&out, &w123)? != q0(),
            "no_fixed_anchor_meridian_step_reaches_witness123 check failed"
        );
    }
    ensure!(min_eq == q(1, 28), "Expected tight minimum equatorial distance 1/28, got {}", qs(&min_eq));

    // 11C: pointwise-continuous non-quadratic counterexamples.
    ensure!(
        dedekind_ray_cut(&tomo_e1()) == q0() && dedekind_ray_cut(&GVec::ints(0, 1, 0)) == q1(),
        "not_hasSublinearChainDriftFrom_dedekindRayCut endpoint check failed"
    );
    let rho_e1 = ray_proj(&tomo_e1());
    let mut lipschitz = 0usize;
    for u in probes.iter().chain(fifteen.iter()) {
        let qu = quartic_ray_profile(u)?;
        ensure!(
            qu >= q0() && qu <= q1() && quartic_ray_profile(&u.smul(&GaussRat::of(3, -2)))? == qu,
            "quarticRayProfile_bounds / scale invariance failed"
        );
        for v in &probes {
            let lhs = qabs(&(&qu - quartic_ray_profile(v)?));
            let rhs = qi(2) * qabs(&(quad_ray(&rho_e1, u) - quad_ray(&rho_e1, v)));
            ensure!(lhs <= rhs, "abs_quarticRayProfile_sub_le_two_mul_abs_quadRay_sub failed");
            lipschitz += 1;
        }
    }
    let defect = quartic_ray_profile(&tomo_e12())? + quartic_ray_profile(&partner_e12_minus())?
        - (quartic_ray_profile(&tomo_e1())? + quartic_ray_profile(&tomo_e2())?);
    ensure!(defect == q(-1, 2), "Expected quartic_ray_profile meridian defect -1/2, got {}", qs(&defect));

    let mut grid = Vec::new();
    for k in [1i64, 2, 5, 10, 20, 50] {
        let w0 = meridian_grid_ray(k, 0);
        let wk = meridian_grid_ray(k, k);
        ensure!(
            quartic_ray_profile(&w0)? == q0() && quartic_ray_profile(&wk)? == q1(),
            "meridian_grid_ray endpoint check failed at k={k}"
        );
        let (mut max_ang, mut max_sin, mut max_quartic) = (q0(), q0(), q0());
        for j in 0..k {
            let wj = meridian_grid_ray(k, j);
            let wj1 = meridian_grid_ray(k, j + 1);
            ensure!(
                wj.norm_sq() >= q(k * k, 2) && wj1.norm_sq() >= q(k * k, 2),
                "meridianGridRay_normSqVec_ge_half_sq failed"
            );
            let ang = ray_sin_sq(&wj1, &wj)?;
            ensure!(
                ang == qi(k * k) / (wj1.norm_sq() * wj.norm_sq()) && ang <= q(4, k * k),
                "meridianGridRay_step_raySinSq_le_four_div_sq failed"
            );
            let sin_drift = ray_sin_sq(&wj1, &tomo_e1())? - ray_sin_sq(&wj, &tomo_e1())?;
            let quartic_drift = quartic_ray_profile(&wj1)? - quartic_ray_profile(&wj)?;
            ensure!(
                sin_drift >= q0() && sin_drift <= q(8, k) && quartic_drift >= q0() && quartic_drift <= q(16, k),
                "meridianGridRay_quarticRayProfile_step_drift_le step bound failed"
            );
            max_ang = qmax(max_ang, ang);
            max_sin = qmax(max_sin, sin_drift);
            max_quartic = qmax(max_quartic, quartic_drift);
        }
        ensure!(
            max_quartic >= q(1, k) && max_quartic <= q(16, k),
            "Expected max quartic step drift in [1/k, 16/k] at k={k}"
        );
        grid.push(obj![
            ("k", k.to_string()),
            ("max_angular_step_ray_sin_sq", qs(&max_ang)),
            ("angular_step_upper_bound_4_div_k2", qs(&q(4, k * k))),
            ("max_ray_sin_sq_step_drift", qs(&max_sin)),
            ("max_quartic_step_drift", qs(&max_quartic)),
            ("lower_bound_1_div_k", qs(&q(1, k))),
            ("upper_bound_16_div_k", qs(&q(16, k))),
            ("terminal_gap", qs(&(quartic_ray_profile(&wk)? - quartic_ray_profile(&w0)?))),
        ]);
    }

    Ok(obj![
        (
            "subsection_11a_nonneg_zero_weight_unconditional_cancellation",
            obj![
                ("nonneg_zero_weight_residual_vanishes_identically", true),
                ("nonpos_zero_weight_residual_vanishes_identically", true),
                ("nonneg_zero_weight_satisfies_sublinear_chain_drift", true),
                ("frame_completion_sign_change_checks", sign_checks),
            ]
        ),
        (
            "subsection_11b_multi_axis_cancellation_and_geometric_obstructions",
            obj![
                ("two_step_planar_cancellation_checks", planar),
                ("three_step_frame_cancellation_checks", three),
                ("same_anchor_collar_non_orthogonality_checks", non_ortho),
                ("witness_123_min_equatorial_ray_sin_sq_across_t15", qs(&min_eq)),
                ("equatorial_trapping_threshold_delta", "1/28"),
                ("fixed_anchor_meridian_step_trapped_below_one_twentyeighth", true),
                ("equatorial_trapping_by_anchor", Json::Arr(trapping)),
            ]
        ),
        (
            "subsection_11c_pointwise_continuous_nonquadratic_and_inv_k_drift",
            obj![
                ("dedekind_ray_cut_refutes_sublinear_drift", true),
                ("quartic_ray_profile_lipschitz_pairs_checked", lipschitz),
                ("quartic_ray_profile_meridian_defect", qs(&defect)),
                ("meridian_grid_inv_k_step_drift_certificates", Json::Arr(grid)),
                ("status", "PASS"),
            ]
        ),
    ])
}
