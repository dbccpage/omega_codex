//! The finite exact-arithmetic Gleason receipt: frame corpus, zero-weight residuals, the CRT
//! collision sequence, Piron-Soler chains, Dedekind-cut stress tests, anchor isolation, the
//! Kochen-Specker replay and TFQ-1057 sections 9 to 12.
//!
//! AuthorityEffect: None. Every check is exact rational arithmetic on a fixed finite corpus;
//! nothing here is a statement about all rays.

use crate::exact::{q, q0, q1, qabs, qi, qmax, Q};
use crate::gauss::{dist_sq_vec, herm_cross, is_frame, proj_scalar, ray_sin_sq, GVec, GaussRat};
use crate::json::Json;
use crate::padic::*;
use crate::rays::*;
use crate::{ensure, obj, tfq_0307, tfq_1057_s10, tfq_1057_s11, tfq_1057_s12, tfq_1057_s9, Check};
use std::path::Path;

/// A named ray function.
pub type RayFnNamed = (&'static str, fn(&GVec) -> Q);

fn sp_7(u: &GVec) -> Q {
    sp(7, u)
}

fn sp_11(u: &GVec) -> Q {
    sp(11, u)
}

/// The five zero-weight residuals, in receipt order.
pub fn residuals() -> [RayFnNamed; 5] {
    [("s3", s3), ("s3_lead_x", s3_lead_x), ("s3_lead_all", s3_lead_all), ("sp_7", sp_7), ("sp_11", sp_11)]
}

/// `|x|^2 / ||v||^2`.
pub fn pure_pole_e1(v: &GVec) -> Q {
    v.x.norm_sq() / v.norm_sq()
}

/// `(3/5 |x|^2 + 1/5 |y|^2 + 1/5 |z|^2) / ||v||^2`.
pub fn mixed_diag(v: &GVec) -> Q {
    (q(3, 5) * v.x.norm_sq() + q(1, 5) * v.y.norm_sq() + q(1, 5) * v.z.norm_sq()) / v.norm_sq()
}

/// Three nonnegative frame functions: two quadratic, one not.
pub fn nonneg_frame_fns() -> [RayFnNamed; 3] {
    [("pure_pole_e1", pure_pole_e1), ("mixed_diag", mixed_diag), ("exotic_qi3", exotic_qi3)]
}

/// The 22 exact orthogonal frames the receipt checks.
pub fn build_test_frames() -> Vec<(String, GVec, GVec, GVec)> {
    let s = |n: &str| n.to_string();
    let p7_partner = GVec::ints(-2, 1, 0);
    let p11_partner = GVec::ints(-3, 1, 0);
    let mut frames = vec![
        (s("std_basis"), tomo_e1(), tomo_e2(), tomo_e3()),
        (s("anchor_bisector_12"), tomo_e3(), tomo_e12(), partner_e12_minus()),
        (s("anchor_bisector_12i"), tomo_e3(), tomo_e12i(), partner_e12i_minus()),
        (s("anchor_bisector_13"), tomo_e2(), tomo_e13(), partner_e13_minus()),
        (s("anchor_bisector_13i"), tomo_e2(), tomo_e13i(), partner_e13i_minus()),
        (s("anchor_bisector_23"), tomo_e1(), tomo_e23(), partner_e23_minus()),
        (s("anchor_bisector_23i"), tomo_e1(), tomo_e23i(), partner_e23i_minus()),
        (s("witness_111_meridian"), witness_111(), witness_neg211(), partner_e23_minus()),
        (s("witness_neg211_fifth_ball"), witness_neg211(), probe_120(), probe_2m15()),
        (s("p7_frame"), witness_p7(), p7_partner.clone(), herm_cross(&witness_p7(), &p7_partner)),
        (s("p11_frame"), witness_p11(), p11_partner.clone(), herm_cross(&witness_p11(), &p11_partner)),
    ];
    for t in [1i64, 2, 3, 9, 27] {
        frames.push((format!("meridian_t_{t}"), meridian_approach_e1(&qi(t)), meridian_approach_e23(&qi(t)), partner_e23_minus()));
    }
    for k in [1i64, 2, 3] {
        let u = perturb_pos_ray(k);
        let v = GVec::new(GaussRat::of(-1, 0), GaussRat::zero(), GaussRat::new(q(3 * k, 2), q(3 * k, 2)));
        let w = herm_cross(&u, &v);
        frames.push((format!("perturb_pos_k_{k}"), u, v, w));
    }
    for m in [0i64, 1, 2] {
        let n = 1 + 9 * (m + 1);
        frames.push((format!("crt_m_{m}"), crt_approach_e1(m), GVec::ints(-2, n, n), partner_e23_minus()));
    }
    frames
}

fn named_fifteen() -> Vec<(&'static str, GVec)> {
    let mut all = nine_anchors();
    all.extend(six_partners());
    all
}

fn sum3(a: Q, b: Q, c: Q) -> Q {
    a + b + c
}

/// Run every finite certificate and return the receipt. `root` is the repository root, used to
/// read the Kochen-Specker certificate from its Lean file.
pub fn verify_all_certificates(root: &Path) -> Check<Json> {
    let frames = build_test_frames();
    for (name, u, v, w) in &frames {
        ensure!(is_frame(u, v, w), "Frame check failed for {name}");
    }
    let residuals = residuals();
    let nonneg = nonneg_frame_fns();
    let gz = GaussRat::zero();
    let g1 = GaussRat::one();

    // 1. Residuals on all frames and anchors.
    let mut residual_summary = Vec::new();
    for (r, f) in &residuals {
        for (fname, u, v, w) in &frames {
            let total = sum3(f(u), f(v), f(w));
            ensure!(total == q0(), "Residual {r} failed zero-sum on frame {fname}: got {}", crate::exact::qs(&total));
        }
        for (aname, a) in named_fifteen() {
            ensure!(f(&a) == q0(), "Residual {r} failed to vanish on {aname}");
        }
        let qs = crate::exact::qs;
        residual_summary.push((
            r.to_string(),
            obj![
                ("frames_checked", frames.len()),
                ("vanishes_on_15_anchor_bisectors", true),
                ("val_witness_111", qs(&f(&witness_111()))),
                ("val_witness_neg211", qs(&f(&witness_neg211()))),
                ("val_witness_p7", qs(&f(&witness_p7()))),
                ("val_witness_p11", qs(&f(&witness_p11()))),
            ],
        ));
    }
    let qs = crate::exact::qs;

    // 2. Coordinate-plane and perturbPosRay vanishing.
    ensure!(s3_lead_all(&witness_111()) == q1(), "s3_lead_all(witness_111) must equal 1");
    for k in 1..6 {
        ensure!(s3_lead_all(&perturb_pos_ray(k)) == q0(), "s3_lead_all(perturb_pos_ray({k})) must equal 0");
        ensure!(s3_lead_all(&perturb_neg_ray(k)) == q0(), "s3_lead_all(perturb_neg_ray({k})) must equal 0");
        ensure!(s3_lead_x(&perturb_pos_ray(k)) == q0(), "s3_lead_x(perturb_pos_ray({k})) must equal 0");
    }

    // 3. The CRT collision sequence.
    let mut crt = Vec::new();
    for m in 0..5i64 {
        let u = crt_approach_e1(m);
        let sin = ray_sin_sq(&u, &tomo_e1())?;
        let n = 1 + 9 * (m + 1);
        let bound = q(2, n * n);
        ensure!(
            s3(&u) == q1() && s3_lead_x(&u) == q1() && s3_lead_all(&u) == q1() && sin <= bound,
            "CRT collision check failed at m={m}"
        );
        crt.push(obj![("m", m), ("ray_sin_sq_to_e1", qs(&sin)), ("upper_bound", qs(&bound)), ("s3_lead_all", qs(&s3_lead_all(&u)))]);
    }

    // 4. Projection identity.
    let tv = [
        tomo_e1(),
        tomo_e12(),
        tomo_e23i(),
        witness_111(),
        witness_neg211(),
        probe_120(),
        probe_2m15(),
        witness_123(),
        witness_p7(),
        witness_p11(),
        perturb_pos_ray(1),
        crt_approach_e1(0),
    ];
    let mut projection = 0usize;
    for u in &tv {
        for v0 in &tv {
            let lhs = dist_sq_vec(&u.smul(&proj_scalar(u, v0)), v0);
            let rhs = v0.norm_sq() * ray_sin_sq(u, v0)?;
            ensure!(lhs == rhs, "Projection identity failed for u={}, v0={}: {} != {}", u.repr(), v0.repr(), qs(&lhs), qs(&rhs));
            ensure!(
                ray_sin_sq(u, v0)? <= dist_sq_vec(u, v0) / v0.norm_sq(),
                "Ray-vs-vector upper bound failed for u={}, v0={}",
                u.repr(),
                v0.repr()
            );
            projection += 1;
        }
    }

    // 5. Pell approximations for the Dedekind ray-cut witness.
    for (hi, lo) in [(GVec::ints(0, 1, 0), GVec::ints(1, 1, 0)), (GVec::ints(4, 5, 0), GVec::ints(9, 10, 0)), (GVec::ints(85, 100, 0), GVec::ints(86, 100, 0))] {
        ensure!(dedekind_ray_cut(&hi) == q1() && dedekind_ray_cut(&lo) == q0(), "Dedekind ray cut test pair failed");
    }

    // 6. Track A: Piron-Soler chains and meridian-Kelvin transfer.
    let eq_probes = [
        tomo_e2(),
        tomo_e23(),
        tomo_e23i(),
        GVec::real(q0(), q(1, 3), q(1, 3)),
        GVec::new(gz.clone(), GaussRat::new(q(1, 2), q(1, 3)), GaussRat::real(q(1, 5))),
    ];
    let e1 = tomo_e1();
    let mut track_a = 0usize;
    for y in &eq_probes {
        let (eo, mo) = (eq_ortho(y), meridian_ortho(y));
        ensure!(is_frame(&e1, y, &eo), "Equatorial frame check failed for y={}", y.repr());
        ensure!(is_frame(&e1.add(y), &eo, &mo), "Meridian base frame check failed for y={}", y.repr());
        ensure!(is_frame(&piron_step(y, &g1), &piron_partner(y, &g1), &mo), "Piron rotated frame check failed for y={}", y.repr());
        let expected = y.norm_sq() / (q1() + y.norm_sq());
        ensure!(ray_sin_sq(&e1.add(y), &e1)? == expected, "Polar ray_sin_sq formula mismatch");
        ensure!(ray_sin_sq(&mo, y)? == expected, "Equatorial meridian_ortho ray_sin_sq duality mismatch");
        let lam = GaussRat::new(q(1, 2), q(1, 3));
        let lam_neg = GaussRat::new(q(-1, 2), q(-1, 3));
        let lny = lam.norm_sq() * y.norm_sq();
        let expected_piron = &lny / (q1() + y.norm_sq() + &lny);
        ensure!(ray_sin_sq(&piron_step(y, &lam), &e1.add(y))? == expected_piron, "Piron step ray_sin_sq formula mismatch");
        ensure!(ray_sin_sq(&piron_partner(y, &lam), &eo)? == expected_piron, "Piron partner ray_sin_sq duality mismatch");
        for (name, f) in &nonneg {
            let slack = q1() - f(&e1);
            let fe1y = f(&e1.add(y));
            ensure!(f(y) + f(&eo) == slack, "Equatorial pair sum failed for {name}");
            ensure!(&fe1y + f(&mo) == f(&e1) + f(y), "General meridian bridge failed for {name}");
            ensure!(&fe1y + f(&e1.add(&kelvin_eq(y))) == f(&e1) + f(y), "General Kelvin bridge failed for {name}");
            ensure!(&fe1y - f(&e1) == f(y) - f(&mo), "Polar-equatorial variation identity failed for {name}");
            let (ps, pp) = (piron_step(y, &lam), piron_partner(y, &lam));
            ensure!(f(&ps) - &fe1y == f(&eo) - f(&pp), "Zero-slack Piron step-partner bridge failed for {name}");
            ensure!(qabs(&(f(&ps) - &fe1y)) == qabs(&(f(&pp) - f(&eo))), "Zero-slack Piron abs variation equality failed for {name}");
            ensure!(
                f(&ps) + f(&pp) == f(&piron_step(y, &lam_neg)) + f(&piron_partner(y, &lam_neg)),
                "Symmetric opposite-step Piron balance failed for {name}"
            );
            let (t1, t2, t3) = (q(1, 2), q(1, 3), q(1, 5));
            let y1 = eq_tangent_step(y, &t1);
            let y2 = eq_tangent_step(&y1, &t2);
            let y3 = eq_tangent_step(&y2, &t3);
            let one_step = f(&piron_step(y, &GaussRat::real(t1.clone())));
            ensure!(one_step <= &fe1y + f(&eo) && &fe1y + f(&eo) <= &fe1y + &slack, "1-step Piron bound failed for {name}");
            let y_rad = y.rmul(&(q1() + &t1 * &t1));
            ensure!(f(&e1.add(&y_rad)) <= &fe1y + qi(2) * &slack, "2-step Piron radial bound failed for {name}");
            let mid = f(&eo) + f(&eq_ortho(&y1)) + f(&eq_ortho(&y2));
            let fe1y3 = f(&e1.add(&y3));
            ensure!(&fe1y3 - &fe1y <= mid && mid <= qi(3) * &slack, "3-step Piron chain bound failed for {name}");
            let steps = [(y, &t1), (&y1, &t2), (&y2, &t3)];
            let chain_rhs: Q = steps
                .iter()
                .map(|(yy, t)| f(&eq_ortho(yy)) - f(&piron_partner(yy, &GaussRat::real((*t).clone()))))
                .fold(q0(), |a, b| a + b);
            ensure!(&fe1y3 - &fe1y == chain_rhs, "Zero-slack 3-step Piron chain identity failed for {name}");
            let abs_rhs: Q = steps
                .iter()
                .map(|(yy, t)| qabs(&(f(&piron_partner(yy, &GaussRat::real((*t).clone()))) - f(&eq_ortho(yy)))))
                .fold(q0(), |a, b| a + b);
            ensure!(qabs(&(&fe1y3 - &fe1y)) <= abs_rhs, "Zero-slack 3-step Piron abs bound failed for {name}");
            for k in [2i64, 3] {
                let k2 = k * k;
                let hi = f(&e1.add(&y.rmul(&q(k2 + 1, k2 - 1))));
                let lo = f(&e1.add(&y.rmul(&q(k2 - 1, k2 + 1))));
                let rot = f(&e1.add(&pythag_eq_rot(y, k)));
                ensure!(hi - &slack <= rot && rot <= lo + &slack, "General Pythagorean sandwich failed for {name}, k={k}");
            }
            track_a += 1;
        }
    }

    // 7. Track B: Dedekind-cut stress tests.
    for m in 0..5 {
        let u = crt_approach_e1(m);
        ensure!(ray_sin_sq(&u, &e1)? < q(1, 2) && dedekind_ray_cut(&u) == q0(), "dedekind_ray_cut local constancy near tomo_e1 failed");
    }
    let near_e2 = GVec::real(q(1, 4), q1(), q(1, 4));
    ensure!(
        ray_sin_sq(&near_e2, &tomo_e2())? < q(1, 3) && dedekind_ray_cut(&near_e2) == q1(),
        "dedekind_ray_cut local constancy near tomo_e2 failed"
    );
    ensure!(
        sum3(dedekind_ray_cut(&tomo_e3()), dedekind_ray_cut(&tomo_e12()), dedekind_ray_cut(&partner_e12_minus())) == q0(),
        "Expected dedekind_ray_cut sum 0 on (tomo_e3, tomo_e12, partner_e12_minus)"
    );
    for (a, b) in [(0i64, 1i64), (1, 2), (1, 3), (85, 100)] {
        let (base, ortho, pos, neg) = (gaussian_halving_base(a, b), gaussian_halving_ortho(a, b), gaussian_halving_pos(a, b), gaussian_halving_neg(a, b));
        ensure!(is_frame(&base, &tomo_e3(), &ortho) && is_frame(&pos, &neg, &ortho), "Gaussian-halving frame check failed at ({a}, {b})");
        for (name, f) in &nonneg {
            ensure!(qi(2) * f(&pos) == f(&base) + f(&tomo_e3()), "Gaussian-halving identity failed for {name}");
        }
        let (py, pn) = (pos.y.norm_sq(), pos.norm_sq());
        ensure!(
            qi(3) * &py * &py < &pn * &pn
                && dedekind_ray_cut(&base) == q1()
                && dedekind_ray_cut(&tomo_e3()) == q0()
                && dedekind_ray_cut(&pos) == q0()
                && qi(2) * dedekind_ray_cut(&pos) != dedekind_ray_cut(&base) + dedekind_ray_cut(&tomo_e3()),
            "dedekind_ray_cut Gaussian-halving cone-exit check failed at ({a}, {b})"
        );
    }
    let lc_probes = [
        tomo_e1(),
        tomo_e2(),
        tomo_e3(),
        tomo_e12(),
        tomo_e23i(),
        witness_111(),
        witness_neg211(),
        GVec::ints(85, 100, 0),
        GVec::ints(86, 100, 0),
        gaussian_halving_base(1, 2),
        gaussian_halving_pos(1, 2),
    ];
    for v0 in &lc_probes {
        let theta = dedekind_local_constancy_theta(v0)?;
        let delta = dedekind_local_constancy_radius(v0)?;
        ensure!(delta > q0() && delta == &theta * &theta, "Expected positive local constancy radius for v0={}", v0.repr());
        let step = &theta / qi(4);
        for (sx, sy, sz) in [(1i64, -1i64, 1i64), (-1, 1, -1), (1, 1, 0), (0, 1, 1)] {
            let vp = GVec::new(
                &v0.x + &GaussRat::real(qi(sx) * &step),
                &v0.y + &GaussRat::real(qi(sy) * &step),
                &v0.z + &GaussRat::new(q0(), qi(sz) * &step),
            );
            ensure!(
                dist_sq_vec(&vp, v0) < delta && dedekind_ray_cut(&vp) == dedekind_ray_cut(v0),
                "dedekind_ray_cut local constancy failed at v0={}",
                v0.repr()
            );
        }
    }
    let mut bessel_anchors = nine_anchor_list();
    bessel_anchors.extend([witness_111(), witness_p7()]);
    let half = q(1, 2);
    let mut bessel = 0usize;
    for (fname, u, v, w) in &frames {
        for anchor in &bessel_anchors {
            let mut in_cap = 0;
            for vec in [u, v, w] {
                if ray_sin_sq(vec, anchor)? < half {
                    in_cap += 1;
                }
            }
            ensure!(in_cap <= 1, "More than one frame vector in < 1/2 polar cap on {fname} for anchor={}", anchor.repr());
            for (p, qv) in [(u, v), (u, w), (v, w)] {
                let expected = p.inner(anchor).norm_sq() / (p.norm_sq() * anchor.norm_sq());
                let (sp_, sq_) = (ray_sin_sq(p, anchor)?, ray_sin_sq(qv, anchor)?);
                ensure!(q1() - &sp_ == expected, "Projector quadRay identity failed on {fname}");
                ensure!(
                    &sp_ + &sq_ >= q1(),
                    "Orthogonal Bessel bound failed on frame {fname}: p={}, q={}, anchor={}",
                    p.repr(),
                    qv.repr(),
                    anchor.repr()
                );
                ensure!(!(sp_ < half && sq_ < half), "Orthogonal polar-cap disjointness failed on frame {fname}");
                bessel += 1;
            }
        }
    }

    // 8. General-anchor meridian coupling and anchor isolation.
    let anchor_ortho = [
        ("tomo_e1", tomo_e1(), GVec::ints(0, 1, 2)),
        ("tomo_e2", tomo_e2(), GVec::ints(2, 0, -1)),
        ("tomo_e3", tomo_e3(), GVec::ints(1, -2, 0)),
        ("tomo_e12", tomo_e12(), partner_e12_minus()),
        ("tomo_e13", tomo_e13(), partner_e13_minus()),
        ("tomo_e23", tomo_e23(), partner_e23_minus()),
        ("tomo_e12i", tomo_e12i(), partner_e12i_minus()),
        ("tomo_e13i", tomo_e13i(), partner_e13i_minus()),
        ("tomo_e23i", tomo_e23i(), partner_e23i_minus()),
    ];
    let mut target1 = 0usize;
    for (aname, a, ybase) in &anchor_ortho {
        for (n, d) in [(1i64, 1i64), (1, 3), (2, 5)] {
            let y = ybase.rmul(&q(n, d));
            ensure!(a.inner(&y) == gz, "Expected y orthogonal to {aname}");
            let step = anchor_meridian_step(a, &y);
            let ortho = anchor_meridian_ortho(a, &y);
            let kelvin = anchor_kelvin_eq(a, &y);
            let cross = herm_cross(a, &y);
            ensure!(is_frame(a, &y, &cross) && is_frame(&step, &ortho, &cross), "General-anchor meridian frame check failed for {aname}");
            ensure!(ortho.rmul(&(-q1() / y.norm_sq())) == a.add(&kelvin), "General-anchor Kelvin scaling failed for {aname}");
            let expected = y.norm_sq() / (a.norm_sq() + y.norm_sq());
            ensure!(
                ray_sin_sq(&step, a)? == expected && ray_sin_sq(&ortho, &y)? == expected,
                "anchorMeridianOrtho_raySinSq_eq failed for {aname}"
            );
            for (name, f) in &nonneg {
                ensure!(f(&step) - f(a) == f(&y) - f(&ortho), "anchor_meridian_kelvin_bridge failed for {name} on {aname}");
                ensure!(f(&step) + f(&a.add(&kelvin)) == f(a) + f(&y), "anchor_meridian_kelvin_bridge Kelvin sum failed for {name} on {aname}");
            }
            for (name, f) in &residuals {
                ensure!(f(&step) - f(a) == f(&y) - f(&ortho), "anchor_meridian_zeroWeight_bridge failed for {name} on {aname}");
            }
            target1 += 1;
        }
    }

    let mut pythagoras = 0usize;
    for (fname, u, v, w) in &frames {
        for anchor in &bessel_anchors {
            ensure!(
                sum3(ray_sin_sq(u, anchor)?, ray_sin_sq(v, anchor)?, ray_sin_sq(w, anchor)?) == qi(2),
                "frame_raySinSq_sum_eq_two failed on {fname} for anchor={}",
                anchor.repr()
            );
            pythagoras += 1;
        }
    }

    let anchor_frames = [
        ("std_basis", tomo_e1(), tomo_e2(), tomo_e3()),
        ("anchor_bisector_12", tomo_e3(), tomo_e12(), partner_e12_minus()),
        ("anchor_bisector_12i", tomo_e3(), tomo_e12i(), partner_e12i_minus()),
        ("anchor_bisector_23", tomo_e1(), tomo_e23(), partner_e23_minus()),
    ];
    let mut cross_anchor = 0usize;
    for (fname, u, v, w) in &frames {
        for (afname, a1, a2, a3) in &anchor_frames {
            let (su, sv, eta) = (ray_sin_sq(u, a1)?, ray_sin_sq(v, a2)?, ray_sin_sq(w, a3)?);
            ensure!(eta <= &su + &sv, "frame_third_raySinSq_le_add_of_ortho_anchors failed on {fname} vs {afname}");
            let h = &eta / qi(2);
            ensure!(!(su < h && sv < h), "fixed_anchor_frame_isolation_obstruction failed on {fname} vs {afname}");
            cross_anchor += 1;
        }
    }

    let w111 = witness_111();
    for (aname, a) in nine_anchors() {
        let s = ray_sin_sq(&w111, &a)?;
        ensure!(s <= q(2, 3), "Expected ray_sin_sq(witness_111, {aname}) <= 2/3, got {}", qs(&s));
    }
    for u in [
        witness_neg211(),
        partner_e12_minus(),
        partner_e13_minus(),
        partner_e23_minus(),
        GVec::ints(1, 2, -3),
        GVec::gv(1, 1, -1, 0, 0, -1),
    ] {
        ensure!(u.inner(&w111) == gz, "Expected {} orthogonal to witness_111", u.repr());
        for (aname, a) in nine_anchors() {
            ensure!(
                ray_sin_sq(&u, &a)? >= q(1, 3),
                "ortho_witness111_raySinSq_nineAnchors_ge_one_third failed for {} vs {aname}",
                u.repr()
            );
        }
    }

    // 8(a): the fifth-ball determination of witness_111 and witness_neg211 isolation.
    let (p120, p2m15, wn211) = (probe_120(), probe_2m15(), witness_neg211());
    ensure!(is_frame(&wn211, &p120, &p2m15), "isFrame_witness_neg211_probe120_probe2m15 failed");
    ensure!(ray_sin_sq(&p120, &tomo_e12())? == q(1, 10), "Expected ray_sin_sq(probe_120, tomo_e12) == 1/10");
    ensure!(ray_sin_sq(&p2m15, &tomo_e3())? == q(1, 6), "Expected ray_sin_sq(probe_2m15, tomo_e3) == 1/6");
    for (name, f) in &residuals {
        ensure!(f(&w111) == f(&p120) + f(&p2m15), "residual_witness111_eq_sum_in_fifth_ball failed for {name}");
        let eps = qmax(qabs(&f(&p120)), qabs(&f(&p2m15)));
        ensure!(
            qabs(&f(&w111)) <= qi(2) * &eps && qabs(&f(&wn211)) <= qi(2) * &eps,
            "residual_witness111_abs_le_two_eps_of_fifth_ball failed for {name}"
        );
    }
    ensure!(ray_sin_sq(&wn211, &partner_e12_minus())? == q(1, 4), "Expected ray_sin_sq(witness_neg211, bisector_12_neg) == 1/4");
    let u_real = GVec::ints(1, 3, -1);
    let u_cplx = GVec::gv(1, 1, 1, 2, 1, 0);
    for (u, v) in [
        (p120.clone(), p2m15.clone()),
        (p2m15.clone(), p120.clone()),
        (w111.clone(), partner_e23_minus()),
        (partner_e23_minus(), w111.clone()),
        (u_real.clone(), herm_cross(&wn211, &u_real)),
        (u_cplx.clone(), herm_cross(&wn211, &u_cplx)),
    ] {
        ensure!(is_frame(&u, &v, &wn211), "Expected frame containing witness_neg211");
        let (a, b) = (ray_sin_sq(&u, &tomo_e12())?, ray_sin_sq(&v, &tomo_e3())?);
        let eighth = q(1, 8);
        ensure!(!(&a + &b < q(1, 4) || (a < eighth && b < eighth)), "witness_neg211_isolation_one_eighth failed");
    }

    // 8(b): perturbed two-frame bisector bounce-back.
    let u_pert = GVec::ints(1, 5, -6);
    let v_pert = herm_cross(&w111, &u_pert);
    let u_rev = herm_cross(&v_pert, &w111);
    let v_rev = herm_cross(&v_pert, &u_rev);
    let u_i1 = GVec::ints(1, 9, -13);
    let v_i1 = herm_cross(&v_pert, &u_i1);
    let u_i2 = GVec::ints(-1, 3, -8);
    let v_i2 = herm_cross(&v_pert, &u_i2);
    let b23 = partner_e23_minus();
    for (ub, vb, up, vp, positive) in [
        (b23.clone(), wn211.clone(), b23.clone(), w111.clone(), false),
        (u_pert.clone(), v_pert.clone(), u_rev, v_rev, false),
        (u_pert.clone(), v_pert.clone(), u_i1, v_i1, true),
        (u_pert, v_pert, u_i2, v_i2, true),
    ] {
        ensure!(is_frame(&w111, &ub, &vb) && is_frame(&vb, &up, &vp), "Bounce-back test frames invalid");
        ensure!(ray_sin_sq(&vb, &wn211)? <= ray_sin_sq(&ub, &b23)?, "First-step bounce-back bound failed");
        let lhs = ray_sin_sq(&vp, &w111)?;
        let rhs = ray_sin_sq(&ub, &b23)? + ray_sin_sq(&up, &b23)?;
        ensure!(!(positive && lhs <= q0()), "Expected non-trivial positive LHS in perturbed bounce-back");
        ensure!(lhs <= rhs, "Second-step bounce-back bound failed");
    }

    // 8(c): witness_123 isolation from the 15 rays.
    let w123 = witness_123();
    for (aname, a) in nine_anchors() {
        ensure!(ray_sin_sq(&w123, &a)? <= q(13, 14), "witness123_raySinSq_nineAnchors_le failed on {aname}");
    }
    for (bname, b) in six_partners() {
        ensure!(ray_sin_sq(&w123, &b)? <= q(27, 28), "witness123_raySinSq_sixBisectors_le failed on {bname}");
    }
    for u in [
        GVec::ints(2, -1, 0),
        GVec::ints(3, 0, -1),
        GVec::ints(0, 3, -2),
        GVec::ints(1, 1, -1),
        GVec::ints(5, -1, -1),
        GVec::gv(1, 1, 1, -2, -1, 1),
    ] {
        let v = herm_cross(&w123, &u);
        ensure!(is_frame(&w123, &u, &v), "Expected frame (witness_123, {}, {})", u.repr(), v.repr());
        for partner in [&u, &v] {
            for (aname, a) in nine_anchors() {
                ensure!(
                    ray_sin_sq(partner, &a)? >= q(1, 14),
                    "frame_witness123_partners_isolated_from_nine_and_six failed on anchor {aname}"
                );
            }
            for (bname, b) in six_partners() {
                ensure!(
                    ray_sin_sq(partner, &b)? >= q(1, 28),
                    "frame_witness123_partners_isolated_from_nine_and_six failed on bisector {bname}"
                );
            }
        }
    }

    // 8(d): meridian-step orthogonal decomposition.
    let mut decomp = 0usize;
    for u in &tv {
        let v_col = u.smul(&GaussRat::of(2, -1));
        ensure!(
            ray_sin_sq(u, &v_col)? == q0() && u.smul(&proj_scalar(u, &v_col)) == v_col,
            "eq_of_raySinSq_eq_zero collinear check failed"
        );
        for v in &tv {
            let s = ray_sin_sq(u, v)?;
            if s > q0() && s < q1() {
                let a = u.smul(&proj_scalar(u, v));
                let y = v.sub(&a);
                ensure!(
                    a.inner(&y) == gz && a.add(&y) == *v && y.norm_sq() / (a.norm_sq() + y.norm_sq()) == s,
                    "Meridian-step orthogonal decomposition failed"
                );
                decomp += 1;
            }
        }
    }

    // 9-13: the Kochen-Specker replay, TFQ-0307 and TFQ-1057 sections 9 to 12.
    let ks = crate::ks_no_colouring::extract_and_verify_ks_no_colouring(root)?;
    let tiers = tfq_0307::verify_tfq_0307_four_tier_classification()?;
    let s9 = tfq_1057_s9::verify()?;
    let s10 = tfq_1057_s10::verify()?;
    let s11 = tfq_1057_s11::verify()?;
    let s12 = tfq_1057_s12::verify()?;

    Ok(obj![
        ("schema_version", 1i64),
        ("phase", "Phase 2 \u{2014} Finite and Exact-Arithmetic Gleason Model"),
        ("frames_verified", frames.len()),
        ("residuals_verified", Json::Obj(residual_summary)),
        ("crt_archimedean_padic_collision_checks", Json::Arr(crt)),
        ("projection_identity_pairs_verified", projection),
        ("two_frame_meridian_antisymmetry_verified", true),
        ("track_a_piron_soler_chain_checks", track_a),
        ("track_b_irrational_locus_stress_tests_verified", true),
        ("ortho_bessel_pairs_verified", bessel),
        ("target1_general_anchor_meridian_checks", target1),
        ("spherical_frame_pythagoras_checks", pythagoras),
        ("two_frame_cross_anchor_checks", cross_anchor),
        ("witness_111_nine_anchor_isolation_verified", true),
        ("witness_111_two_frame_fifth_ball_verified", true),
        ("witness_neg211_one_eighth_isolation_verified", true),
        ("perturbed_two_frame_bounce_back_verified", true),
        ("witness_123_fifteen_ray_isolation_verified", true),
        ("meridian_step_modulus_decomp_pairs_verified", decomp),
        ("ks_no_colouring_certificate", ks),
        ("tfq_0307_four_tier_classification", tiers),
        ("tfq_1057_multi_frame_incidence_and_amplification", s9),
        ("tfq_1057_section10_chain_step_scaling_and_triangle", s10),
        ("tfq_1057_section11_frame_cancellation_and_inv_k_counterexample", s11),
        ("tfq_1057_section12_moving_frames_baire_and_signed_counterexamples", s12),
        ("status", "PASS"),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_corpus_has_22_frames() {
        let frames = build_test_frames();
        assert_eq!(frames.len(), 22);
        assert!(frames.iter().all(|(_, u, v, w)| is_frame(u, v, w)));
    }
}
