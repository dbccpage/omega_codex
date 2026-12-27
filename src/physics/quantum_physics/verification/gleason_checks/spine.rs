//! Phase 5 receipt: the 8-stage continuum derivation spine of
//! `fm/lean/Studies/ContinuumDerivationSpine.lean`, the TFQ-0307 bridge and the five-node synthesis.
//!
//! AuthorityEffect: None. Each stage checks a fixed finite instance of its identity or bound in
//! exact arithmetic. The synthesis also checks that the Lean text names its three Stage 10
//! theorems and their `#print axioms` lines; that is a text check, not a kernel replay.

use crate::exact::{pow2, q, q0, q1, qabs, qi, qs, Q};
use crate::gauss::GaussRat;
use crate::json::Json;
use crate::{development, ensure, ks_no_colouring, obj, tfq_0307, tfq_1057_s10, Check, CheckError};
use sha2::{Digest, Sha256};
use std::path::Path;

/// The Lean module this receipt describes.
pub const LEAN_MODULE: &str = "fm/lean/Studies/ContinuumDerivationSpine.lean";

/// The Stage 10 theorems the Lean module must state and print axioms for.
pub const STAGE10_DECLS: [&str; 3] = [
    "tfq1057_collar_chain_and_drift_synthesis",
    "tfq1059_real_and_complex_sphere_spectral_synthesis",
    "five_node_gleason_and_born_spine_synthesis",
];

type V3 = [GaussRat; 3];
type M3 = [V3; 3];

macro_rules! req {
    ($cond:expr) => {
        ensure!($cond, "spine check failed: {}", stringify!($cond))
    };
}

fn g(a: i64, b: i64) -> GaussRat {
    GaussRat::of(a, b)
}

fn gq(a: Q, b: Q) -> GaussRat {
    GaussRat::new(a, b)
}

fn add(u: &V3, v: &V3) -> V3 {
    [&u[0] + &v[0], &u[1] + &v[1], &u[2] + &v[2]]
}

fn sub(u: &V3, v: &V3) -> V3 {
    [&u[0] - &v[0], &u[1] - &v[1], &u[2] - &v[2]]
}

fn scale(c: &GaussRat, v: &V3) -> V3 {
    [c * &v[0], c * &v[1], c * &v[2]]
}

fn dot(u: &V3, v: &V3) -> GaussRat {
    &(&(&u[0].conj() * &v[0]) + &(&u[1].conj() * &v[1])) + &(&u[2].conj() * &v[2])
}

fn nsq(u: &V3) -> Q {
    u[0].norm_sq() + u[1].norm_sq() + u[2].norm_sq()
}

fn mat_vec(m: &M3, v: &V3) -> V3 {
    [0, 1, 2].map(|r| &(&(&m[r][0] * &v[0]) + &(&m[r][1] * &v[1])) + &(&m[r][2] * &v[2]))
}

fn adj(m: &M3) -> M3 {
    [0, 1, 2].map(|c| [0, 1, 2].map(|r| m[r][c].conj()))
}

fn mat_mul(a: &M3, b: &M3) -> M3 {
    [0, 1, 2].map(|r| [0, 1, 2].map(|c| &(&(&a[r][0] * &b[0][c]) + &(&a[r][1] * &b[1][c])) + &(&a[r][2] * &b[2][c])))
}

fn m3(rows: [[(i64, i64); 3]; 3]) -> M3 {
    rows.map(|r| r.map(|(a, b)| g(a, b)))
}

fn v3(xs: [(i64, i64); 3]) -> V3 {
    xs.map(|(a, b)| g(a, b))
}

/// Stage 1: norm multiplicativity and interference cross-terms over Q(i).
pub fn stage_1() -> Check<Json> {
    let i = GaussRat::i();
    let pairs = [(g(3, -2), g(1, 4)), (gq(q(2, 3), q(-1, 5)), gq(q(3, 4), q(2, 7)))];
    for (z, w) in &pairs {
        req!((z * w).norm_sq() == z.norm_sq() * w.norm_sq());
        let prod = &z.conj() * w;
        let re_pol = ((z + w).norm_sq() - z.norm_sq() - w.norm_sq()) / qi(2);
        let iw = &i * w;
        let im_pol = -(((z + &iw).norm_sq() - z.norm_sq() - iw.norm_sq()) / qi(2));
        req!(prod.re == re_pol && prod.im == im_pol);
    }
    Ok(obj![("verified", true), ("pairs_checked", pairs.len())])
}

/// Stage 2: the parallelogram law and complex polarization.
pub fn stage_2() -> Check<Json> {
    let i = GaussRat::i();
    let u = v3([(1, 2), (-1, 1), (2, 0)]);
    let v = v3([(2, -1), (0, 3), (-1, 1)]);
    let lhs = nsq(&add(&u, &v)) + nsq(&sub(&u, &v));
    req!(lhs == qi(2) * (nsq(&u) + nsq(&v)));
    let ip = dot(&u, &v);
    let iv = scale(&i, &v);
    req!(ip.re == (nsq(&add(&u, &v)) - nsq(&sub(&u, &v))) / qi(4));
    req!(ip.im == (nsq(&sub(&u, &iv)) - nsq(&add(&u, &iv))) / qi(4));
    Ok(obj![("verified", true), ("parallelogram_lhs_rhs", qs(&lhs)), ("polarized_inner_re", qs(&ip.re)), ("polarized_inner_im", qs(&ip.im))])
}

/// Stage 3: Cauchy-Schwarz, Born unit-interval bounds and frame normalization.
pub fn stage_3() -> Check<Json> {
    let b = m3([[(1, 0), (0, 1), (0, 0)], [(0, 0), (1, 0), (1, 1)], [(1, -1), (0, 0), (1, 0)]]);
    let frob = b.iter().flatten().map(GaussRat::norm_sq).fold(q0(), |a, x| a + x);
    let ba = adj(&b);
    let mut probs = Vec::new();
    for vec in [v3([(1, 0), (1, 0), (0, 0)]), v3([(1, 0), (-1, 0), (0, 0)]), v3([(0, 0), (0, 0), (1, 0)])] {
        let num = nsq(&mat_vec(&ba, &vec));
        let den = &frob * nsq(&vec);
        req!(num >= q0() && num <= den);
        probs.push(num / den);
    }
    let total = probs.iter().fold(q0(), |a, x| a + x);
    req!(total == q1());
    Ok(obj![
        ("verified", true),
        ("frame_probabilities", Json::Arr(probs.iter().map(|p| Json::from(qs(p))).collect())),
        ("frame_sum", qs(&total)),
    ])
}

/// Stage 4: complex dimension multiplicativity versus the real symmetric deficit.
pub fn stage_4() -> Check<Json> {
    for da in [2i64, 3, 4] {
        for db in [2i64, 3, 4] {
            req!((da * db).pow(2) == da.pow(2) * db.pow(2));
            let sym_ab = da * db * (da * db + 1) / 2;
            let sym_a = da * (da + 1) / 2;
            let sym_b = db * (db + 1) / 2;
            let deficit = 4 * sym_ab - 4 * sym_a * sym_b;
            req!(deficit == da * db * (da - 1) * (db - 1));
            req!(deficit > 0);
        }
    }
    Ok(obj![
        ("verified", true),
        ("two_qubit_complex_dim", 16i64),
        ("two_rebit_symmetric_composite_dim", 10i64),
        ("two_rebit_symmetric_product_dim", 9i64),
        ("two_rebit_deficit", 1i64),
    ])
}

/// Stage 5: unitaries preserve inner products; skew-Hermitian generators are Cayley isometric.
pub fn stage_5() -> Check<Json> {
    let u_m: M3 = [
        [gq(q(3, 5), q0()), gq(q0(), q(4, 5)), GaussRat::zero()],
        [gq(q0(), q(4, 5)), gq(q(3, 5), q0()), GaussRat::zero()],
        [GaussRat::zero(), GaussRat::zero(), g(1, 0)],
    ];
    let id = m3([[(1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (1, 0)]]);
    req!(mat_mul(&adj(&u_m), &u_m) == id);
    let u = v3([(1, 1), (2, -1), (0, 3)]);
    let v = v3([(-1, 2), (1, 0), (1, 1)]);
    req!(dot(&mat_vec(&u_m, &u), &mat_vec(&u_m, &v)) == dot(&u, &v));
    req!(nsq(&mat_vec(&u_m, &u)) == nsq(&u));
    let k = m3([[(0, 2), (1, 1), (0, -1)], [(-1, 1), (0, -1), (2, 0)], [(0, -1), (-2, 0), (0, 3)]]);
    let kv = mat_vec(&k, &u);
    req!(dot(&u, &kv).re == q0());
    req!(nsq(&add(&u, &kv)) == nsq(&sub(&u, &kv)));
    Ok(obj![
        ("verified", true),
        ("unitary_norm_preserved", qs(&nsq(&u))),
        ("skew_hermitian_re_quad", "0"),
        ("cayley_norm_lhs_rhs", qs(&nsq(&add(&u, &kv)))),
    ])
}

/// Stage 6: a complete two-branch Kraus family preserves the squared norm.
pub fn stage_6() -> Check<Json> {
    let o = GaussRat::zero;
    let k0: M3 = [[g(1, 0), o(), o()], [o(), gq(q(3, 5), q0()), o()], [o(), o(), o()]];
    let k1: M3 = [[o(), o(), o()], [o(), gq(q0(), q(4, 5)), o()], [o(), o(), g(1, 0)]];
    let v = v3([(1, 2), (2, -1), (-1, 3)]);
    let branch = nsq(&mat_vec(&k0, &v)) + nsq(&mat_vec(&k1, &v));
    req!(branch == nsq(&v));
    Ok(obj![("verified", true), ("kraus_branch_norm_sum", qs(&branch)), ("input_norm_sq", qs(&nsq(&v)))])
}

/// Stage 7: the tight-state bounded-observable tail estimate.
pub fn stage_7() -> Check<Json> {
    let c = qi(2);
    let (n, m) = (6i64, 6i64);
    let eps = q1() / pow2(n as u32);
    let tail = (0..m)
        .map(|k| {
            let j = n + k;
            let sign = if j % 2 == 0 { q1() } else { qi(-1) };
            q1() / pow2((j + 1) as u32) * sign * q(2 * j + 1, j + 1)
        })
        .fold(q0(), |a, x| a + x);
    req!(qabs(&tail) <= &c * &eps);
    Ok(obj![
        ("verified", true),
        ("cutoff_N", n),
        ("window_M", m),
        ("abs_tail_expectation", qs(&qabs(&tail))),
        ("tightness_bound_C_eps", qs(&(&c * &eps))),
    ])
}

/// Stage 8: exact second-difference Laplacians on quadratic and quartic modes.
pub fn stage_8() -> Check<Json> {
    let (c0, c1, c2, c3, c4) = (q(1, 2), q(-3, 4), q(5, 3), q(1, 5), q(-2, 7));
    let (x, a) = (q(3, 2), q(1, 4));
    let pw = |y: &Q, k: u32| (0..k).fold(q1(), |acc, _| acc * y);
    let f_quad = |y: &Q| &c0 + &c1 * y + &c2 * pw(y, 2);
    let lap = |f: &dyn Fn(&Q) -> Q| (f(&(&x + &a)) - qi(2) * f(&x) + f(&(&x - &a))) / pw(&a, 2);
    let lap_quad = lap(&f_quad);
    req!(lap_quad == qi(2) * &c2);
    let f_quart = |y: &Q| &c0 + &c1 * y + &c2 * pw(y, 2) + &c3 * pw(y, 3) + &c4 * pw(y, 4);
    let lap_quart = lap(&f_quart);
    let second = qi(2) * &c2 + qi(6) * &c3 * &x + qi(12) * &c4 * pw(&x, 2);
    let rem = &lap_quart - &second;
    req!(rem == qi(2) * &c4 * pw(&a, 2));
    Ok(obj![
        ("verified", true),
        ("quadratic_laplacian_exact", qs(&lap_quad)),
        ("quartic_second_deriv", qs(&second)),
        ("quartic_O_a2_remainder", qs(&rem)),
    ])
}

fn at<'a>(j: &'a Json, path: &[&str]) -> Check<&'a Json> {
    let mut cur = j;
    for k in path {
        cur = cur.get(k).ok_or_else(|| CheckError(format!("receipt has no key {}", path.join("."))))?;
    }
    Ok(cur)
}

/// The TFQ-0307 bridge: the Kochen-Specker certificate and four-tier classification, with
/// their headline counts pinned.
pub fn tfq_0307_bridge(root: &Path) -> Check<Json> {
    let ks = ks_no_colouring::extract_and_verify_ks_no_colouring(root)?;
    let tiers = tfq_0307::verify_tfq_0307_four_tier_classification()?;
    for (key, want) in [
        ("box_rays_count", 49i64),
        ("pair_completion_frames_count", 82),
        ("internal_triple_frames_count", 26),
        ("total_frame_declarations", 108),
        ("distinct_ordered_frames", 103),
        ("distinct_canonical_w_ordered_frames", 96),
        ("distinct_sign_normalized_unordered_frames", 86),
        ("distinct_raw_vectors", 121),
        ("distinct_canonical_projective_rays", 99),
    ] {
        ensure!(*at(&ks, &[key])? == Json::Int(want), "spine check failed: ks {key} != {want}");
    }
    req!(*at(&ks, &["full_ks_scenario", "zero_one_valuations_count"])? == Json::Int(0));
    req!(*at(&ks, &["full_ks_scenario", "admits_exotic_qi3_nonneg_valuation"])? == Json::Bool(true));
    req!(*at(&ks, &["full_ks_scenario", "latitude_symmetry_assumed"])? == Json::Bool(false));
    req!(*at(&tiers, &["tier1_zero_one_kochen_specker", "fifteen_anchor_bisector_zero_one_valuations"])? == Json::Int(48));
    req!(*at(&tiers, &["tier3_operator_effect_valuation_algebraic_born", "excludes_exotic_qi3_without_topology"])? == Json::Bool(true));
    Ok(obj![("verified", true), ("ks_no_colouring_certificate", ks), ("tfq_0307_four_tier_classification", tiers)])
}

/// Check that the Lean text states each Stage 10 theorem and prints its axioms.
pub fn check_stage10_lean_text(lean_text: &str) -> Check<()> {
    for decl in STAGE10_DECLS {
        ensure!(lean_text.contains(&format!("theorem {decl}")), "Missing Stage 10 theorem {decl}");
        ensure!(
            lean_text.contains(&format!("#print axioms BornFinite.ContinuumDerivationSpine.{decl}")),
            "Missing #print axioms for {decl}"
        );
    }
    Ok(())
}

/// The five-node synthesis: Stage 10 text checks plus TFQ-1057 section 10 and TFQ-1059 part F.
pub fn five_node_synthesis(root: &Path) -> Check<Json> {
    let text = std::fs::read_to_string(root.join(LEAN_MODULE)).map_err(|e| CheckError(format!("cannot read {LEAN_MODULE}: {e}")))?;
    five_node_synthesis_from_source(root, &text)
}

fn five_node_synthesis_from_source(root: &Path, text: &str) -> Check<Json> {
    check_stage10_lean_text(text)?;
    let development_source = crate::lean_source::input_bytes(root, development::LEAN_MODULE)?;
    crate::lean_audit::verify_imported_dependency(root, development::LEAN_MODULE, &development_source)?;
    let s10 = tfq_1057_s10::verify()?;
    let a = at(&s10, &["subsection_10a_meridian_step_bound_and_triangle_no_go"])?;
    let b = at(&s10, &["subsection_10b_sublinear_vs_inv_k_chain_drift"])?;
    let t = Json::Bool(true);
    req!(*at(a, &["uniform_step_bound_k0_excluded_as_delta_to_zero"])? == t);
    req!(*at(a, &["witness_111_min_ray_sin_sq_t9"])? == Json::from("1/3"));
    req!(*at(a, &["witness_111_min_ray_sin_sq_t15"])? == Json::from("1/3"));
    req!(*at(a, &["witness_123_min_ray_sin_sq_t15"])? == Json::from("3/28"));
    req!(*at(b, &["sublinear_drift_forces_zero_verified"])? == t);
    req!(*at(b, &["inv_k_step_error_preserves_constant_gap_verified"])? == t);
    let f = development::part_f_from_bytes(&development_source)?;
    req!(*at(&f, &["verified"])? == t);
    req!(*at(&f, &["tfq1059_declarations_count"])? == Json::Int(36));
    for k in [
        "sphere3_sInf_sSup_sandwich_verified",
        "sphereC_sInf_sSup_sandwich_verified",
        "real_triaxial_spectral_ordering_verified",
        "complex_triaxial_spectral_ordering_verified",
    ] {
        ensure!(*at(&f, &[k])? == t, "spine check failed: part F {k}");
    }
    let pick = |src: &Json, keys: &[&str]| -> Check<Json> {
        Ok(Json::Obj(keys.iter().map(|k| Ok((k.to_string(), at(src, &[k])?.clone()))).collect::<Check<Vec<_>>>()?))
    };
    let mut drift = match pick(a, &["uniform_step_bound_k0_excluded_as_delta_to_zero", "witness_111_min_ray_sin_sq_t9", "witness_111_min_ray_sin_sq_t15", "witness_123_min_ray_sin_sq_t15"])? {
        Json::Obj(kv) => kv,
        _ => unreachable!(),
    };
    if let Json::Obj(kv) = pick(b, &["sublinear_drift_forces_zero_verified", "inv_k_step_error_preserves_constant_gap_verified"])? {
        drift.extend(kv);
    }
    let spectral = pick(
        &f,
        &[
            "tfq1059_declarations_count",
            "sphere3_sInf_sSup_sandwich_verified",
            "sphereC_sInf_sSup_sandwich_verified",
            "real_triaxial_spectral_ordering_verified",
            "complex_triaxial_spectral_ordering_verified",
            "spectral_families_tested",
        ],
    )?;
    Ok(obj![
        ("verified", true),
        ("stage_10_lean_declarations", STAGE10_DECLS.to_vec()),
        ("tfq_1057_collar_step_scaling_and_drift", Json::Obj(drift)),
        ("tfq_1059_sphere3_and_sphereC_spectral_synthesis", spectral),
    ])
}

/// Run all stages, the bridge and the synthesis, and return the Phase 5 receipt.
pub fn build_receipt(root: &Path) -> Check<Json> {
    let bytes = std::fs::read(root.join(LEAN_MODULE)).map_err(|e| CheckError(format!("cannot read {LEAN_MODULE}: {e}")))?;
    let text = std::str::from_utf8(&bytes).map_err(|e| CheckError(format!("cannot read {LEAN_MODULE}: {e}")))?;
    Ok(obj![
        ("schema_version", "1.0.0"),
        ("authority_effect", "None"),
        ("phase", "Phase 5 - 8-Stage Inherited Continuum Derivation Spine"),
        ("lean_module", obj![("path", LEAN_MODULE), ("sha256", hex::encode(Sha256::digest(&bytes)))]),
        (
            "stages",
            obj![
                ("stage_1_scalar_field_emergence", stage_1()?),
                ("stage_2_inner_product_and_parallelogram", stage_2()?),
                ("stage_3_state_effect_cone_duality", stage_3()?),
                ("stage_4_composite_tensor_local_tomography", stage_4()?),
                ("stage_5_wigner_stone_unitary_dynamics", stage_5()?),
                ("stage_6_kraus_cptp_and_luders_update", stage_6()?),
                ("stage_7_directed_continuum_limit", stage_7()?),
                ("stage_8_discrete_lattice_hamiltonian_bridge", stage_8()?),
            ]
        ),
        ("tfq_0307_operational_noncontextuality_bridge", tfq_0307_bridge(root)?),
        ("five_node_gleason_and_born_spine_synthesis", five_node_synthesis_from_source(root, text)?),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stage10_text_check_needs_both_lines() {
        let mut text = String::new();
        for d in STAGE10_DECLS {
            text.push_str(&format!("theorem {d}\n#print axioms BornFinite.ContinuumDerivationSpine.{d}\n"));
        }
        assert!(check_stage10_lean_text(&text).is_ok());
        assert!(check_stage10_lean_text(&text.replace("#print axioms", "-- axioms")).is_err());
    }

    #[test]
    fn stages_one_to_eight_pass() {
        for s in [stage_1, stage_2, stage_3, stage_4, stage_5, stage_6, stage_7, stage_8] {
            assert!(s().is_ok());
        }
    }
}
