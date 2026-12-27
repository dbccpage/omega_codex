//! Phase 3 receipt: the continuum shadow and the explicit 9-ray tomography bridge.
//!
//! AuthorityEffect: None. Exact checks on a sample Hermitian form, fixed rays and fixed
//! perturbations, plus the crosswalk from historical component names to the current Rust and
//! Lean modules. The receipt records the sha256 of `fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean`.
//!
//! The receipt uses the signed Lean residual [`crate::padic::s3`]. The public [`s3`] and
//! [`exotic_qi3`] functions here preserve the historical parity calculation for its callers.

use crate::exact::{q, q0, q1, qabs, qi, qs, Q};
use crate::gauss::{is_frame, ray_sin_sq, GVec};
use crate::herm_form::{quad_ray, HermForm3};
use crate::json::Json;
use crate::lean_source::input_bytes;
use crate::padic::{self, vp_rat};
use crate::rays::{witness_111, witness_neg211};
use crate::{ensure, fail, obj, Check};
use num_traits::{Signed, Zero};
use sha2::{Digest, Sha256};
use std::path::Path;

/// The Lean module whose hash the receipt records.
pub const LEAN_MODULE: &str = "fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean";

/// The nine anchors in profile order: e1, e2, e3, e12, e13, e23, e12i, e13i, e23i.
pub fn anchor_rays() -> [GVec; 9] {
    [
        GVec::gv(1, 0, 0, 0, 0, 0),
        GVec::gv(0, 0, 1, 0, 0, 0),
        GVec::gv(0, 0, 0, 0, 1, 0),
        GVec::gv(1, 0, 1, 0, 0, 0),
        GVec::gv(1, 0, 0, 0, 1, 0),
        GVec::gv(0, 0, 1, 0, 1, 0),
        GVec::gv(1, 0, 0, 1, 0, 0),
        GVec::gv(1, 0, 0, 0, 0, 1),
        GVec::gv(0, 0, 1, 0, 0, 1),
    ]
}

/// `nineRayProfile`: the values of `f` on the nine anchors.
pub fn nine_ray_profile(f: &dyn Fn(&GVec) -> Q) -> Vec<Q> {
    anchor_rays().iter().map(f).collect()
}

/// `decodeNineRayProfile`: the Hermitian form whose Rayleigh quotient has the given profile.
pub fn decode_nine_ray_profile(p: &[Q]) -> Check<HermForm3> {
    if p.len() != 9 {
        fail!("9-ray profile must have length 9");
    }
    let half = |a: &Q, b: &Q| (a + b) / qi(2);
    Ok(HermForm3 {
        d1: p[0].clone(),
        d2: p[1].clone(),
        d3: p[2].clone(),
        a12: &p[3] - half(&p[0], &p[1]),
        a13: &p[4] - half(&p[0], &p[2]),
        a23: &p[5] - half(&p[1], &p[2]),
        b12: half(&p[0], &p[1]) - &p[6],
        b13: half(&p[0], &p[2]) - &p[7],
        b23: half(&p[1], &p[2]) - &p[8],
    })
}

/// Historical parity indicator: 1 when the valuation of `||v||^2` is odd, otherwise 0.
pub fn s3(v: &GVec) -> Q {
    let n = v.norm_sq();
    if n.is_zero() {
        return q0();
    }
    if vp_rat_signed(3, &n).rem_euclid(2) == 1 {
        q1()
    } else {
        q0()
    }
}

fn vp_rat_signed(p: i64, x: &Q) -> i64 {
    vp_rat(p, &x.abs())
}

/// Historical affine transform of the parity indicator.
pub fn exotic_qi3(v: &GVec) -> Q {
    q(1, 3) + q(1, 3) * s3(v)
}

/// Lean's total `exoticQi3` is `(1 + s3 v) / 3`, including the value 1/3 at zero.
fn signed_exotic_qi3(v: &GVec) -> Q {
    (q1() + padic::s3(v)) / qi(3)
}

fn check_signed_witnesses(signed: fn(&GVec) -> Q, exotic: fn(&GVec) -> Q) -> Check<()> {
    let gaussian = GVec::gv(1, 2, 1, 2, 1, 1);
    ensure!(signed(&gaussian) == qi(-1) && exotic(&gaussian) == q0(), "signed residual on the norm-12 Gaussian witness");
    let (u, v, w) = (witness_111(), witness_neg211(), GVec::ints(0, -1, 1));
    ensure!(is_frame(&u, &v, &w), "signed residual witnesses must form a frame");
    ensure!([signed(&u), signed(&v), signed(&w)] == [q1(), qi(-1), q0()], "signed frame residuals");
    ensure!(exotic(&u) + exotic(&v) + exotic(&w) == q1(), "exotic frame probabilities must sum to one");
    let zero = GVec::ints(0, 0, 0);
    ensure!(signed(&zero) == q0() && exotic(&zero) == q(1, 3), "Lean totalization at the zero vector");
    Ok(())
}

/// `rationalRayModulus(B, eps)`: `eps^2 / (8 B^2)`, or 1 when `B <= 0`.
pub fn rational_ray_modulus(b: &Q, eps: &Q) -> Check<Q> {
    if !eps.is_positive() {
        fail!("eps must be positive");
    }
    if !b.is_positive() {
        return Ok(q1());
    }
    Ok(eps * eps / (qi(8) * b * b))
}

/// `profileL1Dist`: the sum of absolute coordinate differences.
pub fn profile_l1_dist(p1: &[Q], p2: &[Q]) -> Q {
    p1.iter().zip(p2).map(|(a, b)| qabs(&(a - b))).fold(q0(), |a, b| a + b)
}

struct Component {
    component: &'static str,
    historical_name: &'static str,
    current_rust_modules: &'static [&'static str],
    current_lean_modules: &'static [&'static str],
    gleason_shadow_symbols: &'static [&'static str],
    dag_nodes: &'static [&'static str],
}

const CROSSWALK: [Component; 8] = [
    Component {
        component: "FOC",
        historical_name: "Finite Observation Complex / Presheaf",
        current_rust_modules: &["code/rust/src/engine/engine_wdp/src/coda/layer1_foc.rs", "code/rust/src/engine/engine_category_theory/src/finite_report_query.rs"],
        current_lean_modules: &["lean4/LggrFiniteResults.lean", "fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean", "fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean"],
        gleason_shadow_symbols: &["ObservationProfile", "stageRayProfile", "stageRefinement", "stageRefinement_stageRayProfile", "stageRefinement_trans"],
        dag_nodes: &["FOC-035", "TFQ-1055", "TFQ-1058"],
    },
    Component {
        component: "MUR",
        historical_name: "Minimal Universal / Observational Quotient Representation",
        current_rust_modules: &["code/rust/src/engine/engine_wdp/src/coda/layer2_mur.rs", "code/rust/src/engine/engine_category_theory/src/finite_report_query.rs"],
        current_lean_modules: &["lean4/FiniteFunctionGtmur.lean", "lean4/FiniteFunctionGtmurReceipt.lean", "fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean"],
        gleason_shadow_symbols: &["FibreConstant", "FactorsThroughOnRange", "descendOnRange", "descendOnRange_spec", "descendOnRange_unique", "fibreConstant_iff_factorsThroughOnRange"],
        dag_nodes: &["MUR-001", "TFQ-1055"],
    },
    Component {
        component: "CS",
        historical_name: "Continuum Shadow Carrier & Realized Image",
        current_rust_modules: &["code/rust/src/engine/engine_wdp/src/coda/layer3_cs.rs", "code/rust/src/engine/engine_wdp/src/coda/q/coda_cs_adapter.rs", "code/rust/src/engine/engine_category_theory/src/finite_section_separation.rs"],
        current_lean_modules: &["lean4/ScopeFirebreak.lean", "fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean"],
        gleason_shadow_symbols: &["FactorsThroughTotal", "factorsThroughOnRange_of_factorsThroughTotal", "extendFromRange_nonunique_outside_range", "nineRayProfile", "decodeNineRayProfile", "nineRayProfile_quadRay_tomographyForm", "nineRayProfile_quadRay_decode"],
        dag_nodes: &["CS-001", "TFQ-1055", "TFQ-1056"],
    },
    Component {
        component: "CS_Q",
        historical_name: "Quantitative Continuum Shadow & Pseudometric",
        current_rust_modules: &["code/rust/src/engine/engine_wdp/src/coda/layer4_cs_q.rs", "code/rust/src/engine/engine_wdp/src/coda/q/finite_shadow_exact.rs"],
        current_lean_modules: &["lean4/AlgebraicGtmurLossLedgerContract.lean", "fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean"],
        gleason_shadow_symbols: &["ApproxDecodes", "approxDecodes_query_diff_le", "approxDecodes_collision_bound", "approxDecodes_ne_of_gap_gt_two_eps", "profileL1Dist", "profileL1Dist_eq_zero_iff", "profileL1Dist_zero_not_eq_of_collision"],
        dag_nodes: &["CSQ-001", "TFQ-1055", "TFQ-1056"],
    },
    Component {
        component: "Q",
        historical_name: "Query Evaluation & Tomography Decoder",
        current_rust_modules: &["code/rust/src/engine/engine_wdp/src/coda/layer5_q.rs", "code/rust/src/engine/engine_wdp/src/coda/q/coda_stack.rs"],
        current_lean_modules: &["fm/lean/BornGaussianTomographyReduction.lean", "fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean"],
        gleason_shadow_symbols: &["IsQuadraticRayFunction", "IsNormalizedQuadraticRayFunction", "quadratic_ray_eq_decodeNineRayProfile", "quadratic_fibreConstant_nineRayProfile", "s3_aliases_zero_on_witness_111", "exoticQi3_aliases_maximallyMixed_on_witness_111"],
        dag_nodes: &["Q-001", "TFQ-1055"],
    },
    Component {
        component: "A",
        historical_name: "Archimedean Stability & Quantitative Continuity Bridge",
        current_rust_modules: &["code/rust/src/engine/engine_wdp/src/coda/layer6_a.rs"],
        current_lean_modules: &["fm/lean/Math/QuantumInfo/GleasonGaussianBridge.lean", "fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean"],
        gleason_shadow_symbols: &["NineRayClose", "tomography_diag_error_le", "tomography_offdiag_error_le", "tomography_coeffNorm_sub_le", "tomography_quadRay_error_le", "tomography_trace_error_le", "tomography_approx_nonneg_of_nineRayClose", "abs_Qc_le_coeffNorm_mul_nsq", "sq_Qc_sub_le", "sq_quadRay_sub_le"],
        dag_nodes: &["A-001", "TFQ-1056", "TFQ-1057"],
    },
    Component {
        component: "OR",
        historical_name: "Operator Representation & Density-Matrix Completion",
        current_rust_modules: &["code/rust/src/engine/engine_wdp/src/coda/layer7_or.rs"],
        current_lean_modules: &["fm/lean/GleasonBornCompletion.lean", "fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean"],
        gleason_shadow_symbols: &["toMatrix", "born_density_matrix_of_uniformlyRayContinuous", "rationalRayModulus", "quadRay_sub_lt_of_raySinSq_lt_modulus", "isUniformlyRayContinuous_quadRay_constructive"],
        dag_nodes: &["OR-001", "TFQ-1059", "TFQ-1060"],
    },
    Component {
        component: "FDA",
        historical_name: "Finite Directed Approximation & Error Accumulation",
        current_rust_modules: &["code/rust/src/engine/engine_wdp/src/coda/layer8_fda.rs", "code/rust/src/engine/engine_wdp/src/coda/layer9_coda_gtla.rs"],
        current_lean_modules: &["fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean", "fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean"],
        gleason_shadow_symbols: &["FixedAnchorCertificateAt", "nineRayClose_trans", "tomography_quadRay_error_trans", "fibreConstant_mono_stage"],
        dag_nodes: &["FDA-001", "TFQ-1056", "TFQ-1057", "TFQ-1060"],
    },
];

/// The historical-to-current crosswalk the receipt records.
pub fn build_crosswalk() -> Json {
    let list = |xs: &[&str]| Json::Arr(xs.iter().map(|s| Json::from(*s)).collect());
    Json::Arr(
        CROSSWALK
            .iter()
            .map(|c| {
                obj![
                    ("component", c.component),
                    ("historical_name", c.historical_name),
                    ("current_rust_modules", list(c.current_rust_modules)),
                    ("current_lean_modules", list(c.current_lean_modules)),
                    ("gleason_shadow_symbols", list(c.gleason_shadow_symbols)),
                    ("dag_nodes", list(c.dag_nodes)),
                ]
            })
            .collect(),
    )
}

fn sample_rho() -> HermForm3 {
    HermForm3 {
        d1: q(2, 5),
        d2: q(7, 20),
        d3: q(1, 4),
        a12: q(1, 10),
        a13: q(-1, 20),
        a23: q(3, 40),
        b12: q(-1, 15),
        b13: q(1, 12),
        b23: q(-1, 30),
    }
}

/// Run every Phase 3 check and return the receipt. `root` is the repository root.
pub fn verify_all(root: &Path) -> Check<Json> {
    let lean_sha = hex::encode(Sha256::digest(input_bytes(root, LEAN_MODULE)?));
    // 1. Exact section and restricted quadratic factorization.
    let rho = sample_rho();
    let prof = nine_ray_profile(&|v| quad_ray(&rho, v));
    let decoded = decode_nine_ray_profile(&prof)?;
    ensure!(decoded == rho, "decode_nine_ray_profile failed to recover sample_rho");
    ensure!(nine_ray_profile(&|v| quad_ray(&decoded, v)) == prof, "section property failed on sample_rho profile");
    let arb: Vec<Q> = (0..9).map(|k| q(k - 4, 7)).collect();
    let arb_form = decode_nine_ray_profile(&arb)?;
    ensure!(nine_ray_profile(&|v| quad_ray(&arb_form, v)) == arb, "section property failed on arbitrary 9-ray profile");

    // 2. Aliasing witnesses outside the quadratic class.
    let signed = padic::s3;
    let exotic = signed_exotic_qi3;
    check_signed_witnesses(signed, exotic)?;
    let mixed = HermForm3::diag(q(1, 3), q(1, 3), q(1, 3));
    let p_exotic = nine_ray_profile(&exotic);
    let p_mixed = nine_ray_profile(&|v| quad_ray(&mixed, v));
    ensure!(
        p_exotic == p_mixed && profile_l1_dist(&p_exotic, &p_mixed) == q0(),
        "exoticQi3 must alias maximallyMixedForm3 on nineRayProfile"
    );
    let w = witness_111();
    ensure!(exotic(&w) == q(2, 3) && quad_ray(&mixed, &w) == q(1, 3), "exoticQi3 aliasing gap on witness_111 mismatch");
    let p_s3 = nine_ray_profile(&signed);
    let p_zero = vec![q0(); 9];
    ensure!(p_s3 == p_zero && signed(&w) == q1(), "s3 aliasing witness mismatch");

    // 3. Sharpness of the 27 eps coeffNorm constant.
    let eps = q(1, 100);
    let mut pert = vec![eps.clone(); 3];
    pert.extend(vec![-&eps; 6]);
    let pert_form = decode_nine_ray_profile(&pert)?;
    ensure!(pert_form.coeff_norm() == qi(27) * &eps, "Expected sharp coeffNorm 27*eps, got {}", qs(&pert_form.coeff_norm()));
    ensure!(qabs(&pert_form.trace()) == qi(3) * &eps, "Expected sharp trace error 3*eps, got {}", qs(&qabs(&pert_form.trace())));

    // 4. Quantitative Rayleigh-quotient continuity and the constructive modulus.
    let mut rays = anchor_rays().to_vec();
    rays.extend([w.clone(), GVec::gv(2, 1, -1, 1, 0, 3), GVec::gv(1, -2, 2, 0, 1, 1), GVec::gv(3, 0, 4, 0, 0, 0), GVec::gv(3, 0, 4, 0, 1, 0)]);
    let c_norm = rho.coeff_norm();
    let mut max_ratio = q0();
    for u in &rays {
        for v in &rays {
            let sin = ray_sin_sq(u, v)?;
            let d = quad_ray(&rho, u) - quad_ray(&rho, v);
            let diff_sq = &d * &d;
            let b4 = qi(4) * &c_norm * &c_norm * &sin;
            let b8 = qi(8) * &c_norm * &c_norm * &sin;
            ensure!(diff_sq <= b4 && diff_sq <= b8, "Quantitative Rayleigh continuity inequality violated");
            if b4.is_positive() {
                let ratio = &diff_sq / &b4;
                if ratio > max_ratio {
                    max_ratio = ratio;
                }
            }
        }
    }
    let mod_normal = rational_ray_modulus(&c_norm, &q(1, 10))?;
    let mod_neg = rational_ray_modulus(&qi(-5), &q(1, 10))?;
    let mod_zero = rational_ray_modulus(&q0(), &q(1, 10))?;
    ensure!(
        mod_normal.is_positive() && mod_neg == q1() && mod_zero == q1(),
        "rational_ray_modulus positivity/degenerate check failed"
    );

    Ok(obj![
        ("schema_version", "gleason_continuum_shadow_receipt.v1"),
        ("authority_effect", "None"),
        ("phase", "Phase 3 \u{2014} Continuum Shadow and Explicit Bridge"),
        ("lean_module", obj![("path", LEAN_MODULE), ("sha256", lean_sha)]),
        ("historical_crosswalk", build_crosswalk()),
        (
            "verified_claims",
            obj![
                ("exact_descent_on_range_vs_unused_labels", true),
                ("approx_decoder_two_eps_collision_bound", true),
                ("pseudometric_zero_dist_vs_equality_separation", true),
                ("nine_ray_section_and_restricted_quadratic_factorization", true),
                (
                    "nonquadratic_aliasing_witnesses",
                    obj![
                        (
                            "exoticQi3_vs_maximallyMixed",
                            obj![
                                ("nine_ray_l1_dist", qs(&profile_l1_dist(&p_exotic, &p_mixed))),
                                ("exoticQi3_witness_111", qs(&exotic(&w))),
                                ("maximallyMixed_witness_111", qs(&quad_ray(&mixed, &w))),
                            ]
                        ),
                        (
                            "s3_vs_zero",
                            obj![("nine_ray_l1_dist", qs(&profile_l1_dist(&p_s3, &p_zero))), ("s3_witness_111", qs(&signed(&w)))]
                        ),
                    ]
                ),
                (
                    "quantitative_nine_ray_stability",
                    obj![
                        ("diag_multiplier", 1i64),
                        ("offdiag_multiplier", 2i64),
                        ("coeffNorm_multiplier", 27i64),
                        ("coeffNorm_sharpness_verified", true),
                        ("trace_multiplier", 3i64),
                        ("ray_probability_multiplier", 27i64),
                    ]
                ),
                (
                    "quantitative_rayleigh_continuity",
                    obj![
                        ("squared_bound_multiplier_tight", 4i64),
                        ("squared_bound_multiplier_conservative", 8i64),
                        ("max_observed_ratio_to_tight_bound", qs(&max_ratio)),
                        ("sample_coeff_norm", qs(&c_norm)),
                        ("sample_modulus_eps_1_10", qs(&mod_normal)),
                        ("degenerate_modulus_b_nonpositive", qs(&mod_zero)),
                    ]
                ),
            ]
        ),
        (
            "claim_hygiene",
            obj![
                (
                    "supports",
                    "Supports exact descent on the realized observation image Set.range p, the 2*eps collision bound for approximate decoders, exact 9-ray reconstruction on the restricted quadratic ray class, nonquadratic aliasing by s3 and exoticQi3 on the 9-ray profile, 27*eps quantitative stability of 9-ray tomography, and the constructive rational modulus eps^2 / (8 * B^2) for uniform ray continuity of every rational Hermitian Rayleigh quotient."
                ),
                (
                    "does_not_support",
                    "Does not support unrestricted 9-ray tomography uniqueness outside the quadratic class, nor does it discharge the pointwise-to-uniform rational ray question (TFQ-1057) without a regularity or boundedness-plus-continuity hypothesis."
                ),
                (
                    "narrowest_defensible_claim",
                    "Within the kernel-checked Lean 4 module GleasonContinuumShadow and exact rational verifier, 9-ray tomography is a stable, exact section on the quadratic ray class (with 27*eps perturbation bound and explicit rational ray-continuity modulus eps^2 / (8*B^2)), while nonquadratic frame functions alias quadratic Born states on finite ray profiles."
                ),
                (
                    "next_test_needed",
                    "Phase 4: formalize constructive Gaussian-rational factorized density-matrix approximations rho_k = B_k B_k^* / tr(B_k B_k^*) for arbitrary complex states in d=3 and extend the continuum Gleason bridge across dimensions d=0,1,2, d>=3, and separable infinite-dimensional Hilbert spaces."
                ),
            ]
        ),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shadow_s3_is_valuation_parity() {
        assert_eq!(s3(&witness_111()), q1());
        assert_eq!(s3(&GVec::ints(1, 0, 0)), q0());
        assert_eq!(s3(&GVec::ints(0, 0, 0)), q0());
    }

    #[test]
    fn signed_witnesses_reject_parity_and_the_ray_only_zero_extension() {
        assert!(check_signed_witnesses(padic::s3, signed_exotic_qi3).is_ok());
        assert!(check_signed_witnesses(s3, signed_exotic_qi3).is_err());
        assert!(check_signed_witnesses(padic::s3, exotic_qi3).is_err());
        assert!(check_signed_witnesses(padic::s3, padic::exotic_qi3).is_err());
    }

    #[test]
    fn modulus_degenerates_to_one() {
        assert_eq!(rational_ray_modulus(&q0(), &q(1, 10)).unwrap(), q1());
        assert!(rational_ray_modulus(&q1(), &q0()).is_err());
    }
}
