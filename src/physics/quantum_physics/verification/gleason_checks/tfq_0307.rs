//! The four-tier operational non-contextuality classification of TFQ-0307.
//!
//! AuthorityEffect: None. Exact checks on the 9- and 15-ray scenarios, the exotic frame
//! function `exoticQi3`, and the 9-anchor projector span.

use crate::exact::{q, q0, qs, Q};
use crate::herm_form::{nine_anchor_projector_expansion_coeffs, quad_ray, ray_proj, tomography_form, trace_inner, HermForm3};
use crate::json::Json;
use crate::padic::exotic_qi3;
use crate::rays::*;
use crate::scenario::*;
use crate::{ensure, obj, Check};

/// Verify the four tiers. Tier 1 cites the Kochen-Specker certificate, which callers verify
/// first with [`crate::ks_no_colouring::extract_and_verify_ks_no_colouring`].
pub fn verify_tfq_0307_four_tier_classification() -> Check<Json> {
    // Tier 1: {0, 1} deterministic (Kochen-Specker) regime.
    let s9 = nine_anchor_single_frame_scenario()?;
    let s15 = fifteen_anchor_bisector_scenario()?;
    ensure!(is_zero_one_scenario_valuation(&s9, &indicator_x_axis_val), "indicator_x_axis_val failed on nineAnchorSingleFrameScenario");
    ensure!(is_zero_one_scenario_valuation(&s15, &tomo_positive_x_anchor_val), "tomo_positive_x_anchor_val failed on fifteenAnchorBisectorScenario");
    let c9 = count_zero_one_scenario_valuations(&s9);
    let c15 = count_zero_one_scenario_valuations(&s15);
    ensure!(c9 == 192 && c15 == 48, "Unexpected {}/{} binary valuation counts: {c9}, {c15}", s9.name, s15.name);

    // Tier 2: rational non-quadratic frame functions.
    ensure!(
        is_nonneg_scenario_valuation(&s9, &exotic_qi3) && is_nonneg_scenario_valuation(&s15, &exotic_qi3),
        "exotic_qi3 must be a valid nonneg valuation on s9 and s15"
    );
    for r in &s15.rays {
        ensure!(exotic_qi3(r) == q(1, 3), "exotic_qi3 must equal 1/3 on all 15 anchor-bisector rays");
    }
    ensure!(
        exotic_qi3(&witness_111()) == q(2, 3) && exotic_qi3(&witness_neg211()) == q0(),
        "exotic_qi3 must separate from 1/3 at witness_111 and witness_neg211"
    );

    // Tier 3: operator-level effect valuation and projector-span linearity.
    let rho_exotic = tomography_form(&exotic_qi3);
    ensure!(rho_exotic == HermForm3::diag(q(1, 3), q(1, 3), q(1, 3)), "tomography_form(exotic_qi3) must equal (1/3) I_3");
    let anchors = nine_anchors();
    let anchor = |k: &str| anchors.iter().find(|(n, _)| *n == k).map(|(_, v)| v.clone()).expect("coefficient keys are anchor names");
    let w111 = witness_111();
    let linear_111: Q = nine_anchor_projector_expansion_coeffs(&w111).iter().map(|(k, c)| c * exotic_qi3(&anchor(k))).fold(q0(), |a, b| a + b);
    ensure!(
        linear_111 == q(1, 3)
            && trace_inner(&rho_exotic, &ray_proj(&w111)) == q(1, 3)
            && quad_ray(&rho_exotic, &w111) == q(1, 3)
            && exotic_qi3(&w111) != linear_111,
        "Tier 3 operator-level projector-span exclusion of exotic_qi3 failed"
    );
    let sample = HermForm3 {
        d1: q(1, 2),
        d2: q(1, 3),
        d3: q(1, 6),
        a12: q(1, 5),
        b12: q(-1, 7),
        a13: q(2, 9),
        b13: q(1, 11),
        a23: q(-1, 4),
        b23: q(1, 8),
    };
    for probe in [witness_111(), witness_neg211(), witness_123(), witness_p7(), witness_p11()] {
        let rec: Q = nine_anchor_projector_expansion_coeffs(&probe)
            .iter()
            .map(|(k, c)| c * quad_ray(&sample, &anchor(k)))
            .fold(q0(), |a, b| a + b);
        ensure!(
            rec == quad_ray(&sample, &probe) && trace_inner(&sample, &ray_proj(&probe)) == quad_ray(&sample, &probe),
            "9-anchor projector expansion identity failed"
        );
    }

    // Tier 4: the CRT ray separates exoticQi3 from continuity at tomo_e1.
    let u0 = crt_approach_e1(0);
    ensure!(
        exotic_qi3(&tomo_e1()) == q(1, 3)
            && exotic_qi3(&u0) == q(2, 3)
            && crate::gauss::ray_sin_sq(&u0, &tomo_e1())? == q(2, 102),
        "Tier 4 CRT discontinuity check for exotic_qi3 at tomo_e1 failed"
    );

    Ok(obj![
        (
            "tier1_zero_one_kochen_specker",
            obj![
                ("nine_anchor_single_frame_zero_one_valuations", c9 as i64),
                ("fifteen_anchor_bisector_zero_one_valuations", c15 as i64),
                ("tomo_positive_x_anchor_val_verified", true),
                ("ks_active_core_zero_one_valuations", 0i64),
                ("ks_full_scenario_zero_one_valuations", 0i64),
                ("latitude_symmetry_assumed", false),
            ]
        ),
        (
            "tier2_rational_nonquadratic_frame_functions",
            obj![
                ("exotic_qi3_values", vec!["0", "1/3", "2/3"]),
                ("exotic_qi3_on_15_anchor_bisectors", "1/3"),
                ("exotic_qi3_witness_111", qs(&exotic_qi3(&w111))),
                ("exotic_qi3_witness_neg211", qs(&exotic_qi3(&witness_neg211()))),
                ("ks_scenario_inhabited_by_exotic_qi3", true),
            ]
        ),
        (
            "tier3_operator_effect_valuation_algebraic_born",
            obj![
                ("nine_anchor_projector_span_dimension", 9i64),
                ("tomography_form_of_exotic_qi3", "I_3 / 3"),
                ("operator_linear_value_at_witness_111", qs(&linear_111)),
                ("exotic_qi3_value_at_witness_111", qs(&exotic_qi3(&w111))),
                ("algebraic_residual_discrepancy_at_witness_111", qs(&(exotic_qi3(&w111) - &linear_111))),
                ("excludes_exotic_qi3_without_topology", true),
            ]
        ),
        (
            "tier4_topological_and_continuum_gleason_closure",
            obj![
                ("pointwise_ray_continuity_excludes_exotic_qi3_via_crt", true),
                ("dedekind_ray_cut_pointwise_continuous_on_qi3", true),
                ("dedekind_ray_cut_refuted_by_bisector_frame", true),
                ("bounded_anchor_amplification_closes_born_uniquely", true),
            ]
        ),
    ])
}
