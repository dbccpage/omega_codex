//! Negative controls ported from the Python test suites: each guard refuses what it should.

use tfqm_gleason_checks::development::*;
use tfqm_gleason_checks::exact::{q, q0, q1, qi};
use tfqm_gleason_checks::gauss::{is_frame, GVec, GaussRat};
use tfqm_gleason_checks::json::Json;
use tfqm_gleason_checks::ks_no_colouring::extract_and_verify_ks_no_colouring;
use tfqm_gleason_checks::lean_source::{check_declarations_and_hygiene, strip_lean_comments, RequiredDecls};
use tfqm_gleason_checks::rays::*;
use tfqm_gleason_checks::receipt::find_repo_root;

fn r(a: i64, b: i64, c: i64) -> [tfqm_gleason_checks::exact::Q; 3] {
    [qi(a), qi(b), qi(c)]
}

fn g(a: i64, b: i64) -> GaussRat {
    GaussRat::of(a, b)
}

#[test]
fn is_frame_rejects_non_orthogonal_or_zero() {
    assert!(!is_frame(&tomo_e1(), &tomo_e12(), &tomo_e3()));
    assert!(!is_frame(&GVec::ints(0, 0, 0), &tomo_e2(), &tomo_e3()));
}

#[test]
fn ks_certificate_counts() {
    let root = find_repo_root(std::path::Path::new(env!("CARGO_MANIFEST_DIR"))).unwrap();
    let ks = extract_and_verify_ks_no_colouring(&root).unwrap();
    let int = |k: &str| ks.get(k).cloned();
    for (k, v) in [
        ("box_rays_count", 49),
        ("pair_completion_frames_count", 82),
        ("pair_completions_outside_box_count", 54),
        ("internal_triple_frames_count", 26),
        ("total_frame_declarations", 108),
        ("distinct_ordered_frames", 103),
        ("distinct_unordered_frames", 98),
        ("distinct_canonical_w_ordered_frames", 96),
        ("distinct_sign_normalized_unordered_frames", 86),
        ("distinct_canonical_projective_frames", 76),
        ("distinct_raw_vectors", 121),
        ("distinct_canonical_projective_rays", 99),
    ] {
        assert_eq!(int(k), Some(Json::Int(v)), "{k}");
    }
    let core = ks.get("active_unsat_core").unwrap();
    for (k, v) in [
        ("active_pair_frames_count", 40),
        ("active_triple_frames_count", 22),
        ("active_nonneg_rays_count", 35),
        ("active_total_frame_declarations", 62),
        ("active_distinct_ordered_frames", 59),
        ("active_distinct_unordered_frames", 56),
        ("active_distinct_raw_vectors", 71),
        ("active_distinct_canonical_rays", 61),
        ("branches_verified", 6),
        ("zero_one_valuations_count", 0),
    ] {
        assert_eq!(core.get(k), Some(&Json::Int(v)), "{k}");
    }
    let full = ks.get("full_ks_scenario").unwrap();
    assert_eq!(full.get("rays_count"), Some(&Json::Int(121)));
    assert_eq!(full.get("frames_count"), Some(&Json::Int(103)));
    assert_eq!(full.get("latitude_symmetry_assumed"), Some(&Json::Bool(false)));
}

#[test]
fn zero_matrix_and_non_orthonormal_bases_are_refused() {
    let z = vec![vec![GaussRat::zero(); 3]; 3];
    assert!(factorized_state_matrix(&z).is_err());
    assert!(!is_orthonormal_basis(&[vec![g(1, 0), g(0, 0)], vec![g(1, 0), g(1, 0)]]));
    let std4: Vec<V> = (0..4).map(|i| (0..4).map(|j| if i == j { g(1, 0) } else { GaussRat::zero() }).collect()).collect();
    assert!(is_orthonormal_basis(&std4));
    let re = |a: i64, b: i64| GaussRat::new(q(a, b), q0());
    let u0 = vec![re(3, 5), re(4, 5), GaussRat::zero(), GaussRat::zero()];
    let u1 = vec![re(4, 5), re(-3, 5), GaussRat::zero(), GaussRat::zero()];
    assert!(!is_orthonormal_basis(&replace_basis_3d(&std4, [0, 0, 2], [&u0, &u1, &std4[2]])));
    assert!(!is_orthonormal_basis(&replace_basis_3d(&std4, [0, 1, 2], [&std4[0], &u0, &std4[2]])));
}

#[test]
fn tfq_1059_edge_cases() {
    assert!(std_quad(&q(1, 2), &q(1, 3), &q(1, 6), &r(0, 0, 0)).is_err());
    assert!(equator_min_witness(&r(3, 0, 0)).is_err());
    let p = [q(3, 5), q(4, 5), q0()];
    let qv = [q(-4, 5), q(3, 5), q0()];
    let rr = r(0, 0, 1);
    assert!(perp_min_witness(&p, &qv, &rr, &[q(6, 5), q(8, 5), q0()]).is_err());
    // Deflating by more than the minimum breaks nonnegativity at the minimizer.
    assert!(std_quad(&q(1, 2), &q(1, 3), &q(1, 6), &r(0, 0, 1)).unwrap() - q(1, 4) < q0());
    // The isotropic state deflates to zero.
    for v in [r(1, 0, 0), r(0, 1, 0), r(0, 0, 1), r(2, -3, 5)] {
        assert_eq!(std_quad(&q(1, 3), &q(1, 3), &q(1, 3), &v).unwrap() - q(1, 3), q0());
    }
    assert!(!triaxial_eigenvalues_ordered(&q(3, 4), &q(1, 2), &q(-1, 4), &q1()));
    assert!(!triaxial_eigenvalues_ordered(&q(1, 3), &q(1, 2), &q(1, 6), &q1()));
    assert!(!triaxial_eigenvalues_ordered(&q(1, 2), &q(1, 6), &q(1, 3), &q1()));
    assert!(!triaxial_eigenvalues_ordered(&q(1, 2), &q(1, 3), &q(1, 6), &qi(2)));
    assert!(!std_quad_eigenvalue_bounds(&q(3, 4), &q(1, 2), &q(-1, 4), &q1(), &r(1, 1, 1)).unwrap());
    assert!(std_quad_eigenvalue_bounds(&q(1, 2), &q(1, 3), &q(1, 6), &q1(), &r(0, 0, 0)).is_err());
    let e = |i: usize| -> V { (0..3).map(|k| if k == i { g(1, 0) } else { GaussRat::zero() }).collect() };
    let bad = vec![g(1, 0), GaussRat::zero(), g(1, 0)];
    assert!(complex_triaxial_state_matrix(&e(0), &e(1), &bad, &q(1, 2), &q(1, 3), &q(1, 6)).is_err());
    let unit_non_orth = vec![GaussRat::new(q(3, 5), q0()), GaussRat::new(q0(), q(4, 5)), GaussRat::zero()];
    assert!(complex_triaxial_state_matrix(&e(0), &unit_non_orth, &e(2), &q(1, 2), &q(1, 3), &q(1, 6)).is_err());
}

fn hygiene(text: &str, name: &'static str, axioms: &[&str]) -> bool {
    let names = [name];
    let ns = |n: &str| tfq1059_namespace(n);
    check_declarations_and_hygiene(text, &RequiredDecls { names: &names, namespace_of: &ns, print_axioms: axioms }).is_ok()
}

#[test]
fn lean_hygiene_refuses_bad_sources() {
    let ok = "namespace GleasonReal\ntheorem nonempty_image_sphere3 : True := trivial\nend GleasonReal\n";
    assert!(hygiene(ok, "nonempty_image_sphere3", &[]));
    assert!(!hygiene("-- theorem nonempty_image_sphere3 : True := trivial\n", "nonempty_image_sphere3", &[]));
    assert!(!hygiene("namespace GleasonReal\nprivate theorem nonempty_image_sphere3 : True := trivial\nend GleasonReal\n", "nonempty_image_sphere3", &[]));
    assert!(!hygiene("namespace GleasonComplex\ntheorem nonempty_image_sphere3 : True := trivial\nend GleasonComplex\n", "nonempty_image_sphere3", &[]));
    assert!(!hygiene(
        "namespace GleasonComplex\ntheorem nonempty_image_sphereC : True := trivial\nend GleasonComplex\n",
        "nonempty_image_sphereC",
        &["GleasonComplex.nonempty_image_sphereC"]
    ));
    assert!(!hygiene("theorem nonempty_image_sphere3 : True := by sorry\n", "nonempty_image_sphere3", &[]));
    assert!(strip_lean_comments("/- unclosed block comment").is_err());
}

#[test]
fn the_committed_lean_module_passes_the_tfq_1059_text_check() {
    let root = find_repo_root(std::path::Path::new(env!("CARGO_MANIFEST_DIR"))).unwrap();
    let text = std::fs::read_to_string(codex_check_common::recorded_lean_path(&root, LEAN_MODULE)).unwrap();
    assert!(check_tfq1059_lean_text(&text).is_ok());
    assert!(check_tfq1059_lean_text(&text.replace("deflateIsoC", "deflateIsoX")).is_err());
}

#[test]
fn is_frame_checks_all_three_orthogonalities() {
    assert!(is_frame(&tomo_e1(), &tomo_e2(), &tomo_e3()));
    assert!(!is_frame(&tomo_e1(), &tomo_e2(), &GVec::ints(0, 1, 1)));
}

#[test]
fn herm_quad_form_refuses_a_non_hermitian_matrix() {
    let z = g(0, 0);
    let m = vec![vec![z.clone(), g(1, 0)], vec![z.clone(), z]];
    assert!(herm_quad_form(&m, &[g(1, 0), g(0, 1)]).is_err());
}

#[test]
fn stage_10_text_check_needs_each_theorem_statement() {
    use tfqm_gleason_checks::spine::{check_stage10_lean_text, STAGE10_DECLS};
    let prints: String = STAGE10_DECLS
        .iter()
        .map(|d| format!("#print axioms BornFinite.ContinuumDerivationSpine.{d}\n"))
        .collect();
    let full: String = STAGE10_DECLS.iter().map(|d| format!("theorem {d} : True := trivial\n")).collect::<String>() + &prints;
    assert!(check_stage10_lean_text(&full).is_ok());
    assert!(check_stage10_lean_text(&prints).is_err());
}

#[test]
fn sqrt_step_bound_is_strict_at_equality() {
    use tfqm_gleason_checks::tfq_1057_s10::min_k_sqrt;
    assert_eq!(min_k_sqrt(&qi(4), &q1()).unwrap(), 1);
    assert_eq!(min_k_sqrt(&qi(16), &q1()).unwrap(), 2);
    assert_eq!(min_k_sqrt(&qi(17), &q1()).unwrap(), 3);
}

#[test]
fn collar_blindness_catches_a_ray_close_to_an_anchor() {
    use tfqm_gleason_checks::tfq_1057_s9::collar_blindness;
    let anchors = [tomo_e1()];
    assert!(collar_blindness(&[tomo_e1(), tomo_e2()], &anchors, &q(1, 10)).is_ok());
    assert!(collar_blindness(&[GVec::ints(10, 1, 0)], &anchors, &q(1, 10)).is_err());
}

#[test]
fn conjugate_and_coefficient_norm() {
    use tfqm_gleason_checks::herm_form::HermForm3;
    assert_eq!(g(2, 3).conj(), g(2, -3));
    let mut h = HermForm3::diag(qi(1), qi(-2), q0());
    h.a12 = qi(3);
    h.b23 = q(-1, 2);
    assert_eq!(h.coeff_norm(), qi(10));
}
