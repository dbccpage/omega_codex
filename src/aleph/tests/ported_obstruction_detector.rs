//! Ported obstruction detector, active demand pressure, and Two Boxed Laws tests.
//!
//! `AuthorityEffect: None`.

use aleph::cochain_obstruction::{
    audit_layer_1_topological_chasm, audit_layer_2_circulation_flux,
    audit_layer_3_curvature_deficit, audit_layer_4_epistemic_fence,
    evaluate_two_boxed_laws_gate, CandidateLift, EpistemicContinuumFence, ObstructionState,
};
use aleph::AlephError;
use std::collections::BTreeSet;

#[test]
fn test_four_gate_factorization_identity() {
    let mut state = ObstructionState::new();
    state.wit.insert((0, 1));
    state.prot.insert((0, 1));
    let mut col0 = BTreeSet::new();
    col0.insert(0);
    col0.insert(1);
    state.obs = Some(vec![col0]);

    assert!(state.obst_p(0, 1));
    assert!(state.verify_four_gate_factorization(0, 1));

    let mut undeclared = state.clone();
    undeclared.obs = None;
    assert!(!undeclared.obst_p(0, 1));
    assert!(undeclared.verify_four_gate_factorization(0, 1));

    let mut separated = state.clone();
    let mut col_a = BTreeSet::new();
    col_a.insert(0);
    let mut col_b = BTreeSet::new();
    col_b.insert(1);
    separated.obs = Some(vec![col_a, col_b]);
    assert!(!separated.obst_p(0, 1));
    assert!(separated.verify_four_gate_factorization(0, 1));
}

#[test]
fn test_layer_1_topological_chasm_0d() {
    let mut state = ObstructionState::new();
    state.wit.insert((0, 1));
    state.prot.insert((0, 1));
    let mut col = BTreeSet::new();
    col.insert(0);
    col.insert(1);
    state.obs = Some(vec![col]);

    let is_chasm = audit_layer_1_topological_chasm(&state, 0, 1).expect("Audit should pass");
    assert!(is_chasm);

    let self_chasm = audit_layer_1_topological_chasm(&state, 0, 0).expect("Audit should pass");
    assert!(!self_chasm);
}

#[test]
fn test_layer_2_circulation_flux_and_potential_obstruction() {
    let circ = audit_layer_2_circulation_flux(1, 0, 0).expect("Circulation audit should succeed");
    assert_eq!(circ, 1);

    let coboundary_circ = audit_layer_2_circulation_flux(7, -5, -2).expect("Coboundary audit");
    assert_eq!(coboundary_circ, 0);
}

#[test]
fn test_layer_3_curvature_deficit_obstruction() {
    let is_curved = audit_layer_3_curvature_deficit(1, 4).expect("Curvature audit");
    assert!(is_curved);

    let is_flat = audit_layer_3_curvature_deficit(0, 1).expect("Curvature audit");
    assert!(!is_flat);

    assert!(matches!(
        audit_layer_3_curvature_deficit(1, 0),
        Err(AlephError::DivisionByZero(_))
    ));
}

#[test]
fn test_layer_4_epistemic_continuum_fences() {
    let res = audit_layer_4_epistemic_fence(false, false).expect("Discrete lattice is admitted");
    assert_eq!(res, EpistemicContinuumFence::DiscreteLatticeAdmitted);

    let err_smooth = audit_layer_4_epistemic_fence(true, false).unwrap_err();
    assert!(matches!(
        err_smooth,
        AlephError::DomainDefect { ref code, ref detail }
        if code == "ERR_EPISTEMIC_CONTINUUM_FENCE"
            && detail.contains("Epistemic Firewall: Discrete simplicial complex")
    ));

    let err_uncountable = audit_layer_4_epistemic_fence(false, true).unwrap_err();
    assert!(matches!(
        err_uncountable,
        AlephError::DomainDefect { ref code, ref detail }
        if code == "ERR_EPISTEMIC_CONTINUUM_FENCE"
            && detail.contains("Epistemic Firewall: Discrete rational lattice")
    ));
}

#[test]
fn test_two_boxed_laws_gate_zero_demand_refuses_lift() {
    let state = ObstructionState::new();
    let domain = vec![(0, 1), (1, 2), (2, 0)];

    let candidate = CandidateLift {
        from_stage: 1,
        to_stage: 2,
        targeted_obstructions: vec![(0, 1)],
        adjoined_structure_description: "Adjoin directed edge verb".to_string(),
        unforced_structure_flag: false,
        verified_retraction: true,
    };

    let err = evaluate_two_boxed_laws_gate(&state, &candidate, &domain).unwrap_err();
    assert!(matches!(
        err,
        AlephError::DomainDefect { ref code, ref detail }
        if code == "ERR_ZERO_OBSTRUCTION_DEMAND" && detail.contains("zero active obstruction pressure")
    ));
}

#[test]
fn test_two_boxed_laws_gate_unforced_structure_refusal() {
    let mut state = ObstructionState::new();
    state.wit.insert((0, 1));
    state.prot.insert((0, 1));
    let mut col = BTreeSet::new();
    col.insert(0);
    col.insert(1);
    state.obs = Some(vec![col]);
    let domain = vec![(0, 1)];

    let candidate_unforced = CandidateLift {
        from_stage: 1,
        to_stage: 2,
        targeted_obstructions: vec![(0, 1)],
        adjoined_structure_description: "Adjoin continuous metric tensor without obstruction forcing".to_string(),
        unforced_structure_flag: true,
        verified_retraction: true,
    };

    let err = evaluate_two_boxed_laws_gate(&state, &candidate_unforced, &domain).unwrap_err();
    assert!(matches!(
        err,
        AlephError::DomainDefect { ref code, ref detail }
        if code == "ERR_UNFORCED_STRUCTURE" && detail.contains("unforced structure")
    ));
}

#[test]
fn test_two_boxed_laws_gate_valid_forced_lift_passes() {
    let mut state = ObstructionState::new();
    state.wit.insert((0, 1));
    state.prot.insert((0, 1));
    let mut col = BTreeSet::new();
    col.insert(0);
    col.insert(1);
    state.obs = Some(vec![col]);
    let domain = vec![(0, 1)];

    let candidate_valid = CandidateLift {
        from_stage: 1,
        to_stage: 2,
        targeted_obstructions: vec![(0, 1)],
        adjoined_structure_description: "Adjoin directed relation bridge < to resolve 0D chasm".to_string(),
        unforced_structure_flag: false,
        verified_retraction: true,
    };

    let receipt = evaluate_two_boxed_laws_gate(&state, &candidate_valid, &domain)
        .expect("Valid forced lift must pass gate");
    assert_eq!(receipt.status, "PASS");
    assert_eq!(receipt.active_demand_pressure, 1);
    assert_eq!(receipt.resolved_obstructions, 1);
    assert!(receipt.retraction_verified);
}
