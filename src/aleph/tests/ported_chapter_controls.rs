//! Ported Chapter 1-8 controls, regression controls, and physics claim regressions.
//!
//! `AuthorityEffect: None`.

use aleph::chapter_controls::{
    apply_delta, apply_item, base_card, bypass_models, can_agent_win,
    check_auth_incompleteness_and_agent_boundary, check_capacity_and_backlog,
    check_decision_memory_census_from_json, check_endogenous_and_mirror,
    check_finite_fiber_factorization, check_grok_l6_map_invalidation,
    check_horizon_and_disturbance, check_monodromy_and_gluing,
    check_non_transitive_quotient_obstruction, check_open_terms_and_triad,
    check_sense_three_way_separation, check_signed_bell_and_five_14_5, check_u1_r2l_minimality,
    check_wdp_interface_controls, countdown_profile, delta_bd, delta_bl, delta_marked_alpha,
    discrete_random_walk_return_prob, extract_countdown, find_quotient_maps, near_cm,
    overlap_dirac_index, parse_angle_bracket_four_states, r2l_regime, reach_steps,
    reachable_states, run_inspect_bounded, separable, twist_trans,
    validate_finite_history_inputs, AngleBracketState, ReachState, RegimeItem, CARRIER_CARD,
};
use aleph::exact_rational::ExactRational;
use aleph::AlephError;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

#[test]
fn test_angle_bracket_four_states_separate() {
    let states: BTreeSet<AngleBracketState> = [
        parse_angle_bracket_four_states(None).unwrap(),
        parse_angle_bracket_four_states(Some("")).unwrap(),
        parse_angle_bracket_four_states(Some("<>")).unwrap(),
        parse_angle_bracket_four_states(Some("<a,b>")).unwrap(),
    ]
    .into_iter()
    .collect();
    assert_eq!(states.len(), 4);
    assert_eq!(
        parse_angle_bracket_four_states(Some("<>")).unwrap(),
        AngleBracketState::LiteralMark
    );
    assert_eq!(
        parse_angle_bracket_four_states(Some("<a,b>")).unwrap(),
        AngleBracketState::CarrierOccurrence(vec![0, 1])
    );

    for malformed in ["word", "<a,>", "<,>", "< >"] {
        assert!(matches!(
            parse_angle_bracket_four_states(Some(malformed)),
            Err(AlephError::MalformedInput(_))
        ));
    }
}

#[test]
fn test_non_transitive_quotients_blocked_and_mutation_restores() {
    let res = check_non_transitive_quotient_obstruction();
    assert_eq!(res.total_maps, 27);
    assert!(res.g3_valid_maps.is_empty());
    assert!(res.near_cm_valid_maps.is_empty());
    assert!(res.near_cm_witness_01);
    assert!(res.near_cm_witness_12);
    assert!(!res.near_cm_witness_02);
    assert_eq!(res.eq_valid_count, 6);
    assert_eq!(res.const_valid_count, 3);

    let mutated = find_quotient_maps(3, |x, y| near_cm(x, y, [10, 11, 12], 2));
    assert_eq!(mutated.len(), 3);
}

#[test]
fn test_grok_l6_map_invalidation_exact_six_of_twenty_seven() {
    let res = check_grok_l6_map_invalidation([0, 2, 1], (1, 2));
    assert_eq!(res.total_maps, 27);
    assert!(!res.coarse_001_passes);
    assert_eq!(res.survivor_count, 6);
    assert!(res.all_survivors_bijective);

    let mutated = check_grok_l6_map_invalidation([0, 1, 2], (1, 2));
    assert!(mutated.survivor_count > 6);
    assert!(!mutated.all_survivors_bijective);
}

#[test]
fn test_decision_memory_real_census_and_sensitivity() {
    let dm_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../atlas/ANA-000-ALEPH/docs/gen/decision_memory");
    let rec_json = std::fs::read_to_string(dm_dir.join("receipt.json")).expect("read receipt.json");
    let rev_json =
        std::fs::read_to_string(dm_dir.join("reference_review.json")).expect("read review.json");

    let res = check_decision_memory_census_from_json(
        &rec_json,
        &rev_json,
        &["APPLIED", "ACK_MISSING"],
    )
    .unwrap();
    assert_eq!(res.total_histories, 16);
    assert_eq!(res.verified_count, 13);
    assert_eq!(res.verified_write_count, 4);
    assert_eq!(res.verified_nonwrite_count, 9);
    assert_eq!(res.disagreeing_verified_pairs_count, 36);
    assert_eq!(
        res.verified_write_names,
        vec!["concern_only", "current", "liv_reendorses", "missing_ack"]
    );

    let sens =
        check_decision_memory_census_from_json(&rec_json, &rev_json, &["APPLIED"]).unwrap();
    assert_eq!(sens.verified_write_count, 3);
    assert_eq!(sens.verified_nonwrite_count, 10);
    assert_eq!(sens.disagreeing_verified_pairs_count, 30);

    let mut mutated_rev: Value = serde_json::from_str(&rev_json).unwrap();
    mutated_rev["new_histories"]["wrong_reference"]["finding"] = Value::String("Rejected".into());
    let mutated_res = check_decision_memory_census_from_json(
        &rec_json,
        &mutated_rev.to_string(),
        &["APPLIED", "ACK_MISSING"],
    )
    .unwrap();
    assert_eq!(mutated_res.verified_count, 12);
    assert_eq!(mutated_res.disagreeing_verified_pairs_count, 32);
}

#[test]
fn test_finite_fiber_factorization_and_collision() {
    let res = check_finite_fiber_factorization().unwrap();
    assert!(!res.first_lost_factors);
    assert!(res.doubled_descends_factors);
    assert_eq!(
        res.doubled_factor_map,
        BTreeMap::from([(0, 0), (1, 2), (2, 4)])
    );
}

#[test]
fn test_u1_r2l_minimality_and_mutation_controls() {
    let res = check_u1_r2l_minimality();
    assert!(!res.cost0_valid);
    assert_eq!(res.cost1_valid_count, 0);
    assert!(res.cost2_arity_le1_matches_marked_alternatives);
    assert!(res.delta_bl_valid);
    assert!(res.delta_bd_valid);
    assert!(res.cost2_arity2_valid_count >= 2);
    assert!(res.reversed_order_returns_none);
    assert_eq!(res.erased_separable, Some(false));
    assert!(res.exchange_valid);
    assert_eq!(res.exchange_cost, (3, 2));
    assert_eq!(res.marked_alpha_insts_len, 1);

    let r2l = r2l_regime();
    let unary = apply_delta(&r2l, &delta_marked_alpha()).unwrap();
    assert_eq!(
        apply_item(&unary, &RegimeItem::NewInst(0, vec![0])),
        Some(unary.clone())
    );
    let both = apply_item(&unary, &RegimeItem::NewInst(0, vec![1])).unwrap();
    assert!(!separable(&both, 0, 1));
    for invalid in [
        RegimeItem::NewInst(-1, vec![0]),
        RegimeItem::NewInst(0, vec![-1]),
        RegimeItem::NewRuleAll(-1),
    ] {
        assert!(apply_item(&unary, &invalid).is_none());
    }
    let ruled = apply_item(&unary, &RegimeItem::NewRuleAll(0)).unwrap();
    assert_eq!(
        apply_item(&ruled, &RegimeItem::NewRuleAll(0)),
        Some(ruled.clone())
    );

    let diagonal = apply_delta(&r2l, &delta_bd()).unwrap();
    assert_eq!(diagonal.insts, vec![(0, vec![0, 0])]);
    assert!(separable(&diagonal, 0, 1));

    let mut full_delta = delta_bl();
    full_delta.extend([
        RegimeItem::NewInst(0, vec![0, 0]),
        RegimeItem::NewInst(0, vec![1, 0]),
        RegimeItem::NewInst(0, vec![1, 1]),
    ]);
    let full = apply_delta(&r2l, &full_delta).unwrap();
    assert!(!separable(&full, 0, 1));

    assert!(apply_delta(
        &r2l,
        &[RegimeItem::NewForm(0), RegimeItem::NewInst(0, vec![])]
    )
    .is_none());
}

#[test]
fn test_bypass_contact_defeats_and_single_bit_sensitivity() {
    let models = bypass_models();
    assert!(models["live_wired"].warrants_answered());
    for defeat in ["tapped", "cue_stroke", "replay", "disjoint"] {
        assert!(!models[defeat].warrants_answered());
        assert!(models[defeat].warrants_orbit());
    }

    let live = models["live_wired"];
    let mut m = live;
    m.named_peer = false;
    assert!(!m.warrants_answered() && m.warrants_orbit());
    let mut m = live;
    m.current_sample = false;
    assert!(!m.warrants_answered() && m.warrants_orbit());
    let mut m = live;
    m.released_by_choice = false;
    assert!(!m.warrants_answered() && m.warrants_orbit());
    let mut m = live;
    m.selected_present = false;
    assert!(!m.warrants_answered() && m.warrants_orbit());
    let mut m = live;
    m.covered = false;
    assert!(!m.warrants_answered());
    let mut m = live;
    m.bypass_loaded = true;
    assert!(!m.warrants_answered());
    m.bypass_reported = true;
    assert!(m.warrants_answered());

    let term_failures: Vec<&str> = models
        .iter()
        .filter(|(_, h)| !h.bypass_terms())
        .map(|(&k, _)| k)
        .collect();
    assert_eq!(term_failures, vec!["replay"]);
}

#[test]
fn test_sense_three_way_separation_and_table_b_refutations() {
    let res = check_sense_three_way_separation(200);
    assert_eq!(
        res.unconstrained_nondescent_roundtrip,
        ("accepted", ("ground", 0))
    );
    assert_eq!(
        res.repaired_nondescent_roundtrip,
        ("accepted", ("non_descent", 0))
    );
    assert_eq!(res.transport_extension_count, 4);
    assert!(res.f26_to_f2_collision_at_0_2);
    assert!(res.sn_pi0_0_ne_1);
    assert!(res.stage0_base_card_matches.is_empty());
    assert!(res.stage2_base_card_matches.is_empty());
    assert_eq!(CARRIER_CARD[5], base_card(1));
}

#[test]
fn test_capacity_pigeonhole_and_frugal_backlog() {
    let res = check_capacity_and_backlog(8);
    assert_eq!(res.inj_3_to_2, 0);
    assert_eq!(res.inj_4_to_3, 0);
    assert_eq!(res.inj_2_to_2, 2);
    assert!(res.backlog_all_positive);
    assert!(res.deltas_match_2n_minus_1);
    assert_eq!(res.backlog_0_to_8[0], 1);
}

#[test]
fn test_horizon_separation_and_one_copy_disturbance_sensitivity() {
    let res = check_horizon_and_disturbance();
    for &(t, res_t, res_tp1) in &res.horizon_results {
        assert!(!res_t, "horizon T={t} should not resolve at depth T");
        assert!(res_tp1, "horizon T={t} must resolve at depth T+1");
    }
    assert_eq!(res.depth2_tree_count, 128);
    assert_eq!(res.xor_solvers_disturb_count, 0);
    assert!(res.xor_solvers_nondisturb_count > 0);
    assert_eq!(res.distinct_pairs_separated_by_1_action, 6);
}

#[test]
fn test_endogenous_self_improvement_and_mirror_transversality() {
    let res = check_endogenous_and_mirror().unwrap();
    assert!(!res.no_build_separates_a);
    assert!(res.build_recover_a_all8);
    assert!(!res.any_seq_separates_b_without_inspect_b);
    assert!(res.with_inspect_b_recovers_all8);
    assert_eq!(res.echo_image_count, 2);
    assert_eq!(res.transverse_image_count, 4);
}

#[test]
fn test_monodromy_chromaticity_and_cochain_exactness() {
    let res = check_monodromy_and_gluing().unwrap();
    assert!(res.twisted_global_sections.is_empty());
    assert_eq!(
        res.flat_global_sections,
        vec![(false, false, false), (true, true, true)]
    );
    assert_eq!(res.valid_two_tag_count, 0);
    assert!(res.three_tag_valid);
    assert!(res.z2_coboundaries_eq_even);
    assert_eq!(res.z2_coboundary_count, 4);
    assert_eq!(res.path_tree_residual, ExactRational::ZERO);
    assert_eq!(res.min_l1_222_over_z, ExactRational::from_i64(6));

    let mut untwisted_count = 0usize;
    for c0 in [false, true] {
        for c1 in [false, true] {
            for c2 in [false, true] {
                if twist_trans(0, 1, c0) == Some(c1) && twist_trans(1, 2, c1) == Some(c2) {
                    untwisted_count += 1;
                }
            }
        }
    }
    assert_eq!(untwisted_count, 2);
}

#[test]
fn test_signed_bell_negative_mass_and_five_14_5_separation() {
    let res = check_signed_bell_and_five_14_5().unwrap();
    assert!(res.all_chsh_pm_two);
    assert_eq!(res.signed_total_w, 16);
    assert_eq!(res.signed_neg_mass_n, 8);
    assert!(res.two_n_ge_w);
    assert_eq!(res.weighted_corrs, [16, 16, 16, -16]);
    assert!(res.four_tuples_distinct);
    assert!(res.all_four_scores_14_5);
    assert_eq!(res.q2_cells_count, 16);
    assert!(res.q2_cells_all_positive);
    assert!(res.ineq_14_gt_10);
    assert!(res.ineq_196_lt_200);

    let bad = ExactRational::try_new(6, 5).unwrap();
    let quarter = ExactRational::try_new(1, 4).unwrap();
    let has_neg = [-1i64, 1]
        .iter()
        .any(|&x| {
            [-1i64, 1].iter().any(|&y| {
                let c = ExactRational::ONE
                    .checked_add(ExactRational::from_i64(x * y).checked_mul(bad).unwrap())
                    .unwrap()
                    .checked_mul(quarter)
                    .unwrap();
                c < ExactRational::ZERO
            })
        });
    assert!(has_neg);
}

#[test]
fn test_auth_incompleteness_exact_agent_grid_and_replay_defeat() {
    let res = check_auth_incompleteness_and_agent_boundary();
    assert!(!res.self_adequate);
    assert!(res.complete_adequate);
    assert!(res.exact_grid_matches);
    assert_eq!(res.replay_wins_count, 0);

    assert!(!can_agent_win(2, true, 2, 1, None));
    assert!(!can_agent_win(3, false, 2, 1, None));
    assert!(!can_agent_win(3, true, 1, 1, None));
    assert!(!can_agent_win(3, true, 2, 0, None));
}

#[test]
fn test_open_terms_exhaustion_threshold_and_capability_triad() {
    let res = check_open_terms_and_triad();
    assert_eq!(res.silent_cert, Some(true));
    assert_eq!(res.live_in_range, vec![Some(false), Some(false), Some(false)]);
    assert!(res.out_of_range_hidden_mimics_silent);
    assert!(res.steer_ok);
    assert_eq!(res.coupled_solution_count, 0);
    assert_eq!(
        res.inert_solutions,
        BTreeMap::from([(false, vec![false]), (true, vec![true])])
    );
    assert_eq!(run_inspect_bounded(4, Some(3), true), Some(false));
}

#[test]
fn test_wdp_interface_gen_wdp_73_tfq0581_and_tfq0555() {
    let res = check_wdp_interface_controls();
    assert_eq!(res.gen_wdp_73_count, 29_771);
    assert_eq!(res.tfq0581_far_left, "decide0");
    assert_eq!(res.tfq0581_sep_gap, "abstainNoRule");
    assert_eq!(res.tfq0581_far_right, "decide1");
    assert_eq!(res.tfq0581_overlap_mid, "abstainNoRule");
    assert!(res.tfq0555_diag_zeros);
    assert!(res.tfq0555_skew);
    assert!(res.tfq0555_raising_ok);
    assert_eq!(res.tfq0555_broken_loop, 1);
    assert_eq!(res.frontier_count, 13);
}

#[test]
fn test_regression_controls_countdown_maximal_reachability_and_budget() {
    for m in 2..9 {
        let (x, y) = (m - 2, m - 1);
        assert_eq!(extract_countdown(x, y, m - 1), Some(m - 1));
        assert_eq!(extract_countdown(x, y, m - 2), None);
        assert_eq!(countdown_profile(x, m - 1), None);
        assert_eq!(
            countdown_profile(y, m - 1),
            Some((true, ExactRational::try_new((m - 1) as i64, 3).unwrap()))
        );
    }
    assert_eq!(extract_countdown(0, 0, 5), None);

    // Exhaustive maximal separating equivalences on 3 elements (all 2^9 relations)
    let mut cells = Vec::with_capacity(9);
    for i in 0..3 {
        for j in 0..3 {
            cells.push((i, j));
        }
    }
    let mut admissible: Vec<BTreeSet<(usize, usize)>> = Vec::new();
    for mask in 0..(1u32 << 9) {
        let mut rel = BTreeSet::new();
        for (k, &c) in cells.iter().enumerate() {
            if ((mask >> k) & 1) == 1 {
                rel.insert(c);
            }
        }
        let refl = (0..3).all(|i| rel.contains(&(i, i)));
        let symm = rel.iter().all(|&(i, j)| rel.contains(&(j, i)));
        let trans = rel.iter().all(|&(i, j)| {
            rel.iter()
                .filter(|&&(j2, _)| j == j2)
                .all(|&(_, k)| rel.contains(&(i, k)))
        });
        if refl && symm && trans && !rel.contains(&(0, 1)) {
            admissible.push(rel);
        }
    }
    let maximal: Vec<&BTreeSet<(usize, usize)>> = admissible
        .iter()
        .filter(|r| !admissible.iter().any(|s| *r != s && r.is_subset(s)))
        .collect();
    assert_eq!(maximal.len(), 2);
    assert!(!maximal[0].is_subset(maximal[1]) && !maximal[1].is_subset(maximal[0]));

    // Reachability collapse and refusal
    let obstructed = ReachState {
        n: 2,
        atoms: vec![(0, 1)],
    };
    let unr = reachable_states(obstructed.clone(), false, 3, 3);
    assert!(unr.contains(&ReachState { n: 1, atoms: vec![] }));
    assert!(unr.contains(&ReachState {
        n: 1,
        atoms: vec![(0, 0)]
    }));
    assert!(unr.iter().all(|s| s.n >= 1));

    let ref_set = reachable_states(obstructed, true, 3, 3);
    assert!(!ref_set.contains(&ReachState { n: 1, atoms: vec![] }));
    assert!(ref_set.iter().all(|s| !s.atoms.is_empty()));
    assert!(ref_set
        .iter()
        .all(|s| s.atoms.iter().all(|&(x, y)| x != y)));

    // Persistence clause fixtures
    let g = ReachState {
        n: 4,
        atoms: vec![(0, 1), (2, 3), (2, 3)],
    };
    let h = ReachState {
        n: 4,
        atoms: vec![(2, 3), (2, 3)],
    };
    assert!(reach_steps(&g, false, 4, 4).contains(&h));
    assert!(!reach_steps(&g, true, 4, 4).contains(&h));
}

#[test]
fn test_physics_claim_regressions_controls() {
    let z = ExactRational::ZERO;
    let one = ExactRational::ONE;
    let neg_one = ExactRational::from_i64(-1);
    let two = ExactRational::from_i64(2);

    let d = vec![vec![z, z], vec![z, two]];
    let gamma = vec![vec![one, z], vec![z, neg_one]];
    assert_eq!(overlap_dirac_index(&d, &gamma).unwrap(), (one, 1, 0));

    let isolated = discrete_random_walk_return_prob(1, &[vec![]], 4).unwrap();
    assert_eq!(isolated, vec![one; 5]);

    let mut adj = vec![vec![]; 42];
    adj[0] = vec![1];
    adj[1] = vec![0];
    let p_orig = discrete_random_walk_return_prob(42, &adj, 3).unwrap();
    let order: Vec<usize> = (0..42).rev().collect();
    let mut inv = vec![0usize; 42];
    for (new_idx, &old_idx) in order.iter().enumerate() {
        inv[old_idx] = new_idx;
    }
    let relabeled: Vec<Vec<usize>> = order
        .iter()
        .map(|&u| adj[u].iter().map(|&v| inv[v]).collect())
        .collect();
    let p_relab = discrete_random_walk_return_prob(42, &relabeled, 3).unwrap();
    assert_eq!(p_orig, p_relab);

    let p_conn = discrete_random_walk_return_prob(3, &[vec![1], vec![0, 2], vec![1]], 5).unwrap();
    let p_iso = discrete_random_walk_return_prob(3, &[vec![], vec![], vec![]], 5).unwrap();
    assert_ne!(p_conn, p_iso);

    assert!(validate_finite_history_inputs(&[], 0, None).is_err());
    assert!(validate_finite_history_inputs(&[vec![1.0]], 2, Some(&[0.0, 1.0])).is_err());
    assert!(validate_finite_history_inputs(&[vec![f64::NAN]], 2, None).is_err());
}
