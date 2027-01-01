//! Driver A in Rust: contracts A1-A5 as typed refusals. AuthorityEffect: None.
use alpha_engine::branch::{
    census_ok, check_kind_and_grade, explore, ExploreAll, ExploreRefusal, ExploreSubset,
    SearchPolicy, Selection,
};
use alpha_engine::candidates::{Bounds, Measure};
use alpha_engine::engine::{genesis_f_node, genesis_l_node, Node};
use alpha_engine::grades::Grade;

const BOUNDS: Bounds = Bounds { max_arity: 2 };

struct Fixed(Vec<Selection>);
impl SearchPolicy for Fixed {
    fn policy_id(&self) -> &str {
        "probe"
    }
    fn select(&self, _branched: &Node) -> Vec<Selection> {
        self.0.clone()
    }
}
fn pick(class_index: usize, why: &str) -> Fixed {
    Fixed(vec![Selection {
        class_index,
        justification: why.into(),
    }])
}

#[test]
fn driver_a_explore_all_on_reading_l_expands_both_classes() {
    let res = explore(&genesis_l_node(), &ExploreAll, Measure::Mu1, BOUNDS, "L").unwrap();
    assert_eq!(res.record.tie_set.len(), 2);
    assert_eq!(res.record.selected.len(), 2);
    assert_eq!(res.expanded.len(), 2);
    assert_eq!(res.prunes.len(), 0);
    assert_eq!(res.open.len(), 0);
    assert!(res.expanded.iter().all(|(_, n)| n.certified()));
    assert_eq!(res.record.kind, "chosen");
    assert_eq!(res.record.grade, Grade::Representation);
    assert_eq!(res.record.policy_id, "explore_all");
}

#[test]
fn driver_a_explore_subset_on_reading_f_leaves_the_rest_open() {
    let policy = ExploreSubset { indices: vec![0] };
    let res = explore(&genesis_f_node(), &policy, Measure::Mu1, BOUNDS, "F").unwrap();
    assert_eq!(res.record.tie_set.len(), 2);
    assert_eq!(res.record.selected.len(), 1);
    assert_eq!(res.open.len(), 1);
}

#[test]
fn driver_a_refuses_a2_selection_outside_the_tie_set() {
    let err = explore(
        &genesis_l_node(),
        &pick(101, "fabricated branch"),
        Measure::Mu1,
        BOUNDS,
        "L",
    )
    .unwrap_err();
    assert_eq!(
        err,
        ExploreRefusal::A2SelectionOutsideTieSet {
            class_index: 101,
            tie_size: 2
        }
    );
}

#[test]
fn driver_a_refuses_a3_blank_justification() {
    let err = explore(&genesis_l_node(), &pick(0, "  "), Measure::Mu1, BOUNDS, "L").unwrap_err();
    assert_eq!(err, ExploreRefusal::A3BlankJustification { class_index: 0 });
}

#[test]
fn driver_a_refuses_a3_guarded_word_without_scope() {
    let err = explore(
        &genesis_l_node(),
        &pick(0, "this branch is forced"),
        Measure::Mu1,
        BOUNDS,
        "L",
    )
    .unwrap_err();
    assert_eq!(
        err,
        ExploreRefusal::A3GuardedWord {
            word: "forced".into()
        }
    );
}

#[test]
fn driver_a_refuses_a3_non_ascii_justification() {
    let err = explore(
        &genesis_l_node(),
        &pick(0, "f\u{043e}rced"),
        Measure::Mu1,
        BOUNDS,
        "L",
    )
    .unwrap_err();
    assert_eq!(err, ExploreRefusal::A3NonAsciiJustification);
}

#[test]
fn driver_a_refuses_a3_grade_inflation() {
    assert_eq!(
        check_kind_and_grade("chosen", Grade::Derivation, "chosen", ""),
        Err(ExploreRefusal::A3GradeAboveRepresentation {
            grade: Grade::Derivation
        })
    );
}

#[test]
fn driver_a_refuses_a5_silent_prune() {
    assert_eq!(
        census_ok(1, 0, 0, 2),
        Err(ExploreRefusal::A5CensusMismatch {
            explored: 1,
            pruned: 0,
            open: 0,
            tie_size: 2
        })
    );
    assert_eq!(census_ok(2, 0, 0, 2), Ok(()));
}

#[test]
fn driver_a_keys_match_live_python() {
    let l = explore(&genesis_l_node(), &ExploreAll, Measure::Mu1, BOUNDS, "L").unwrap();
    let f = explore(
        &genesis_f_node(),
        &ExploreSubset { indices: vec![0] },
        Measure::Mu1,
        BOUNDS,
        "F",
    )
    .unwrap();
    assert_eq!(
        l.record.tie_set,
        [
            "class_0|(2, ((1, ((0,),)),))",
            "class_1|(2, ((2, ((0, 0),)),))"
        ]
    );
    assert_eq!(
        f.record.tie_set,
        [
            "class_0|(3, ((1, ((1,),)),))",
            "class_1|(3, ((2, ((1, 1),)),))"
        ]
    );
    assert_eq!(f.open, ["class_1|(3, ((2, ((1, 1),)),))"]);
}

#[test]
fn driver_a_guard_handles_hidden_controls_scope_and_overflow() {
    assert_eq!(
        check_kind_and_grade("chosen", Grade::Representation, "for\0ced", ""),
        Err(ExploreRefusal::A3GuardedWord {
            word: "forced".into()
        })
    );
    assert_eq!(
        check_kind_and_grade("chosen", Grade::Representation, "forced", "declared scope"),
        Ok(())
    );
    assert_eq!(
        census_ok(usize::MAX, 1, 0, 0),
        Err(ExploreRefusal::A5CensusMismatch {
            explored: usize::MAX,
            pruned: 1,
            open: 0,
            tie_size: 0
        })
    );
}

#[test]
fn driver_a_duplicate_selections_expand_once() {
    let policy = Fixed(vec![
        Selection {
            class_index: 0,
            justification: "selected".into(),
        },
        Selection {
            class_index: 0,
            justification: "selected".into(),
        },
    ]);
    let result = explore(&genesis_l_node(), &policy, Measure::Mu1, BOUNDS, "L").unwrap();
    assert_eq!(result.record.selected.len(), 1);
    assert_eq!(result.expanded.len(), 1);
    assert_eq!(result.open.len(), 1);
}

#[test]
fn driver_a_source_uses_no_direct_delta_or_replay_call() {
    let source = include_str!("../../alpha_engine/src/branch.rs");
    assert!(!source.contains("apply_delta("));
    assert!(!source.contains("replay("));
}

#[test]
fn driver_a_receipt_live_comparison() {
    let receipt = alpha_engine::branch::driver_a_receipt().expect("Driver A receipt builds");
    let alpha_engine::jsonfmt::Json::Object(ref fields) = receipt else {
        panic!("receipt is not an object")
    };
    assert_eq!(fields.len(), 18);
    assert_eq!(
        fields.get("A2_fabricated_branch_refused"),
        Some(&alpha_engine::jsonfmt::Json::Bool(true))
    );
    assert_eq!(
        fields.get("L_tie_set_size"),
        Some(&alpha_engine::jsonfmt::Json::Int(2))
    );
    println!(
        "AR013_RECEIPT={}",
        receipt.to_python_json().replace('\n', "")
    );
}
