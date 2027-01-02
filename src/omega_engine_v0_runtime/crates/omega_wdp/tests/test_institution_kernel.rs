//! Institution kernel: the Lean witnesses, the ten forces with receipts, replay and
//! JSON round trips, and typed refusals.
//!
//! Witness sources (19L57G1, read-only): `two_theorems` `Institution.lean`
//! (`institution_exceeds_members`), `actor_institution` `Institution.lean`
//! (`exceeds_three_two`, `correspondence_matters`, `aggregate_hides_exceeding`,
//! `consensus_after_loss`) and `Chain.lean` (`determination_not_truth`,
//! `truth_is_a_further_question`, `truth_from_admitted_target`,
//! `information_without_determination`), `Policy.lean`
//! (`authorization_not_correctness`). The claim ids AI-01, AI-04 and AI-09 are those of
//! `research/actor_institution/CLAIMS.md`.
//!
//! AuthorityEffect: None.
use omega_wdp::action_observation::Request;
use omega_wdp::institution::*;

fn p(v: &[u64]) -> Presentation {
    Presentation::new(v.to_vec())
}

fn ins(points: &[u64], members: &[&[u64]]) -> Institution {
    Institution::new(
        Carrier::new(points.to_vec()).unwrap(),
        members.iter().map(|m| p(m)).collect(),
    )
    .unwrap()
}

fn rule() -> Rule {
    Rule {
        id: "knowledge-test".into(),
        scope: RuleScope::KnowledgeTest,
    }
}

fn named(name: &str, v: &[u64]) -> NamedTable {
    NamedTable {
        name: name.into(),
        table: p(v),
    }
}

fn state(inst: Institution) -> ForceState {
    ForceState::new(inst, rule(), 10, 1_000_000)
}

const PARITY: [u64; 4] = [0, 1, 0, 1];
const HALF: [u64; 4] = [0, 0, 1, 1];
const ID4: [u64; 4] = [0, 1, 2, 3];
const P1: [u64; 3] = [0, 1, 0]; // merges 0 and 2
const P2: [u64; 3] = [0, 1, 1]; // merges 1 and 2
const Q3: [u64; 3] = [0, 0, 1]; // tells 2 from 0 and 1

// ----------------------------------------------------------------- Lean witnesses

#[test]
fn ai01_institution_exceeds_members_parity_and_half() {
    let both = ins(&[0, 1, 2, 3], &[&PARITY, &HALF]);
    let only_parity = ins(&[0, 1, 2, 3], &[&PARITY]);
    let only_half = ins(&[0, 1, 2, 3], &[&HALF]);
    assert_eq!(both.class_count(), 4);
    assert_eq!(only_parity.class_count(), 2);
    assert_eq!(only_half.class_count(), 2);
    assert!(!only_parity.knows(&p(&HALF)).unwrap());
    assert!(!only_half.knows(&p(&PARITY)).unwrap());
    assert!(both.knows(&p(&ID4)).unwrap());
    assert!(both.exceeds(&p(&ID4)).unwrap());
    assert!(!both.member_knows(0, &p(&ID4)).unwrap());
    assert!(!both.member_knows(1, &p(&ID4)).unwrap());
    // exceeds_iff, read directly: every id-distinct pair is separated by a member, and
    // each member merges an id-distinct pair.
    for (x, y) in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] {
        assert!(both.redundancy(x, y).unwrap() >= 1);
    }
    assert_eq!(both.redundancy(0, 3).unwrap(), 2);
    assert_eq!(both.redundancy(0, 1).unwrap(), 1);
}

#[test]
fn exceeds_three_two_is_the_smallest_witness() {
    let d = [0, 1, 2];
    let i = ins(&d, &[&P1, &P2]);
    assert!(i.exceeds(&p(&Q3)).unwrap());
    assert_eq!(ins(&d, &[&P1]).class_count(), 2);
    assert_eq!(ins(&d, &[&P2]).class_count(), 2);
    assert_eq!(ins(&d, &[&Q3]).class_count(), 2);
    assert_eq!(i.class_count(), 3);
    // A single member never exceeds itself; the empty institution exceeds exactly on
    // constant questions (exceeds_nil_iff).
    assert!(!ins(&d, &[&P1]).exceeds(&p(&P1)).unwrap());
    assert!(ins(&d, &[]).exceeds(&p(&[7, 7, 7])).unwrap());
    assert!(!ins(&d, &[]).exceeds(&p(&Q3)).unwrap());
}

#[test]
fn ai04_correspondence_matters_via_f3() {
    let d = [0, 1, 2];
    let s0 = state(ins(&d, &[&P1, &P2]));
    assert!(s0.institution.knows(&p(&Q3)).unwrap());
    // Datum 0 and datum 1 swapped inside the second member: sigma = swap01.
    let (s1, receipt) = f3_correspondence_loss(&s0, 1, &[1, 0, 2], 4).unwrap();
    assert!(!s1.institution.knows(&p(&Q3)).unwrap());
    assert_eq!(s1.institution.members()[1], p(&[1, 0, 1]));
    assert_eq!(
        receipt.detail,
        ForceDetail::CorrespondenceLoss {
            position: 1,
            points_changed: vec![0, 1],
            class_count_before: 3,
            class_count_after: 2,
        }
    );
    assert_eq!(receipt.force, ForceId::F3);
    // The loss is in the supplied correspondence: the identity relabelling changes nothing.
    let (same, _) = f3_correspondence_loss(&s0, 1, &[0, 1, 2], 4).unwrap();
    assert_eq!(same.institution, s0.institution);
    // knows_rename: one renaming applied to carrier, every member and the question
    // changes nothing.
    let renamed = ins(&[10, 11, 12], &[&P1, &P2]);
    assert!(renamed.knows(&p(&Q3)).unwrap());
    assert_eq!(renamed.class_count(), s0.institution.class_count());
}

#[test]
fn aggregate_hides_exceeding_via_f4() {
    let d = [0, 1, 2, 3];
    let pooled = ins(&d, &[&PARITY, &HALF]);
    let omniscient = ins(&d, &[&ID4]);
    assert_eq!(pooled.pq_table(), omniscient.pq_table());
    assert!(pooled.exceeds(&p(&ID4)).unwrap());
    assert!(!omniscient.exceeds(&p(&ID4)).unwrap());
    assert!(omniscient.knows(&p(&ID4)).unwrap());
    // Same step as a force: aggregate the two members into the joint presentation.
    let mut s0 = state(pooled.clone());
    s0.decisions.push(named("who", &ID4));
    let (s1, receipt) = f4_aggregate_members(&s0, &[0, 1], pooled.pq_table(), 3).unwrap();
    assert_eq!(s1.institution.members().len(), 1);
    assert_eq!(
        receipt.detail,
        ForceDetail::Aggregate {
            positions: vec![0, 1],
            class_count_before: 4,
            class_count_after: 4,
        }
    );
    let before = decision_statuses(&s0).unwrap();
    let after = decision_statuses(&s1).unwrap();
    assert!(before[0].knows && before[0].exceeds);
    assert!(after[0].knows && !after[0].exceeds, "provenance is lost");
    // An aggregate must be a function of the replaced members.
    let only_parity = state(ins(&d, &[&PARITY]));
    assert_eq!(
        f4_aggregate_members(&only_parity, &[0], p(&HALF), 3).unwrap_err(),
        Refusal::AggregateNotDetermined { x: 0, y: 2 }
    );
    assert_eq!(
        f4_aggregate_members(&only_parity, &[], p(&HALF), 3).unwrap_err(),
        Refusal::EmptySelection
    );
    // aggregates_inert: appending a table the institution already knows adds no class.
    let with_known = pooled.with_appended(pooled.pq_table()).unwrap();
    assert_eq!(with_known.class_count(), pooled.class_count());
}

#[test]
fn consensus_after_loss_via_f1() {
    let d = [0, 1, 2];
    let mut s0 = state(ins(&d, &[&P1, &P2]));
    s0.decisions.push(named("verdict", &Q3));
    assert!(!s0.institution.sig_eq(0, 2).unwrap());
    let (s1, receipt) = f1_withdraw_member(&s0, 1, 2).unwrap();
    assert!(s1.institution.sig_eq(0, 2).unwrap());
    assert!(s1.institution.knows(&p(&P1)).unwrap());
    assert!(!s1.institution.knows(&p(&Q3)).unwrap());
    assert_eq!(receipt.force, ForceId::F1);
    assert_eq!(receipt.force.knows_effect(), KnowsEffect::MayLose);
    // Run it as a request: the decision is reopened by name.
    let request = ForcesRequest {
        schema: FORCES_SCHEMA.into(),
        initial: s0,
        steps: vec![ForceStep::F1Withdraw {
            position: 1,
            cost: 2,
        }],
    };
    let response = run(&request).unwrap();
    assert_eq!(response.outcomes[0].reopened, vec!["verdict".to_string()]);
    // Removing p1 instead also loses q3: both members are needed.
    assert!(!ins(&d, &[&P2]).knows(&p(&Q3)).unwrap());
    // essential_iff: a member is essential exactly when the others do not know it.
    assert!(!ins(&d, &[&P1]).knows(&p(&P2)).unwrap());
}

#[test]
fn ai09_determination_is_not_truth() {
    let d = [0, 1, 2];
    for members in [vec![], vec![P1.to_vec()], vec![P1.to_vec(), P2.to_vec()]] {
        let refs: Vec<&[u64]> = members.iter().map(|m| m.as_slice()).collect();
        let i = ins(&d, &refs);
        let zero = p(&[0, 0, 0]);
        let one = p(&[1, 1, 1]);
        assert!(i.knows(&zero).unwrap() && i.knows(&one).unwrap());
        assert!(!corr(&zero, &one).unwrap());
    }
    // truth_is_a_further_question: the empty institution knows the constant claim 0 and
    // does not know whether it agrees with target id on [0, 1].
    let empty = ins(&[0, 1], &[]);
    let claim = p(&[0, 0]);
    let target = p(&[0, 1]);
    let agrees = p(&[1, 0]); // agreeQ claim target
    assert!(empty.knows(&claim).unwrap());
    assert!(!empty.knows(&agrees).unwrap());
    assert!(!corr(&claim, &target).unwrap());
    // truth_from_admitted_target: admit the target as a member, at a declared price.
    let s0 = state(empty);
    let (s1, receipt) = admit_target(&s0, named("t", &[0, 1]), true, 7).unwrap();
    assert_eq!(receipt.force, ForceId::TargetAdmission);
    assert!(s1.institution.knows(&target).unwrap());
    assert!(s1.institution.knows(&agrees).unwrap(), "agreement is known");
    assert!(s1.corr_target(&target, "t").unwrap());
    assert!(!s1.corr_target(&claim, "t").unwrap());
}

#[test]
fn information_without_determination() {
    let i = ins(&[0, 1, 2, 3], &[&PARITY]);
    assert!(i.class_count() >= 2);
    assert!(!i.knows(&p(&HALF)).unwrap());
}

#[test]
fn authorization_is_not_correctness_via_f8() {
    let d = [0, 1, 2];
    let mut s0 = state(ins(&d, &[&P1]));
    let unknown = p(&Q3);
    let zero = p(&[0, 0, 0]);
    let one = p(&[1, 1, 1]);
    assert!(s0.authorizes(&zero).unwrap() && s0.authorizes(&one).unwrap());
    assert!(!corr(&zero, &one).unwrap());
    assert!(!s0.authorizes(&unknown).unwrap());
    s0.decisions.push(named("open", &Q3));
    let (s1, receipt) = f8_rule_change(
        &s0,
        Rule {
            id: "unscoped".into(),
            scope: RuleScope::Unscoped,
        },
        5,
    )
    .unwrap();
    // Authorization moved; knowledge did not.
    assert!(s1.authorizes(&unknown).unwrap());
    assert_eq!(s1.institution, s0.institution);
    assert!(!s1.institution.knows(&unknown).unwrap());
    assert_eq!(receipt.force.knows_effect(), KnowsEffect::Unchanged);
    let statuses = decision_statuses(&s1).unwrap();
    assert!(statuses[0].authorized && !statuses[0].knows);
}

// ------------------------------------------------------------ robustness and counts

#[test]
fn robustness_cases_and_multiset_semantics() {
    let d = [0, 1, 2, 3];
    let id = p(&ID4);
    // Three copies of the identity: every pair has redundancy 3, so k = 2.
    let triple = ins(&d, &[&ID4, &ID4, &ID4]);
    assert_eq!(
        triple.robustness(&id).unwrap(),
        Robustness::Bounded {
            k: 2,
            min_redundancy: 3,
            pair: (0, 1)
        }
    );
    // Pooling parity and half: some pairs have a single separator, so k = 0.
    let pooled = ins(&d, &[&PARITY, &HALF]);
    assert_eq!(
        pooled.robustness(&id).unwrap(),
        Robustness::Bounded {
            k: 0,
            min_redundancy: 1,
            pair: (0, 1)
        }
    );
    // Not known: a q-distinct pair with redundancy 0.
    assert_eq!(
        ins(&d, &[&PARITY]).robustness(&p(&HALF)).unwrap(),
        Robustness::NotKnown { pair: (0, 2) }
    );
    // No q-relevant pair: unbounded, and it holds for every k.
    let r = pooled.robustness(&p(&[5, 5, 5, 5])).unwrap();
    assert_eq!(r, Robustness::Unbounded);
    assert!(r.holds_for(0) && r.holds_for(1_000));
    // Multiset semantics: a duplicate counts twice for redundancy, once for class count.
    let dup = ins(&d, &[&PARITY, &PARITY, &HALF]);
    assert_eq!(dup.redundancy(0, 1).unwrap(), 2);
    assert_eq!(dup.class_count(), pooled.class_count());
    assert_eq!(dup.pq_table(), pooled.pq_table());
    assert_eq!(
        dup.robustness(&id).unwrap(),
        Robustness::Bounded {
            k: 0,
            min_redundancy: 1,
            pair: (0, 2)
        }
    );
    // Replacing k members: [parity, half, parity, half] tolerates one manipulation.
    let quad = ins(&d, &[&PARITY, &HALF, &PARITY, &HALF]);
    assert_eq!(
        quad.robustness(&id).unwrap(),
        Robustness::Bounded {
            k: 1,
            min_redundancy: 2,
            pair: (0, 1)
        }
    );
}

#[test]
fn f10_replacement_follows_l1() {
    let d = [0, 1, 2, 3];
    let mut s = state(ins(&d, &[&PARITY, &HALF, &PARITY, &HALF]));
    s.decisions.push(named("who", &ID4));
    let constant = p(&[9, 9, 9, 9]);
    // One adversarial member: k = 1 holds, knowledge survives.
    let (s1, r1) = f10_manipulate_member(&s, 0, constant.clone(), 6).unwrap();
    assert!(s1.institution.knows(&p(&ID4)).unwrap());
    assert_eq!(
        r1.detail,
        ForceDetail::Manipulation {
            position: 0,
            points_changed: vec![0, 1, 2, 3],
            class_count_before: 4,
            class_count_after: 4,
        }
    );
    // Two members that carry the same separation: knowledge is lost.
    let (s2, _) = f10_manipulate_member(&s1, 2, constant, 6).unwrap();
    assert!(!s2.institution.knows(&p(&ID4)).unwrap());
    assert_eq!(s2.ledger.spent, 12);
    assert_eq!(s2.ledger.steps, 2);
}

// -------------------------------------------------------------------- the other forces

#[test]
fn f2_recruitment_never_loses_and_can_gain() {
    let d = [0, 1, 2, 3];
    let mut s0 = state(ins(&d, &[&PARITY]));
    s0.decisions.push(named("who", &ID4));
    s0.decisions.push(named("half", &HALF));
    let (s1, receipt) = f2_recruit_member(&s0, p(&HALF), 9).unwrap();
    let before = decision_statuses(&s0).unwrap();
    let after = decision_statuses(&s1).unwrap();
    assert!(!before[0].knows && after[0].knows);
    assert!(!before[1].knows && after[1].knows);
    assert_eq!(
        receipt.detail,
        ForceDetail::Recruit {
            class_count_before: 2,
            class_count_after: 4
        }
    );
    assert_eq!(receipt.force.knows_effect(), KnowsEffect::NeverLoses);
}

#[test]
fn f5_retention_truncation_keeps_answer_drops_evidence() {
    let d = [0, 1, 2, 3];
    let mut s0 = state(ins(&d, &[&PARITY, &HALF])).retain_all(named("answer", &HALF));
    s0.decisions.push(named("who", &ID4));
    assert_eq!(s0.retained_class_count().unwrap(), 4);
    assert!(s0.retained_knows(&p(&ID4)).unwrap());
    let (s1, receipt) = f5_retention_truncation(&s0, 2).unwrap();
    assert_eq!(
        receipt.detail,
        ForceDetail::RetentionTruncation {
            evidence_dropped: 2,
            retained_class_count_before: 4,
            retained_class_count_after: 2,
        }
    );
    // The live institution is untouched; only the retained record shrank.
    assert_eq!(s1.institution, s0.institution);
    assert!(s1.institution.knows(&p(&ID4)).unwrap());
    assert!(!s1.retained_knows(&p(&ID4)).unwrap());
    assert!(s1.retained_knows(&p(&HALF)).unwrap());
    let statuses = decision_statuses(&s1).unwrap();
    assert!(statuses[0].knows && !statuses[0].retained_knows);
    // No answer retained: refused.
    let bare = state(ins(&d, &[&PARITY]));
    assert_eq!(
        f5_retention_truncation(&bare, 2).unwrap_err(),
        Refusal::NoRetainedAnswer
    );
}

#[test]
fn f6_trusted_false_source_determination_without_truth() {
    let d = [0, 1, 2, 3];
    let mut s0 = state(ins(&d, &[]));
    let target = named("t", &ID4);
    let (s1, _) = admit_target(&s0, target, false, 1).unwrap();
    s0 = s1;
    let false_source = [0, 1, 1, 1];
    let (s2, receipt) = f6_trusted_false_source(&s0, p(&false_source), "t", 8).unwrap();
    assert_eq!(
        receipt.detail,
        ForceDetail::TrustedFalseSource {
            target: "t".into(),
            disagreement_points: vec![2, 3],
            class_count_before: 1,
            class_count_after: 2,
        }
    );
    // The institution now knows the false claim and the claim does not match the target.
    let claim = p(&false_source);
    assert!(s2.institution.knows(&claim).unwrap());
    assert!(!s2.corr_target(&claim, "t").unwrap());
    assert!(!s2.institution.knows(&p(&ID4)).unwrap());
    assert_eq!(receipt.force.knows_effect(), KnowsEffect::NeverLoses);
    assert_eq!(
        f6_trusted_false_source(&s0, p(&false_source), "missing", 8).unwrap_err(),
        Refusal::UnknownTarget {
            name: "missing".into()
        }
    );
}

#[test]
fn f7_carrier_change_reopens_exactly_on_conflict() {
    let d = [0, 1, 2];
    let mut s0 = state(ins(&d, &[&P1, &P2])).retain_all(named("answer", &Q3));
    s0.decisions.push(named("verdict", &Q3));
    s0.targets.push(named("t", &Q3));
    // Point 3 has signature (0, 1), the class of point 2. A decision value equal to
    // the class value keeps knowledge; a different one loses it.
    let mk = |decision: u64| ForceExtension {
        point: 3,
        member_values: vec![0, 1],
        target_values: vec![1],
        decision_values: vec![decision],
        evidence_values: vec![0, 1],
        answer_value: Some(decision),
    };
    let keep = ForcesRequest {
        schema: FORCES_SCHEMA.into(),
        initial: s0.clone(),
        steps: vec![ForceStep::F7CarrierChange {
            extension: mk(1),
            cost: 3,
        }],
    };
    let lose = ForcesRequest {
        steps: vec![ForceStep::F7CarrierChange {
            extension: mk(0),
            cost: 3,
        }],
        ..keep.clone()
    };
    assert!(run(&keep).unwrap().outcomes[0].reopened.is_empty());
    assert_eq!(run(&lose).unwrap().outcomes[0].reopened, vec!["verdict"]);
    // The finite check agrees with the recomputation.
    let ext = InstitutionExtension {
        point: 3,
        member_values: vec![0, 1],
    };
    let ok = s0
        .institution
        .knows_after_carrier_extension(&p(&Q3), &ext, 1)
        .unwrap();
    assert_eq!(
        (ok.knows_before, ok.class_constant, ok.knows_after),
        (true, true, true)
    );
    let bad = s0
        .institution
        .knows_after_carrier_extension(&p(&Q3), &ext, 0)
        .unwrap();
    assert_eq!(bad.conflicting_point, Some(2));
    assert!(!bad.knows_after);
    // Every aligned table received the new value.
    let after = run(&keep).unwrap().final_state;
    assert_eq!(after.institution.carrier().points(), &[0, 1, 2, 3]);
    assert_eq!(after.targets[0].table, p(&[0, 0, 1, 1]));
    assert_eq!(
        after.retention.answer.as_ref().unwrap().table,
        p(&[0, 0, 1, 1])
    );
    // A new point inside the carrier lands in sorted position.
    let gapped = state(ins(&[0, 2], &[&[0, 1]]));
    let (mid, _) = f7_carrier_change(
        &gapped,
        &ForceExtension {
            point: 1,
            member_values: vec![5],
            target_values: vec![],
            decision_values: vec![],
            evidence_values: vec![],
            answer_value: None,
        },
        1,
    )
    .unwrap();
    assert_eq!(mid.institution.carrier().points(), &[0, 1, 2]);
    assert_eq!(mid.institution.members()[0], p(&[0, 5, 1]));
    // Arity and duplicate-point refusals.
    let mut wrong = mk(1);
    wrong.target_values.clear();
    assert_eq!(
        f7_carrier_change(&s0, &wrong, 3).unwrap_err().code(),
        "table_misaligned"
    );
    let mut dup = mk(1);
    dup.point = 2;
    assert_eq!(
        f7_carrier_change(&s0, &dup, 3).unwrap_err(),
        Refusal::PointAlreadyOnCarrier { point: 2 }
    );
}

#[test]
fn f9_budget_cut_against_the_pair_bound() {
    let s0 = state(ins(&[0, 1, 2, 3], &[&PARITY]));
    assert_eq!(pairs_total(4), 6);
    let (s1, receipt) = f9_budget_cut(&s0, 5, 1).unwrap();
    assert_eq!(s1.probe_budget, 5);
    assert_eq!(
        receipt.detail,
        ForceDetail::BudgetCut {
            pairs_total: 6,
            budget_before: 10,
            budget_after: 5,
            below_pair_bound_before: false,
            below_pair_bound_after: true,
        }
    );
    assert_eq!(receipt.force.knows_effect(), KnowsEffect::Unchanged);
    assert_eq!(
        f9_budget_cut(&s0, 10, 1).unwrap_err(),
        Refusal::NotABudgetCut {
            current: 10,
            requested: 10
        }
    );
    assert_eq!(pairs_total(0), 0);
    assert_eq!(pairs_total(1), 0);
}

#[test]
fn target_admission_without_membership_changes_no_knowledge() {
    let d = [0, 1, 2, 3];
    let mut s0 = state(ins(&d, &[&PARITY]));
    s0.decisions.push(named("half", &HALF));
    s0.decisions.push(named("parity", &PARITY));
    let (s1, receipt) = admit_target(&s0, named("t", &[1, 1, 1, 1]), false, 4).unwrap();
    assert_eq!(s1.institution, s0.institution);
    let a = decision_statuses(&s0).unwrap();
    let b = decision_statuses(&s1).unwrap();
    assert_eq!(a[0].knows, b[0].knows);
    assert_eq!(a[1].knows, b[1].knows);
    // The held claim is exposed as not matching the target.
    assert_eq!(
        b[1].agreement,
        vec![TargetAgreement {
            target: "t".into(),
            agrees: false
        }]
    );
    assert_eq!(receipt.force.knows_effect(), KnowsEffect::NeverLoses);
    assert_eq!(
        admit_target(&s1, named("t", &[0, 0, 0, 0]), false, 4).unwrap_err(),
        Refusal::DuplicateName { name: "t".into() }
    );
}

#[test]
fn static_effects_hold_on_deterministic_random_runs() {
    // xorshift64 stream, fixed seed: a replayable set of 3000 forced runs of 6 steps.
    let mut x: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next = move |bound: u64| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x % bound
    };
    let mut applied = 0usize;
    let mut refused = 0usize;
    let mut lost = 0usize;
    for _ in 0..3000 {
        let members: Vec<Vec<u64>> = (0..(1 + next(3)))
            .map(|_| (0..4).map(|_| next(2)).collect())
            .collect();
        let refs: Vec<&[u64]> = members.iter().map(|m| m.as_slice()).collect();
        let mut s = state(ins(&[0, 1, 2, 3], &refs));
        for c in 0..4 {
            let q: Vec<u64> = (0..4).map(|_| next(2)).collect();
            s.decisions.push(named(&format!("q{c}"), &q));
        }
        let target: Vec<u64> = (0..4).map(|_| next(2)).collect();
        s.targets.push(named("t", &target));
        for _ in 0..6 {
            let table: Vec<u64> = (0..4).map(|_| next(2)).collect();
            let step = match next(8) {
                0 => ForceStep::F1Withdraw {
                    position: next(4),
                    cost: 1,
                },
                1 => ForceStep::F2Recruit {
                    member: p(&table),
                    cost: 1,
                },
                2 => ForceStep::F3CorrespondenceLoss {
                    position: next(4),
                    sigma: (0..4).map(|_| next(4)).collect(),
                    cost: 1,
                },
                3 => ForceStep::F6TrustedFalseSource {
                    source: p(&table),
                    target: "t".into(),
                    cost: 1,
                },
                4 => ForceStep::F8RuleChange {
                    rule: Rule {
                        id: "r".into(),
                        scope: if next(2) == 0 {
                            RuleScope::Unscoped
                        } else {
                            RuleScope::KnowledgeTest
                        },
                    },
                    cost: 1,
                },
                5 => ForceStep::F9BudgetCut {
                    probe_budget: next(10),
                    cost: 1,
                },
                6 => ForceStep::F10Manipulate {
                    position: next(4),
                    replacement: p(&table),
                    cost: 1,
                },
                _ => ForceStep::F5RetentionTruncation { cost: 1 },
            };
            let before = decision_statuses(&s).unwrap();
            match apply(&s, &step) {
                Err(_) => refused += 1,
                Ok((n, receipt)) => {
                    applied += 1;
                    let after = decision_statuses(&n).unwrap();
                    for (b, a) in before.iter().zip(&after) {
                        match receipt.force.knows_effect() {
                            KnowsEffect::Unchanged => assert_eq!(b.knows, a.knows),
                            KnowsEffect::NeverLoses => assert!(!b.knows || a.knows),
                            KnowsEffect::MayLose => {
                                if b.knows && !a.knows {
                                    lost += 1;
                                }
                            }
                        }
                    }
                    s = n;
                }
            }
        }
    }
    assert_eq!(applied + refused, 3000 * 6);
    assert!(
        applied > 5000 && refused > 0 && lost > 0,
        "{applied} {refused} {lost}"
    );
}

// ------------------------------------------------------------ run, replay, JSON

fn sample_request() -> ForcesRequest {
    let d = [0, 1, 2, 3];
    let mut s = state(ins(&d, &[&PARITY, &HALF])).retain_all(named("answer", &ID4));
    s.decisions.push(named("who", &ID4));
    s.decisions.push(named("half", &HALF));
    ForcesRequest {
        schema: FORCES_SCHEMA.into(),
        initial: s,
        steps: vec![
            ForceStep::AdmitTarget {
                target: named("t", &ID4),
                as_member: false,
                cost: 11,
            },
            ForceStep::F2Recruit {
                member: p(&[0, 0, 0, 1]),
                cost: 3,
            },
            ForceStep::F10Manipulate {
                position: 0,
                replacement: p(&[0, 0, 0, 0]),
                cost: 5,
            },
            ForceStep::F5RetentionTruncation { cost: 2 },
            ForceStep::F9BudgetCut {
                probe_budget: 3,
                cost: 1,
            },
            ForceStep::F1Withdraw {
                position: 2,
                cost: 4,
            },
        ],
    }
}

#[test]
fn run_is_deterministic_and_receipts_chain() {
    let request = sample_request();
    let a = run(&request).unwrap();
    let b = run(&request).unwrap();
    assert_eq!(
        serde_json::to_vec(&a).unwrap(),
        serde_json::to_vec(&b).unwrap()
    );
    assert_eq!(a.initial_sha256, state_digest(&request.initial).unwrap());
    let mut previous = a.initial_sha256.clone();
    let mut spent = 0u64;
    for (i, outcome) in a.outcomes.iter().enumerate() {
        let r = &outcome.receipt;
        assert_eq!(r.before_sha256, previous, "chain at step {i}");
        assert_eq!(r.step, i as u64 + 1);
        assert_eq!(r.authority_effect, "None");
        assert_eq!(r.schema, FORCES_SCHEMA);
        spent += r.cost;
        assert_eq!(r.spent_after, spent);
        previous = r.after_sha256.clone();
    }
    assert_eq!(previous, state_digest(&a.final_state).unwrap());
    assert_eq!(a.final_state.ledger.spent, 26);
    // Step by step replay with the pure force functions gives the same final state.
    let mut state = request.initial.clone();
    for step in &request.steps {
        state = apply(&state, step).unwrap().0;
    }
    assert_eq!(state, a.final_state);
}

#[test]
fn json_round_trip_of_request_and_response() {
    let request = sample_request();
    let text = serde_json::to_string(&request).unwrap();
    let back: ForcesRequest = serde_json::from_str(&text).unwrap();
    assert_eq!(back, request);
    assert!(text.contains("\"f2_recruit\"") && text.contains("\"admit_target\""));
    let response = run(&back).unwrap();
    let text = serde_json::to_string(&response).unwrap();
    let back: ForcesResponse = serde_json::from_str(&text).unwrap();
    assert_eq!(back, response);
    assert_ne!(FORCES_SCHEMA, WITNESS_SCHEMA);
}

#[test]
fn json_boundary_rejects_floats_unknown_fields_and_misalignment() {
    assert!(serde_json::from_str::<Presentation>(r#"{"values":[1.5]}"#).is_err());
    assert!(serde_json::from_str::<Presentation>(r#"{"values":[-1]}"#).is_err());
    assert!(serde_json::from_str::<Presentation>(r#"{"values":[1],"extra":1}"#).is_err());
    assert!(serde_json::from_str::<ForceStep>(
        r#"{"force":"f1_withdraw","position":0,"cost":1,"extra":true}"#
    )
    .is_err());
    assert!(serde_json::from_str::<ForceStep>(r#"{"force":"f11","cost":1}"#).is_err());
    assert!(serde_json::from_str::<Carrier>("[2,1]").is_err());
    assert!(serde_json::from_str::<Institution>(
        r#"{"carrier":[0,1],"members":[{"values":[1,2,3]}]}"#
    )
    .is_err());
    // u64 extrema survive.
    let big = r#"{"values":[18446744073709551615]}"#;
    assert_eq!(
        serde_json::from_str::<Presentation>(big).unwrap().values,
        vec![u64::MAX]
    );
}

#[test]
fn bridge_reads_v2_witness_instruments_as_members() {
    let request: Request = serde_json::from_value(serde_json::json!({
        "schema": "institution-witness-decision/v2",
        "states": ["a", "b", "c"],
        "permitted_actions": {"a": ["x"], "b": ["y"], "c": ["z"]},
        "instruments": {
            "split": {"cost": 1, "outcomes": {"a": "0", "b": "1", "c": "1"}},
            "wide": {"cost": 4, "outcomes": {"a": "u", "b": "v", "c": "w"}}
        },
        "observation_budget": 5,
        "compute_limit": 100,
        "context": {"fixture": "bridge"}
    }))
    .unwrap();
    let (inst, costs) = institution_from_witness_request(&request).unwrap();
    assert_eq!(
        costs,
        vec![("split".to_string(), 1), ("wide".to_string(), 4)]
    );
    assert_eq!(inst.carrier().points(), &[0, 1, 2]);
    assert_eq!(inst.members()[0], p(&[0, 1, 1]));
    assert_eq!(inst.class_count(), 3);
    assert!(inst.knows(&p(&[0, 1, 2])).unwrap());
    let mut wrong = request.clone();
    wrong.schema = "institution-witness-decision/v1".into();
    assert_eq!(
        institution_from_witness_request(&wrong).unwrap_err().code(),
        "unsupported_schema"
    );
}

// ------------------------------------------------------------------------- refusals

#[test]
fn refuses_oversized_and_malformed_carriers() {
    let at_bound: Vec<u64> = (0..MAX_CARRIER_POINTS as u64).collect();
    assert!(Carrier::new(at_bound).is_ok());
    let over: Vec<u64> = (0..=MAX_CARRIER_POINTS as u64).collect();
    assert_eq!(
        Carrier::new(over).unwrap_err(),
        Refusal::CarrierTooLarge {
            len: 4097,
            bound: 4096
        }
    );
    assert_eq!(
        Carrier::new(vec![0, 2, 2]).unwrap_err(),
        Refusal::CarrierNotStrictlyIncreasing { index: 2 }
    );
    assert_eq!(
        Carrier::new(vec![3, 1]).unwrap_err().code(),
        "carrier_not_strictly_increasing"
    );
    assert!(Carrier::new(vec![]).unwrap().is_empty());
}

#[test]
fn refuses_misaligned_tables_and_unknown_points() {
    let carrier = Carrier::new(vec![0, 1, 2]).unwrap();
    let err = Institution::new(carrier.clone(), vec![p(&[0, 1, 2]), p(&[0, 1])]).unwrap_err();
    assert_eq!(
        err,
        Refusal::TableMisaligned {
            what: "member 1".into(),
            expected: 3,
            found: 2
        }
    );
    let too_many = vec![p(&[0, 0, 0]); MAX_MEMBERS + 1];
    assert_eq!(
        Institution::new(carrier, too_many).unwrap_err().code(),
        "too_many_members"
    );
    let i = ins(&[0, 1, 2], &[&P1]);
    assert_eq!(
        i.pq(9).unwrap_err(),
        Refusal::PointNotOnCarrier { point: 9 }
    );
    assert_eq!(i.signature(9).unwrap_err().code(), "point_not_on_carrier");
    assert_eq!(i.sig_eq(0, 9).unwrap_err().code(), "point_not_on_carrier");
    assert_eq!(
        i.redundancy(7, 0).unwrap_err().code(),
        "point_not_on_carrier"
    );
    assert_eq!(i.knows(&p(&[0, 1])).unwrap_err().code(), "table_misaligned");
    assert_eq!(i.exceeds(&p(&[0])).unwrap_err().code(), "table_misaligned");
    assert_eq!(
        i.robustness(&p(&[0])).unwrap_err().code(),
        "table_misaligned"
    );
    assert_eq!(
        i.without_members(&[3]).unwrap_err(),
        Refusal::PositionOutOfRange {
            position: 3,
            len: 1
        }
    );
    assert_eq!(
        ins(&[0, 1], &[&[0, 1], &[1, 0]])
            .without_members(&[0, 0])
            .unwrap_err(),
        Refusal::DuplicatePosition { position: 0 }
    );
    assert_eq!(
        i.with_relabelled(0, &[0, 1]).unwrap_err().code(),
        "table_misaligned"
    );
    assert_eq!(
        i.with_relabelled(0, &[0, 1, 5]).unwrap_err(),
        Refusal::PointNotOnCarrier { point: 5 }
    );
    // A misaligned force argument is refused by the force, not truncated.
    let s = state(i);
    assert_eq!(
        f2_recruit_member(&s, p(&[1]), 1).unwrap_err().code(),
        "table_misaligned"
    );
    assert_eq!(
        f10_manipulate_member(&s, 0, p(&[1]), 1).unwrap_err().code(),
        "table_misaligned"
    );
    assert_eq!(
        f1_withdraw_member(&s, 4, 1).unwrap_err().code(),
        "position_out_of_range"
    );
}

#[test]
fn refuses_cost_overflow_zero_and_bounds() {
    let mut s = state(ins(&[0, 1], &[&[0, 1]]));
    // Overflow of the checked ledger sum.
    s.ledger.spent = u64::MAX - 1;
    s.ledger.limit = u64::MAX;
    assert_eq!(
        f2_recruit_member(&s, p(&[1, 1]), 5).unwrap_err(),
        Refusal::CostOverflow {
            spent: u64::MAX - 1,
            cost: 5
        }
    );
    // The same state with room: no overflow, no refusal.
    s.ledger.spent = 0;
    assert!(f2_recruit_member(&s, p(&[1, 1]), 5).is_ok());
    assert_eq!(
        f2_recruit_member(&s, p(&[1, 1]), 0).unwrap_err(),
        Refusal::CostNotPositive
    );
    assert_eq!(
        f2_recruit_member(&s, p(&[1, 1]), MAX_FORCE_COST + 1).unwrap_err(),
        Refusal::CostAboveBound {
            cost: MAX_FORCE_COST + 1,
            bound: MAX_FORCE_COST
        }
    );
    assert!(f2_recruit_member(&s, p(&[1, 1]), MAX_FORCE_COST).is_ok());
    s.ledger.limit = 4;
    assert_eq!(
        f2_recruit_member(&s, p(&[1, 1]), 5).unwrap_err(),
        Refusal::LedgerLimitExceeded {
            spent: 0,
            cost: 5,
            limit: 4
        }
    );
    // Step counter overflow is checked as well.
    s.ledger.limit = u64::MAX;
    s.ledger.steps = u64::MAX;
    assert_eq!(
        f2_recruit_member(&s, p(&[1, 1]), 1).unwrap_err().code(),
        "cost_overflow"
    );
}

#[test]
fn run_names_the_refused_step() {
    let mut request = sample_request();
    request.initial.ledger.limit = 20; // costs 11, 3, 5 sum to 19; the fourth adds 2
    let err = run(&request).unwrap_err();
    match err {
        Refusal::StepRefused { index, cause } => {
            assert_eq!(index, 3);
            assert_eq!(cause.code(), "ledger_limit_exceeded");
        }
        other => panic!("{other:?}"),
    }
    let mut wrong = sample_request();
    wrong.schema = WITNESS_SCHEMA.into();
    assert_eq!(run(&wrong).unwrap_err().code(), "unsupported_schema");
    let mut long = sample_request();
    long.steps = vec![ForceStep::F5RetentionTruncation { cost: 1 }; MAX_STEPS + 1];
    assert_eq!(run(&long).unwrap_err().code(), "too_many_steps");
}

#[test]
fn refuses_invalid_state_parts() {
    let base = state(ins(&[0, 1], &[&[0, 1]]));
    let mut bad_name = base.clone();
    bad_name.decisions.push(named("", &[0, 1]));
    assert_eq!(bad_name.validate().unwrap_err().code(), "name_invalid");
    let mut dup = base.clone();
    dup.targets.push(named("a", &[0, 1]));
    dup.targets.push(named("a", &[1, 0]));
    assert_eq!(dup.validate().unwrap_err().code(), "duplicate_name");
    let mut short = base.clone();
    short.decisions.push(named("d", &[0]));
    assert_eq!(short.validate().unwrap_err().code(), "table_misaligned");
    let mut many = base.clone();
    for i in 0..=MAX_NAMED {
        many.targets.push(named(&format!("t{i}"), &[0, 1]));
    }
    assert_eq!(many.validate().unwrap_err().code(), "too_many_named");
    let mut evidence = base;
    evidence.retention.evidence.push(p(&[0]));
    assert_eq!(evidence.validate().unwrap_err().code(), "table_misaligned");
    // Forces validate their input state first.
    assert_eq!(
        f9_budget_cut(&evidence, 1, 1).unwrap_err().code(),
        "table_misaligned"
    );
}

#[test]
fn work_bound_refuses_all_pairs_scans_and_still_answers_linear_queries() {
    // 4096 points with 40 members: 8,386,560 pairs * 40 exceeds 2^28.
    let n = MAX_CARRIER_POINTS as u64;
    let carrier = Carrier::new((0..n).collect()).unwrap();
    let members: Vec<Presentation> = (0..40u64)
        .map(|m| Presentation::new((0..n).map(|x| (x >> (m % 12)) & 1).collect()))
        .collect();
    let big = Institution::new(carrier, members).unwrap();
    let q = Presentation::new((0..n).collect());
    match big.robustness(&q).unwrap_err() {
        Refusal::WorkBoundExceeded { required, bound } => {
            assert_eq!(required, Some(8_386_560 * 40));
            assert_eq!(bound, MAX_PAIR_WORK);
        }
        other => panic!("{other:?}"),
    }
    assert_eq!(
        big.knows_after_removal(&q, &[0]).unwrap_err().code(),
        "work_bound_exceeded"
    );
    // Linear-time queries still run at the largest carrier.
    assert_eq!(big.class_count(), 4096);
    assert!(big.knows(&q).unwrap());
    assert_eq!(big.pq(4095).unwrap(), 4095);
    // A decision on such a state reports the refusal instead of a number.
    let mut s = state(big);
    s.decisions.push(NamedTable {
        name: "id".into(),
        table: q,
    });
    match &decision_statuses(&s).unwrap()[0].robustness {
        RobustnessReport::Refused { refusal } => assert_eq!(refusal.code(), "work_bound_exceeded"),
        other => panic!("{other:?}"),
    }
    // Just under the bound, 31 members at the largest carrier, the scan runs.
    let n = MAX_CARRIER_POINTS as u64;
    let thirty_one: Vec<Presentation> = (0..31u64)
        .map(|m| Presentation::new((0..n).map(|x| (x >> (m % 12)) & 1).collect()))
        .collect();
    let ok = Institution::new(Carrier::new((0..n).collect()).unwrap(), thirty_one).unwrap();
    assert!(ok.robustness(&Presentation::new(vec![3; 4096])).is_ok());
}
