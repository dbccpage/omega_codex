//! Falsifying relational tests (`NF-03`, `NF-04`, `NF-05`, `NF-06`, `NF-07`, `NF-27`).
//!
//! AuthorityEffect: None.

use normal_forms::relational::chase::{
    chase_join_dependency, tableau_cell_partition, ChaseOptions, ChaseStatus,
};
use normal_forms::relational::decomposition::{
    fagin_binary_split, heath_binary_split, is_dependency_preserving, is_lossless_decomposition,
    synthesize_3nf_bernstein,
};
use normal_forms::relational::schema::{
    attr_set, check_1nf, check_2nf, check_3nf, check_4nf, check_5nf, check_bcnf, check_eknf,
    compute_minimal_cover, FunctionalDependency, JoinDependency, MultivaluedDependency,
    RelationalError, RelationalSchema,
};
use normal_forms::relational::six_nf::{check_6nf, maximal_proper_components, SixNfVerdict};
use std::collections::{BTreeMap, BTreeSet};

fn fd(det: &str, dep: &str) -> FunctionalDependency {
    FunctionalDependency::from_str(det, dep).expect("valid fd")
}

fn mvd(det: &str, dep: &str) -> MultivaluedDependency {
    MultivaluedDependency::from_str(det, dep).expect("valid mvd")
}

#[test]
fn student_course_instructor_3nf_true_bcnf_false() {
    let heading = attr_set(["Student", "Course", "Instructor"]);
    let deps: BTreeSet<_> = [
        fd("Student,Course", "Instructor"),
        fd("Instructor", "Course"),
    ]
    .into_iter()
    .collect();
    let schema = RelationalSchema::new(heading.clone(), deps);

    assert!(check_3nf(&schema).holds, "Course is prime, so 3NF holds");
    assert!(!check_bcnf(&schema).holds, "Instructor is not a superkey, so BCNF fails");

    let synth = synthesize_3nf_bernstein(&schema);
    assert_eq!(is_lossless_decomposition(&schema, &synth), Ok(true));
    assert!(is_dependency_preserving(&schema, &synth));

    let (r1, r2) = heath_binary_split(&heading, &fd("Instructor", "Course")).expect("heath split");
    let bcnf_split = vec![r1, r2];
    assert_eq!(is_lossless_decomposition(&schema, &bcnf_split), Ok(true));
    assert!(
        !is_dependency_preserving(&schema, &bcnf_split),
        "BCNF binary split drops {{Student,Course}} -> Instructor"
    );
}

#[test]
fn nf1_nf2_nf3_bcnf_eknf_4nf_5nf_negative_controls() {
    // 1NF fails on non-atomic domain.
    let mut domains = BTreeMap::new();
    domains.insert("id".to_string(), "int".to_string());
    domains.insert("tags".to_string(), "array<text>".to_string());
    let bad_1nf = RelationalSchema::with_domains(attr_set(["id", "tags"]), BTreeSet::new(), domains);
    assert!(!check_1nf(&bad_1nf, None).holds);

    // 2NF fails on partial dependency A -> C with key {A, B}.
    let partial = RelationalSchema::new(
        attr_set(["A", "B", "C"]),
        [fd("A,B", "C"), fd("A", "C")].into_iter().collect(),
    );
    assert!(check_1nf(&partial, None).holds);
    assert!(!check_2nf(&partial).holds);
    assert!(!check_3nf(&partial).holds);

    // 3NF fails on transitive dependency A -> B, B -> C.
    let transitive = RelationalSchema::new(
        attr_set(["A", "B", "C"]),
        [fd("A", "B"), fd("B", "C")].into_iter().collect(),
    );
    assert!(check_2nf(&transitive).holds);
    assert!(!check_3nf(&transitive).holds);
    assert!(!check_bcnf(&transitive).holds);
    assert!(!check_eknf(&transitive).holds);

    // Clean BCNF implies 3NF and EKNF.
    let clean = RelationalSchema::new(
        attr_set(["A", "B"]),
        [fd("A", "B")].into_iter().collect(),
    );
    assert!(check_bcnf(&clean).holds);
    assert!(check_3nf(&clean).holds);
    assert!(check_eknf(&clean).holds);

    // 4NF rejects non-superkey MVD on all-key schema.
    let all_key = RelationalSchema::new(attr_set(["Course", "Teacher", "Book"]), BTreeSet::new());
    assert!(check_bcnf(&all_key).holds);
    let bad_mvd = [mvd("Course", "Teacher")];
    assert!(
        !check_4nf(&all_key, &bad_mvd).expect("4nf check").holds,
        "Course ->> Teacher violates 4NF"
    );
    assert!(check_4nf(&all_key, &[mvd("Course,Teacher", "Book")])
        .expect("trivial 4nf")
        .holds);

    // 5NF rejects cyclic JD *(AB, BC, CA) when not implied by keys.
    let h3 = attr_set(["A", "B", "C"]);
    let cyclic = JoinDependency::new(
        h3.clone(),
        vec![attr_set(["A", "B"]), attr_set(["B", "C"]), attr_set(["C", "A"])],
    )
    .expect("valid jd");
    let no_fd = RelationalSchema::new(h3.clone(), BTreeSet::new());
    assert!(!check_5nf(&no_fd, std::slice::from_ref(&cyclic)).expect("5nf").holds);

    // With A as a candidate key, *(AB, BC, CA) is implied by keys.
    let key_a = RelationalSchema::new(h3, [fd("A", "B,C")].into_iter().collect());
    assert!(check_5nf(&key_a, &[cyclic]).expect("5nf with key").holds);
}

#[test]
fn lossy_join_rejected_and_heath_fagin_splits_reconstruct_losslessly() {
    let heading = attr_set(["A", "B", "C"]);
    let fds: BTreeSet<_> = [fd("A", "B")].into_iter().collect();
    let schema = RelationalSchema::new(heading.clone(), fds);

    // Lossy split: [A, C] and [B, C] joined on C loses A -> B link.
    let lossy = vec![attr_set(["A", "C"]), attr_set(["B", "C"])];
    assert_eq!(is_lossless_decomposition(&schema, &lossy), Ok(false));
    let chase_lossy = chase_join_dependency(
        &heading,
        &schema.dependency_list(),
        &lossy,
        &ChaseOptions::full(),
    )
    .expect("chase lossy");
    assert_eq!(chase_lossy.status, ChaseStatus::Reject);
    assert!(chase_lossy.spurious_tuple_witness.is_some());

    // Heath split: [A, B] and [A, C].
    let (h1, h2) = heath_binary_split(&heading, &fd("A", "B")).expect("heath");
    assert_eq!(h1, attr_set(["A", "B"]));
    assert_eq!(h2, attr_set(["A", "C"]));
    assert_eq!(is_lossless_decomposition(&schema, &[h1, h2]), Ok(true));

    // Fagin split: (X ∪ Y, X ∪ (H \ (X ∪ Y))).
    let h4 = attr_set(["A", "B", "C", "D"]);
    let (f1, f2) = fagin_binary_split(&h4, &mvd("A", "B")).expect("fagin");
    assert_eq!(f1, attr_set(["A", "B"]));
    assert_eq!(f2, attr_set(["A", "C", "D"]));
    assert_eq!(
        fagin_binary_split(&h4, &mvd("A", "Z")),
        Err(RelationalError::OutOfHeadingAttributes {
            attrs: attr_set(["Z"]),
            heading: h4,
        })
    );
}

#[test]
fn minimal_cover_and_chase_confluence_with_early_exit_false() {
    let redundant = vec![
        fd("A", "B,C"),
        fd("A,B", "C"),
        fd("B", "C"),
        fd("A", "A"),
    ];
    let cover = compute_minimal_cover(&redundant);
    assert_eq!(cover, vec![fd("A", "B"), fd("B", "C")]);

    let heading = attr_set(["A", "B", "C", "D"]);
    let comps = vec![attr_set(["A", "B"]), attr_set(["B", "C"]), attr_set(["C", "D"])];
    let f1 = fd("A", "B");
    let f2 = fd("B", "C");
    let f3 = fd("C", "D");
    let perms = [
        [&f1, &f2, &f3],
        [&f1, &f3, &f2],
        [&f2, &f1, &f3],
        [&f2, &f3, &f1],
        [&f3, &f1, &f2],
        [&f3, &f2, &f1],
    ];

    let mut expected_partition = None;
    let mut expected_implied = None;
    for perm in perms {
        let deps: Vec<_> = perm.into_iter().cloned().collect();
        let res = chase_join_dependency(&heading, &deps, &comps, &ChaseOptions::full())
            .expect("chase perm");
        let part = tableau_cell_partition(&res.final_tableau, &res.heading);
        match (&expected_partition, expected_implied) {
            (None, None) => {
                expected_partition = Some(part);
                expected_implied = Some(res.is_implied);
            }
            (Some(exp_p), Some(exp_i)) => {
                assert_eq!(part, *exp_p, "full fixpoint partition must be permutation-invariant");
                assert_eq!(res.is_implied, exp_i);
            }
            _ => unreachable!(),
        }
    }

    // Zero budget yields BudgetUnknown, never false non-implication.
    let zero_budget = ChaseOptions {
        candidate_keys: None,
        max_iterations: 0,
        early_exit: false,
    };
    let unknown = chase_join_dependency(&heading, &[f1, f2, f3], &comps, &zero_budget)
        .expect("zero budget");
    assert_eq!(unknown.status, ChaseStatus::BudgetUnknown);
    assert_eq!(unknown.is_implied, None);
}

#[test]
fn six_nf_heading_mismatch_maximal_proper_and_subsingleton_boundary() {
    let h2 = attr_set(["A", "B"]);
    let empty_h2 = RelationalSchema::new(h2.clone(), BTreeSet::new());

    // Mismatched JD heading refused.
    let wrong_jd = JoinDependency::new(
        attr_set(["A", "C"]),
        vec![attr_set(["A"]), attr_set(["C"])],
    )
    .expect("jd");
    assert!(matches!(
        check_6nf(&empty_h2, &[wrong_jd], None),
        Err(RelationalError::HeadingMismatch { .. })
    ));

    // Subsingleton domains force maximal-proper JD losslessness (mirrors unit_finite_empty_fds_not_sixNF).
    let mut unit_sizes = BTreeMap::new();
    unit_sizes.insert("A".to_string(), 1);
    unit_sizes.insert("B".to_string(), 1);
    assert!(matches!(
        check_6nf(&empty_h2, &[], Some(&unit_sizes)),
        Ok(SixNfVerdict::Violated { .. })
    ));

    // Faithful 2-element domains preserve 6NF with empty FDs.
    let mut two_sizes = BTreeMap::new();
    two_sizes.insert("A".to_string(), 2);
    two_sizes.insert("B".to_string(), 2);
    assert_eq!(check_6nf(&empty_h2, &[], Some(&two_sizes)), Ok(SixNfVerdict::Holds));

    // Maximal-proper reduction on R(K, A, B) with K -> A, K -> B fails 6NF.
    let h3 = attr_set(["K", "A", "B"]);
    assert_eq!(maximal_proper_components(&h3).len(), 3);
    let reducible = RelationalSchema::new(
        h3,
        [fd("K", "A"), fd("K", "B")].into_iter().collect(),
    );
    assert!(matches!(
        check_6nf(&reducible, &[], None),
        Ok(SixNfVerdict::Violated { .. })
    ));

    // Binary irreducible R(K, A) with K -> A holds in 6NF.
    let irred = RelationalSchema::new(
        attr_set(["K", "A"]),
        [fd("K", "A")].into_iter().collect(),
    );
    assert_eq!(check_6nf(&irred, &[], None), Ok(SixNfVerdict::Holds));
}
