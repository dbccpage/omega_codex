//! Replay of `tests/test_relational_properties.py`, plus exhaustive property loops.
//!
//! The Python test draws 150 random schemas per seed from `random.Random`;
//! those schemas (and, for the chase test, the drawn components) were produced
//! by running the Python generator itself (`python3 -I`, commit 17a9adf) and
//! are pinned below with the Python outputs for candidate keys, Bernstein
//! synthesis, the BCNF tree and the chase verdict. Each Rust test runs the same
//! brute-force checks as the Python test and also matches the Python outputs.

use std::collections::BTreeMap;

use normal_forms::domain::relational::{
    attr_set, chase_join_dependency, check_3nf, check_bcnf, compute_attribute_closure, compute_minimal_cover,
    AttrSet, ChaseOptions, FunctionalDependency, RelationalSchema,
};
use normal_forms::domain::relational_advanced::{
    decompose_bcnf_tree, project_functional_dependencies, synthesize_3nf_bernstein,
};
use normal_forms::domain::relational_extensions::{verify_armstrong_closure_axioms, verify_candidate_keys_antichain};
use normal_forms::domain::relational::{
    chase_join_dependency_confluence, check_dependency_preservation, check_lossless_decomposition,
    evaluate_join_dependency_on_relation, JoinDependency,
};
use serde_json::Value;

type Row = BTreeMap<String, String>;

fn strs(v: &Value) -> Vec<String> {
    v.as_array().unwrap().iter().map(|s| s.as_str().unwrap().to_string()).collect()
}

fn schema_of(case: &Value) -> RelationalSchema {
    let attrs = attr_set(strs(&case["attrs"]));
    let fds = case["fds"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| FunctionalDependency::new(attr_set(strs(&p[0])), attr_set(strs(&p[1]))).unwrap())
        .collect();
    RelationalSchema::new(attrs, fds)
}

fn subsets(attrs: &[String]) -> Vec<AttrSet> {
    (0..1u32 << attrs.len())
        .map(|m| attrs.iter().enumerate().filter(|(i, _)| m >> i & 1 == 1).map(|(_, a)| a.clone()).collect())
        .collect()
}

/// X+ by checking every Boolean valuation that satisfies F (as `_brute_force_closure`).
fn brute_force_closure(attrs: &[String], seed: &AttrSet, fds: &[FunctionalDependency]) -> AttrSet {
    let mut in_closure: AttrSet = attrs.iter().cloned().collect();
    for ones in subsets(attrs) {
        if !seed.is_subset(&ones) {
            continue;
        }
        let satisfies = fds.iter().all(|fd| !fd.determinant.is_subset(&ones) || fd.dependent.is_subset(&ones));
        if satisfies {
            in_closure = in_closure.intersection(&ones).cloned().collect();
        }
    }
    in_closure
}

fn brute_force_keys(attrs: &[String], fds: &[FunctionalDependency]) -> Vec<AttrSet> {
    let all: AttrSet = attrs.iter().cloned().collect();
    let supers: Vec<AttrSet> =
        subsets(attrs).into_iter().filter(|s| !s.is_empty() && brute_force_closure(attrs, s, fds) == all).collect();
    let mut keys: Vec<AttrSet> =
        supers.iter().filter(|s| !supers.iter().any(|o| o.is_subset(s) && o != *s)).cloned().collect();
    keys.sort();
    keys
}

fn project(rows: &[Row], comp: &AttrSet) -> Vec<Row> {
    let mut out: Vec<Row> = Vec::new();
    for r in rows {
        let p: Row = comp.iter().map(|c| (c.clone(), r[c].clone())).collect();
        if !out.contains(&p) {
            out.push(p);
        }
    }
    out
}

fn natural_join(left: &[Row], right: &[Row]) -> Vec<Row> {
    let mut out: Vec<Row> = Vec::new();
    for a in left {
        for b in right {
            if a.keys().filter(|k| b.contains_key(*k)).all(|k| a[k] == b[k]) {
                let mut m = a.clone();
                m.extend(b.iter().map(|(k, v)| (k.clone(), v.clone())));
                if !out.contains(&m) {
                    out.push(m);
                }
            }
        }
    }
    out
}

fn join_all(rows: &[Row], comps: &[AttrSet]) -> Vec<Row> {
    let mut acc = project(rows, &comps[0]);
    for c in &comps[1..] {
        acc = natural_join(&acc, &project(rows, c));
    }
    acc
}

fn satisfies_fds(rows: &[Row], fds: &[FunctionalDependency]) -> bool {
    fds.iter().all(|fd| {
        (0..rows.len()).all(|i| {
            (i + 1..rows.len()).all(|j| {
                !fd.determinant.iter().all(|c| rows[i][c] == rows[j][c])
                    || fd.dependent.iter().all(|c| rows[i][c] == rows[j][c])
            })
        })
    })
}

fn pinned() -> Value {
    serde_json::from_str(PINNED).unwrap()
}

#[test]
fn six_nf_rejects_fd_implied_join_beyond_trivial_cover() {
    let heading = attr_set(["A", "B", "C"]);
    let schema = RelationalSchema::new(
        heading.clone(),
        [("A", "B"), ("A", "C")]
            .into_iter()
            .map(|(left, right)| FunctionalDependency::from_str(left, right).unwrap())
            .collect(),
    );
    let trivial = JoinDependency::new(heading.clone(), vec![heading.clone(), heading.clone()]).unwrap();
    let (holds, reason) = normal_forms::domain::check_6nf(&schema, Some(&[trivial]));

    assert!(!holds, "trivial supplied JD must not hide the FD-implied *[AB, AC]");
    let witness = JoinDependency::new(heading, vec![attr_set(["A", "B"]), attr_set(["A", "C"])]).unwrap();
    assert!(reason.unwrap().contains(&witness.to_string()));

    for missing in [None, Some([].as_slice())] {
        let (holds, reason) = normal_forms::domain::check_6nf(&schema, missing);
        assert!(!holds);
        assert!(reason.unwrap().contains("SCREEN_NOT_DECISION"));
    }
}

#[test]
fn six_nf_explicit_fd_theory_reports_holds_incomplete_and_budget_unknown() {
    use normal_forms::domain::{check_6nf_with_theory, SixNfDecision, SixNfTheory};

    for (attrs, determinant, dependent) in [
        (vec!["A", "B"], "A", "B"),
        (vec!["A", "B", "C"], "A,B", "C"),
    ] {
        let heading = attr_set(attrs);
        let schema = RelationalSchema::new(
            heading.clone(),
            [FunctionalDependency::from_str(determinant, dependent).unwrap()].into_iter().collect(),
        );
        let complete = SixNfTheory::FunctionalDependenciesOnly;
        let trivial = JoinDependency::new(heading.clone(), vec![heading.clone(), heading]).unwrap();

        assert_eq!(check_6nf_with_theory(&schema, complete, 1000).unwrap(), SixNfDecision::Holds);
        assert_eq!(check_6nf_with_theory(&schema, complete, 0).unwrap(), SixNfDecision::BudgetUnknown);
        assert_eq!(
            check_6nf_with_theory(&schema, SixNfTheory::PartialJoinDependencies(&[trivial]), 1000).unwrap(),
            SixNfDecision::IncompleteTheory,
        );
    }
}

#[test]
fn six_nf_checks_declared_join_dependency_heading() {
    use normal_forms::domain::{check_6nf_with_theory, SixNfDecision, SixNfTheory};

    let heading = attr_set(["A", "B", "C"]);
    let schema = RelationalSchema::new(heading.clone(), Default::default());
    let asserted = JoinDependency::new(heading, vec![attr_set(["A", "B"]), attr_set(["B", "C"])]).unwrap();
    assert_eq!(
        check_6nf_with_theory(&schema, SixNfTheory::PartialJoinDependencies(std::slice::from_ref(&asserted)), 0)
            .unwrap(),
        SixNfDecision::Violated(asserted),
    );

    let wrong_heading = JoinDependency::new(attr_set(["A", "B"]), vec![attr_set(["A"]), attr_set(["B"])]).unwrap();
    assert!(
        check_6nf_with_theory(&schema, SixNfTheory::PartialJoinDependencies(&[wrong_heading]), 1000).is_err()
    );

    let malformed_fd = FunctionalDependency::from_str("Z", "B").unwrap();
    let malformed_schema = RelationalSchema::new(schema.attributes, [malformed_fd].into_iter().collect());
    assert!(check_6nf_with_theory(&malformed_schema, SixNfTheory::FunctionalDependenciesOnly, 1000).is_err());
}

#[test]
fn sknf_rejects_non_bcnf_schema_with_empty_join_dependencies() {
    let schema = RelationalSchema::new(
        attr_set(["A", "B", "C"]),
        [FunctionalDependency::from_str("B", "C").unwrap()].into_iter().collect(),
    );
    assert_eq!(schema.candidate_keys(), vec![attr_set(["A", "B"])]);
    assert!(!check_bcnf(&schema).0);

    let (holds, reason) = normal_forms::domain::check_sknf(&schema, &[]);
    assert!(!holds, "empty JD list must not hide the non-superkey dependency B -> C");
    assert!(reason.unwrap().contains("SKNF requires BCNF"));
}

#[test]
fn sknf_requires_explicit_complete_fd_theory() {
    use normal_forms::domain::{check_sknf, check_sknf_with_theory, SknfDecision, SknfTheory};

    let heading = attr_set(["A", "B", "C"]);
    let schema = RelationalSchema::new(
        heading.clone(),
        [FunctionalDependency::from_str("A", "B,C").unwrap()].into_iter().collect(),
    );
    let implied = JoinDependency::new(
        heading.clone(),
        vec![attr_set(["A", "B"]), attr_set(["A", "C"])],
    ).unwrap();
    let chase = chase_join_dependency(
        &heading, &schema.dependency_list(), &implied.components, &ChaseOptions::default(),
    ).unwrap();
    assert_eq!(chase.is_implied, Some(true));
    assert_eq!(
        check_sknf_with_theory(&schema, SknfTheory::FunctionalDependenciesOnly).unwrap(),
        SknfDecision::Holds,
    );
    for declared in [&[][..], std::slice::from_ref(&implied)] {
        assert_eq!(
            check_sknf_with_theory(&schema, SknfTheory::PartialJoinDependencies(declared)).unwrap(),
            SknfDecision::IncompleteTheory,
        );
        let (holds, reason) = check_sknf(&schema, declared);
        assert!(!holds);
        assert!(reason.unwrap().contains("SKNF_SCREEN_NOT_DECISION"));
    }

    let no_dependencies = RelationalSchema::new(heading.clone(), Default::default());
    assert_eq!(
        check_sknf_with_theory(&no_dependencies, SknfTheory::FunctionalDependenciesOnly).unwrap(),
        SknfDecision::Holds,
    );
    let non_bcnf = RelationalSchema::new(
        heading,
        [FunctionalDependency::from_str("B", "C").unwrap()].into_iter().collect(),
    );
    assert!(matches!(
        check_sknf_with_theory(&non_bcnf, SknfTheory::FunctionalDependenciesOnly).unwrap(),
        SknfDecision::RequiresBcnf(_),
    ));
}

#[test]
fn sknf_does_not_refute_an_unchecked_irreducibility_claim() {
    use normal_forms::domain::{check_sknf_with_theory, SknfDecision, SknfTheory};

    let heading = attr_set(["A", "B", "C"]);
    let schema = RelationalSchema::new(
        heading.clone(),
        [FunctionalDependency::from_str("A", "B,C").unwrap()].into_iter().collect(),
    );
    let components = vec![attr_set(["A", "B"]), attr_set(["A", "C"]), attr_set(["B", "C"])];
    assert!(!schema.is_superkey(&components[2]));
    for cover in [components.as_slice(), &components[..2]] {
        assert_eq!(
            chase_join_dependency(&heading, &schema.dependency_list(), cover, &ChaseOptions::default())
                .unwrap().is_implied,
            Some(true),
        );
    }
    let redundant = JoinDependency::new(heading.clone(), components.clone()).unwrap();
    assert_eq!(
        check_sknf_with_theory(
            &schema, SknfTheory::PartialJoinDependencies(std::slice::from_ref(&redundant)),
        ).unwrap(),
        SknfDecision::IncompleteTheory,
    );

    let pair_keys = RelationalSchema::new(
        heading.clone(),
        [("A,B", "C"), ("A,C", "B"), ("B,C", "A")]
            .into_iter()
            .map(|(left, right)| FunctionalDependency::from_str(left, right).unwrap())
            .collect(),
    );
    assert!(components.iter().all(|component| pair_keys.is_superkey(component)));
    assert_eq!(
        normal_forms::domain::relational::is_5nf_implied_by_keys(
            &heading, &pair_keys.candidate_keys(), &components,
        ).unwrap(),
        Some(false),
    );
    assert_eq!(
        check_sknf_with_theory(&pair_keys, SknfTheory::PartialJoinDependencies(&[redundant])).unwrap(),
        SknfDecision::IncompleteTheory,
    );
}

#[test]
fn sknf_validates_dependency_carriers() {
    use normal_forms::domain::{check_sknf_with_theory, SknfTheory};

    let heading = attr_set(["A", "B", "C"]);
    let schema = RelationalSchema::new(heading.clone(), Default::default());
    let wrong_heading = JoinDependency::new(
        attr_set(["A", "B"]), vec![attr_set(["A"]), attr_set(["B"])],
    ).unwrap();
    let wrong_arity = JoinDependency { heading: heading.clone(), components: vec![heading.clone()] };
    let wrong_cover = JoinDependency {
        heading: heading.clone(),
        components: vec![attr_set(["A"]), attr_set(["B"])],
    };
    for invalid in [wrong_heading, wrong_arity, wrong_cover] {
        assert!(check_sknf_with_theory(&schema, SknfTheory::PartialJoinDependencies(&[invalid])).is_err());
    }
    for (left, right) in [("Z", "B"), ("A", "Z")] {
        let schema = RelationalSchema::new(
            heading.clone(),
            [FunctionalDependency::from_str(left, right).unwrap()].into_iter().collect(),
        );
        assert!(check_sknf_with_theory(&schema, SknfTheory::FunctionalDependenciesOnly).is_err());
    }
    let empty = RelationalSchema::new(AttrSet::new(), Default::default());
    assert!(check_sknf_with_theory(&empty, SknfTheory::FunctionalDependenciesOnly).is_err());
}

#[test]
fn five_nf_propagates_chase_budget_unknown() {
    use normal_forms::domain::relational::{check_5nf_with_budget, FiveNfDecision};

    let heading = attr_set(["A", "B", "C"]);
    let schema = RelationalSchema::new(
        heading.clone(),
        [FunctionalDependency::from_str("A", "B,C").unwrap()].into_iter().collect(),
    );
    let jd = JoinDependency::new(
        heading,
        vec![attr_set(["A", "B"]), attr_set(["A", "C"])],
    ).unwrap();
    let decision = check_5nf_with_budget(&schema, std::slice::from_ref(&jd), &[], 0).unwrap();
    match decision {
        FiveNfDecision::BudgetUnknown { dependency, chase } => {
            assert_eq!(dependency, jd);
            assert_eq!(chase.is_implied, None);
            assert_eq!(chase.status, "BudgetUnknown");
            assert!(chase.distinguished_row_index.is_none());
            assert!(chase.spurious_tuple_witness.is_none());
        }
        other => panic!("R3: exhausted key chase must propagate BudgetUnknown, got {other:?}"),
    }
}

#[test]
fn five_nf_preserves_completed_chase_decisions() {
    use normal_forms::domain::{check_5nf, check_5nf_with_budget, FiveNfDecision};

    let heading = attr_set(["A", "B", "C"]);
    let schema = RelationalSchema::new(
        heading.clone(),
        [FunctionalDependency::from_str("A", "B,C").unwrap()].into_iter().collect(),
    );
    let implied = JoinDependency::new(
        heading.clone(), vec![attr_set(["A", "B"]), attr_set(["A", "C"])],
    ).unwrap();
    assert_eq!(
        check_5nf_with_budget(&schema, std::slice::from_ref(&implied), &[], 1).unwrap(),
        FiveNfDecision::DeclaredJdsImplied,
    );
    assert_eq!(check_5nf(&schema, &[implied], &[]).unwrap(), (true, None));

    let pair_keys = RelationalSchema::new(
        heading.clone(),
        [("A,B", "C"), ("A,C", "B"), ("B,C", "A")]
            .into_iter()
            .map(|(left, right)| FunctionalDependency::from_str(left, right).unwrap())
            .collect(),
    );
    let non_implied = JoinDependency::new(
        heading,
        vec![attr_set(["A", "B"]), attr_set(["A", "C"]), attr_set(["B", "C"])],
    ).unwrap();
    assert!(matches!(
        check_5nf_with_budget(&pair_keys, std::slice::from_ref(&non_implied), &[], 0).unwrap(),
        FiveNfDecision::BudgetUnknown { .. },
    ));
    let decision = check_5nf_with_budget(&pair_keys, std::slice::from_ref(&non_implied), &[], 1).unwrap();
    match decision {
        FiveNfDecision::JoinDependencyViolation { dependency, chase } => {
            assert_eq!(dependency, non_implied);
            assert_eq!(chase.is_implied, Some(false));
            assert_eq!(chase.status, "Reject");
            let witness = chase.spurious_tuple_witness.unwrap();
            assert!(satisfies_fds(&chase.final_tableau, &pair_keys.dependency_list()));
            assert!(!chase.final_tableau.contains(&witness));
            assert!(join_all(&chase.final_tableau, &dependency.components).contains(&witness));
        }
        other => panic!("completed non-implication must retain its counterexample, got {other:?}"),
    }
    let (holds, reason) = check_5nf(&pair_keys, &[non_implied], &[]).unwrap();
    assert!(!holds);
    assert!(reason.unwrap().contains("not logically implied"));
}

#[test]
fn five_nf_keeps_prerequisites_and_trivial_jds_outside_budget_search() {
    use normal_forms::domain::{check_5nf_with_budget, FiveNfDecision};

    let heading = attr_set(["A", "B", "C"]);
    let schema = RelationalSchema::new(heading.clone(), Default::default());
    let trivial = JoinDependency::new(heading.clone(), vec![heading.clone(), attr_set(["A"])]).unwrap();
    assert_eq!(
        check_5nf_with_budget(&schema, &[trivial], &[], 0).unwrap(),
        FiveNfDecision::DeclaredJdsImplied,
    );
    let non_bcnf = RelationalSchema::new(
        heading.clone(),
        [FunctionalDependency::from_str("B", "C").unwrap()].into_iter().collect(),
    );
    assert!(matches!(
        check_5nf_with_budget(&non_bcnf, &[], &[], 0).unwrap(),
        FiveNfDecision::Requires4nf(_),
    ));
    let mvd = normal_forms::domain::MultivaluedDependency::from_str("A", "B");
    assert!(matches!(
        check_5nf_with_budget(&schema, &[], &[mvd], 0).unwrap(),
        FiveNfDecision::Requires4nf(_),
    ));
    let malformed = JoinDependency::new(
        attr_set(["A", "B"]), vec![attr_set(["A"]), attr_set(["B"])],
    ).unwrap();
    assert!(check_5nf_with_budget(&schema, &[malformed], &[], 0).is_err());
}


#[test]
fn closure_and_candidate_keys_match_brute_force() {
    let data = pinned();
    let cases = data["closure"].as_array().unwrap();
    assert_eq!(cases.len(), 150);
    for (it, case) in cases.iter().enumerate() {
        let schema = schema_of(case);
        let attrs: Vec<String> = schema.attributes.iter().cloned().collect();
        let fds = schema.dependency_list();
        for s in subsets(&attrs) {
            assert_eq!(compute_attribute_closure(&s, &fds), brute_force_closure(&attrs, &s, &fds), "iter {it} {s:?}");
        }
        let mut got = schema.candidate_keys();
        got.sort();
        assert_eq!(got, brute_force_keys(&attrs, &fds), "iter {it}");
        let python: Vec<AttrSet> = case["keys"].as_array().unwrap().iter().map(|k| attr_set(strs(k))).collect();
        assert_eq!(got, python, "iter {it}: Python candidate keys");
    }
}

#[test]
fn synthesis_3nf_is_dependency_preserving_and_lossless() {
    let data = pinned();
    let cases = data["bernstein"].as_array().unwrap();
    assert_eq!(cases.len(), 150);
    for (it, case) in cases.iter().enumerate() {
        let schema = schema_of(case);
        let decomp = synthesize_3nf_bernstein(&schema);
        let python: Vec<AttrSet> = case["bernstein"].as_array().unwrap().iter().map(|k| attr_set(strs(k))).collect();
        assert_eq!(decomp, python, "iter {it}: Python decomposition");
        assert!(!decomp.is_empty());
        let union: AttrSet = decomp.iter().flatten().cloned().collect();
        assert_eq!(union, schema.attributes);
        let deps = schema.dependency_list();
        let projected: Vec<FunctionalDependency> =
            decomp.iter().flat_map(|c| project_functional_dependencies(&deps, c)).collect();
        for fd in &schema.dependencies {
            assert!(fd.dependent.is_subset(&compute_attribute_closure(&fd.determinant, &projected)), "iter {it}: lost {fd}");
        }
        if decomp.len() >= 2 {
            let chase = chase_join_dependency(&schema.attributes, &deps, &decomp, &ChaseOptions::default()).unwrap();
            assert_eq!(chase.is_implied, Some(true), "iter {it}: {chase}");
            let row = &chase.final_tableau[chase.distinguished_row_index.unwrap()];
            assert!(schema.attributes.iter().all(|a| row[a] == format!("a_{a}")));
        }
    }
}

#[test]
fn bcnf_decomposition_is_lossless_and_in_bcnf() {
    let data = pinned();
    let cases = data["bcnf"].as_array().unwrap();
    assert_eq!(cases.len(), 150);
    for (it, case) in cases.iter().enumerate() {
        let schema = schema_of(case);
        let leaves = decompose_bcnf_tree(&schema);
        let python: Vec<AttrSet> = case["leaves"].as_array().unwrap().iter().map(|k| attr_set(strs(k))).collect();
        let got: Vec<AttrSet> = leaves.iter().map(|l| l.attributes.clone()).collect();
        assert_eq!(got, python, "iter {it}: Python leaves");
        let union: AttrSet = got.iter().flatten().cloned().collect();
        assert_eq!(union, schema.attributes);
        for leaf in &leaves {
            let (ok, reason) = check_bcnf(leaf);
            assert!(ok, "iter {it}: {reason:?}");
        }
        if leaves.len() >= 2 {
            let chase =
                chase_join_dependency(&schema.attributes, &schema.dependency_list(), &got, &ChaseOptions::default()).unwrap();
            assert_eq!(chase.is_implied, Some(true), "iter {it}");
            assert!(chase.distinguished_row_index.is_some());
        }
    }
}

#[test]
fn chase_verdict_agrees_with_natural_join_and_spurious_tuple_witness() {
    let data = pinned();
    let cases = data["chase"].as_array().unwrap();
    let (mut lossy, mut lossless) = (0, 0);
    for (it, case) in cases.iter().enumerate() {
        let schema = schema_of(case);
        let attrs: Vec<String> = schema.attributes.iter().cloned().collect();
        let comps: Vec<AttrSet> = case["components"].as_array().unwrap().iter().map(|c| attr_set(strs(c))).collect();
        let deps = schema.dependency_list();
        let chase = chase_join_dependency(&schema.attributes, &deps, &comps, &ChaseOptions::default()).unwrap();
        assert_eq!(chase.is_implied, case["implied"].as_bool(), "iter {it}: Python verdict");
        let final_rows: Vec<Row> = chase.final_tableau.clone();
        let joined = join_all(&final_rows, &comps);
        match chase.is_implied {
            Some(false) => {
                lossy += 1;
                assert!(satisfies_fds(&final_rows, &deps), "iter {it}");
                let witness = chase.spurious_tuple_witness.clone().expect("lossy chase returns a witness");
                assert!(!final_rows.contains(&witness), "iter {it}");
                assert!(joined.contains(&witness), "iter {it}");
                // The relation-level evaluator agrees: the tableau is a lossy instance.
                let jd = JoinDependency::new(schema.attributes.clone(), comps.clone()).unwrap();
                let (ok, n, spurious) = evaluate_join_dependency_on_relation(&final_rows, &jd);
                assert!(!ok && n >= 1, "iter {it}");
                let w: BTreeMap<String, Option<String>> = witness.iter().map(|(k, v)| (k.clone(), Some(v.clone()))).collect();
                assert!(spurious.contains(&w), "iter {it}");
                assert!(!check_lossless_decomposition(&schema, &comps).unwrap().0);
            }
            Some(true) => {
                lossless += 1;
                assert!(chase.spurious_tuple_witness.is_none());
                let dist: Row = attrs.iter().map(|a| (a.clone(), format!("a_{a}"))).collect();
                assert!(final_rows.contains(&dist));
                let full = chase_join_dependency(&schema.attributes, &deps, &comps, &ChaseOptions::full()).unwrap();
                let all: AttrSet = schema.attributes.clone();
                let instance = project(&full.final_tableau, &all);
                assert!(satisfies_fds(&instance, &deps), "iter {it}");
                let rejoined = join_all(&instance, &comps);
                assert!(rejoined.len() == instance.len() && rejoined.iter().all(|r| instance.contains(r)), "iter {it}");
                assert!(check_lossless_decomposition(&schema, &comps).unwrap().0);
            }
            None => panic!("iter {it}: budget exhausted"),
        }
    }
    assert!(lossy >= 10, "lossy {lossy}");
    assert!(lossless >= 10, "lossless {lossless}");
    assert_eq!((lossy, lossless), (62, 17));
}

/// Every FD over a 3-attribute heading, then every set of at most two of them.
fn small_fd_sets() -> Vec<Vec<FunctionalDependency>> {
    let attrs = ["A", "B", "C"].map(String::from);
    let nonempty: Vec<AttrSet> = subsets(&attrs).into_iter().filter(|s| !s.is_empty()).collect();
    let mut all = Vec::new();
    for d in &nonempty {
        for y in &nonempty {
            all.push(FunctionalDependency::new(d.clone(), y.clone()).unwrap());
        }
    }
    let mut sets = vec![vec![]];
    for i in 0..all.len() {
        sets.push(vec![all[i].clone()]);
        for j in i + 1..all.len() {
            sets.push(vec![all[i].clone(), all[j].clone()]);
        }
    }
    sets
}

#[test]
fn exhaustive_closure_axioms_keys_and_minimal_cover() {
    let attrs = ["A", "B", "C"].map(String::from);
    let heading: AttrSet = attrs.iter().cloned().collect();
    let sets = small_fd_sets();
    assert_eq!(sets.len(), 1 + 49 + 49 * 48 / 2);
    for fds in &sets {
        let ax = verify_armstrong_closure_axioms(&heading, fds);
        assert!(ax.all_satisfied, "{fds:?}");
        let schema = RelationalSchema::new(heading.clone(), fds.iter().cloned().collect());
        let (ok, defects) = verify_candidate_keys_antichain(&schema);
        assert!(ok, "{defects:?}");
        assert_eq!(
            { let mut k = schema.candidate_keys(); k.sort(); k },
            brute_force_keys(&attrs, fds)
        );
        let cover = compute_minimal_cover(fds);
        for s in subsets(&attrs) {
            assert_eq!(compute_attribute_closure(&s, &cover), compute_attribute_closure(&s, fds), "{fds:?}");
        }
        for (i, fd) in cover.iter().enumerate() {
            assert_eq!(fd.dependent.len(), 1);
            assert!(!fd.is_trivial());
            let others: Vec<FunctionalDependency> =
                cover.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, f)| f.clone()).collect();
            assert!(!fd.dependent.is_subset(&compute_attribute_closure(&fd.determinant, &others)), "redundant {fd}");
        }
    }
}

#[test]
fn exhaustive_decompositions_and_chase_confluence() {
    let heading = attr_set(["A", "B", "C"]);
    let splits = [
        vec![attr_set(["A", "B"]), attr_set(["B", "C"])],
        vec![attr_set(["A", "B"]), attr_set(["A", "C"])],
        vec![attr_set(["A", "C"]), attr_set(["B", "C"])],
        vec![attr_set(["A"]), attr_set(["B", "C"])],
    ];
    for fds in small_fd_sets() {
        let schema = RelationalSchema::new(heading.clone(), fds.iter().cloned().collect());
        // Bernstein pieces are lossless, preserving, and each piece is 3NF under its projection.
        let pieces = synthesize_3nf_bernstein(&schema);
        assert!(check_dependency_preservation(&schema, &pieces).0, "{fds:?}");
        assert!(check_lossless_decomposition(&schema, &pieces).unwrap().0, "{fds:?}");
        for p in &pieces {
            let sub = RelationalSchema::new(p.clone(), project_functional_dependencies(&fds, p).into_iter().collect());
            assert!(check_3nf(&sub).0, "{fds:?} piece {p:?}");
        }
        for leaf in decompose_bcnf_tree(&schema) {
            assert!(check_bcnf(&leaf).0);
        }
        // Confluence: every order of applying the FDs ends in the same verdict and cell partition.
        for comps in &splits {
            let (confluent, n, parts) = chase_join_dependency_confluence(&heading, &fds, comps, None, None).unwrap();
            assert!(confluent, "{fds:?} {comps:?}");
            assert_eq!(n, (1..=fds.len()).product::<usize>());
            assert_eq!(parts.len(), n);
        }
    }
}

const PINNED: &str = r##"
{"closure": [{"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B"], ["A", "C"]], [["C"], ["B"]]], "keys": [["B"], ["C"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "C"], ["B", "D"]], [["D"], ["B"]], [["E"], ["A"]]], "keys": [["C", "E"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["B", "C"]], [["A"], ["D"]], [["A", "C", "D", "E"], ["B"]]], "keys": [["A", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["F"], ["E"]]], "keys": [["A", "B", "C", "D", "F"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "C", "F"], ["B"]], [["C", "D", "E"], ["A", "F"]], [["D", "F"], ["B", "C"]]], "keys": [["C", "D", "E"], ["D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["C", "D", "E", "F"], ["A", "B"]], [["F"], ["E"]]], "keys": [["C", "D", "F"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "D", "F"], ["E"]], [["A", "B", "C", "E", "F"], ["D"]], [["A", "D", "F"], ["B", "E"]]], "keys": [["A", "B", "C", "E", "F"], ["A", "C", "D", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "D"], ["B", "C"]], [["B", "C"], ["A", "D"]], [["B", "C", "D"], ["A"]]], "keys": [["A", "D"], ["B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "D", "E", "F"], ["C"]]], "keys": [["A", "B", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["B", "C"]], [["A", "B", "C"], ["D"]], [["A", "B", "C", "D"], ["E"]], [["A", "B", "D"], ["E"]], [["A", "D", "E"], ["B"]], [["B", "E"], ["A", "D"]]], "keys": [["A"], ["B", "E"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["C"]], [["A", "B"], ["C"]], [["A", "C"], ["B"]], [["C"], ["A"]], [["C"], ["A", "B"]]], "keys": [["A"], ["C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "D", "E"], ["F"]], [["C"], ["E"]]], "keys": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["A", "C"], ["B"]], [["C"], ["A"]]], "keys": [["A", "B"], ["C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B"]], [["A"], ["B", "C"]], [["A", "B"], ["C"]], [["C"], ["A"]], [["C"], ["A", "B"]]], "keys": [["A"], ["C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["C", "D"]], [["B"], ["A", "C"]]], "keys": [["B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["C"]], [["C"], ["A"]]], "keys": [["A", "B"], ["B", "C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "C"], ["B"]]], "keys": [["A", "C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "D"], ["E"]], [["A", "B", "C", "E"], ["D"]], [["A", "B", "D", "E"], ["C"]], [["A", "C", "D", "E"], ["B"]], [["A", "D"], ["C"]], [["B", "D"], ["A"]]], "keys": [["A", "B", "C", "E"], ["A", "D", "E"], ["B", "D"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "D"], ["B"]], [["B"], ["C"]], [["B", "C"], ["D"]]], "keys": [["A", "B"], ["A", "D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "D", "E"], ["B", "C"]], [["B", "C", "D", "E"], ["A"]], [["C"], ["D"]]], "keys": [["A", "C", "E"], ["A", "D", "E"], ["B", "C", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "D", "E", "F"], ["C"]], [["A", "C", "D", "E"], ["B"]]], "keys": [["A", "B", "D", "E", "F"], ["A", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "D", "E"], ["C"]], [["A", "B", "E"], ["D"]], [["A", "C"], ["D", "E"]], [["B", "D", "E"], ["A", "C"]], [["C"], ["D"]], [["D", "E"], ["B"]]], "keys": [["A", "B", "E"], ["A", "C"], ["C", "E"], ["D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["D", "E"]], [["A", "B", "D", "E"], ["C"]]], "keys": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B"], ["E", "F"]], [["C", "D", "E", "F"], ["A"]]], "keys": [["A", "B", "C", "D"], ["B", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C"], "fds": [[["B"], ["A"]], [["B"], ["A", "C"]], [["B", "C"], ["A"]], [["C"], ["A"]], [["C"], ["A", "B"]]], "keys": [["B"], ["C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B"]], [["B"], ["A", "C"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C"], ["D", "E"]], [["A", "B", "D", "E"], ["C"]], [["A", "C", "D"], ["B", "E"]], [["A", "C", "D", "E"], ["B"]]], "keys": [["A", "B", "C"], ["A", "B", "D", "E"], ["A", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "D", "E"], ["C"]], [["A", "D"], ["B"]], [["A", "D"], ["B", "E"]], [["B", "C", "D"], ["A", "E"]], [["B", "E"], ["A", "D"]], [["C"], ["B", "E"]]], "keys": [["A", "D"], ["B", "E"], ["C"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["D"]], [["A", "B", "C"], ["D"]]], "keys": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["B"], ["A", "C"]], [["B", "C"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["B", "D"]], [["A", "B"], ["C"]], [["A", "B", "C"], ["E"]], [["A", "D"], ["B"]], [["C"], ["A", "E"]]], "keys": [["A"], ["C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "D"], ["E"]], [["A", "B", "D"], ["F"]], [["A", "C", "D", "F"], ["B", "E"]], [["B"], ["A", "F"]], [["C", "D"], ["F"]]], "keys": [["A", "C", "D"], ["B", "C", "D"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["A", "C"], ["B"]], [["C"], ["A", "B"]]], "keys": [["A", "B"], ["C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["B", "C"], ["D", "E"]], [["B", "D"], ["E"]], [["B", "D", "E"], ["A"]], [["C", "E"], ["A", "B"]], [["D"], ["A"]], [["D"], ["E"]]], "keys": [["B", "C"], ["C", "D"], ["C", "E"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "D"], ["E"]], [["D"], ["A", "C"]]], "keys": [["B", "D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "D"], ["E"]], [["A", "B", "D", "E"], ["C"]], [["A", "C", "E"], ["B", "D"]], [["A", "D", "E"], ["B", "C"]], [["B", "C", "E"], ["A"]]], "keys": [["A", "B", "C", "D"], ["A", "C", "E"], ["A", "D", "E"], ["B", "C", "E"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "C", "D"], ["B", "F"]], [["A", "C", "D", "E", "F"], ["B"]], [["B", "C"], ["D"]], [["B", "C", "E", "F"], ["A", "D"]], [["B", "C", "E", "F"], ["D"]]], "keys": [["A", "B", "C", "E"], ["A", "C", "D", "E"], ["B", "C", "E", "F"]]}, {"attrs": ["A", "B"], "fds": [[["B"], ["A"]]], "keys": [["B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A"], ["C"]], [["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B"], ["C"]], [["C"], ["A", "B"]]], "keys": [["A"], ["B"], ["C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["F"], ["C", "D"]]], "keys": [["A", "B", "E", "F"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["B", "C", "E"], ["D"]]], "keys": [["A", "B", "C", "E"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["B", "C"], ["A"]]], "keys": [["A", "B"], ["B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "C"], ["D"]], [["A", "C", "D"], ["B"]], [["A", "C", "D", "E"], ["B"]], [["A", "D"], ["C"]]], "keys": [["A", "C", "E"], ["A", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "E", "F"], ["D"]], [["A", "C", "F"], ["B", "E"]], [["B", "E", "F"], ["A"]], [["C", "D"], ["A", "E"]], [["E"], ["D"]]], "keys": [["A", "C", "F"], ["C", "D", "F"], ["C", "E", "F"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]]], "keys": [["A"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "D"], ["E"]], [["A", "B", "E"], ["D"]], [["B", "E"], ["C", "D"]], [["C", "E"], ["A", "D"]], [["E"], ["A", "C"]]], "keys": [["A", "B", "C", "D"], ["B", "E"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B"], ["D"]], [["B", "D"], ["A"]]], "keys": [["A", "B", "C"], ["B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["B", "D", "F"], ["C"]], [["D", "E", "F"], ["A", "B"]], [["F"], ["E"]]], "keys": [["D", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "C"], ["D"]], [["B", "C", "D"], ["A"]], [["C"], ["A", "B"]]], "keys": [["C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]], [["A", "B", "D"], ["C"]], [["D"], ["A", "B"]]], "keys": [["A", "B", "C"], ["D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["C"], ["D", "E"]], [["E"], ["C"]]], "keys": [["A", "B", "C"], ["A", "B", "E"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["C", "D"]]], "keys": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["C", "D"]], [["A", "C", "D"], ["B"]], [["A", "C", "D"], ["B", "E"]], [["B", "C", "D"], ["A", "E"]], [["D"], ["C"]]], "keys": [["A"], ["B", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["B"]]], "keys": [["A", "C", "D"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "C", "D"], ["B"]], [["B", "C", "D"], ["A"]], [["C"], ["D"]]], "keys": [["A", "C"], ["B", "C"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["B"], ["C"]]], "keys": [["A", "B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["C"]], [["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B"], ["A", "C"]], [["B", "C"], ["A"]], [["C"], ["B"]]], "keys": [["A"], ["B"], ["C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "C"], ["B"]], [["C"], ["B"]]], "keys": [["A", "C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["B"], ["A"]], [["C"], ["A"]], [["D"], ["A", "B"]]], "keys": [["C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["B", "D"], ["A", "C"]], [["B", "E"], ["A", "C"]], [["B", "E"], ["C", "D"]]], "keys": [["B", "E"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B"]], [["A"], ["C"]], [["B"], ["A"]], [["B"], ["A", "C"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "E"], ["D"]]], "keys": [["A", "B", "C", "E"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B", "C"], ["A"]]], "keys": [["A", "B"], ["A", "C"], ["B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "E", "F"], ["D"]], [["B"], ["F"]]], "keys": [["A", "B", "C", "E"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["B", "D"]], [["A"], ["D"]], [["B", "C", "D"], ["A"]], [["C"], ["A"]], [["C"], ["B"]]], "keys": [["C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["C", "D"], ["A"]]], "keys": [["B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "E", "F"], ["D"]], [["B", "C", "D", "E", "F"], ["A"]]], "keys": [["A", "B", "C", "E", "F"], ["B", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B"], ["C", "D"]], [["A", "B"], ["D"]], [["C"], ["A", "B"]]], "keys": [["A", "B"], ["C"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]]], "keys": [["A"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["B"]], [["A", "B", "C"], ["D"]], [["A", "C", "D"], ["B"]], [["B", "C"], ["A"]], [["C", "D"], ["A", "B"]]], "keys": [["A", "C"], ["B", "C"], ["C", "D"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B"]], [["A", "C"], ["B"]], [["B"], ["A"]]], "keys": [["A", "C"], ["B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "E", "F"], ["C"]], [["A", "C", "D"], ["E"]], [["E"], ["A", "F"]]], "keys": [["A", "B", "C", "D"], ["B", "D", "E"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]]], "keys": [["A"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "C", "D"], ["B"]], [["B", "C", "D"], ["A"]], [["D"], ["A", "C"]]], "keys": [["D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["C", "D"], ["A", "B"]]], "keys": [["C", "D"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]]], "keys": [["A"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "D"], ["C"]], [["A", "D"], ["B", "C"]], [["B", "C"], ["A", "D"]], [["B", "C", "D"], ["A"]]], "keys": [["A", "D"], ["B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "D", "E", "F"], ["C"]], [["B", "C", "D", "E", "F"], ["A"]], [["B", "C", "E"], ["A", "D"]], [["F"], ["A", "D"]]], "keys": [["B", "E", "F"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B", "C"], ["A"]], [["C"], ["A", "B"]]], "keys": [["A"], ["C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "C"], ["B"]]], "keys": [["A", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["D"], ["E"]]], "keys": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["D", "E"]], [["A", "B"], ["E"]], [["B", "C"], ["E"]], [["C", "E"], ["A"]], [["C", "E"], ["B"]]], "keys": [["A", "C"], ["B", "C"], ["C", "E"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]]], "keys": [["A"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["B"], ["A"]], [["B"], ["A", "C"]], [["C"], ["A", "B"]]], "keys": [["B"], ["C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C"], ["E"]], [["B", "C"], ["D"]]], "keys": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["B", "D"]], [["A"], ["C", "D"]], [["B"], ["A"]], [["B", "C", "D"], ["A"]], [["D"], ["C"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "E"], ["D"]], [["A", "C", "E"], ["B", "D"]], [["B", "C", "E"], ["A", "D"]]], "keys": [["A", "C", "E"], ["B", "C", "E"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "C"], ["B", "D"]], [["A", "C", "D"], ["B"]], [["B"], ["A", "D"]], [["B", "C", "D"], ["A"]], [["C"], ["A", "D"]], [["C", "D"], ["A", "B"]]], "keys": [["C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "F"], ["D"]], [["A", "B", "F"], ["C", "E"]], [["B"], ["A", "F"]], [["C", "E"], ["A", "F"]]], "keys": [["B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["B", "D"]], [["A", "B", "D", "E"], ["C"]], [["A", "C", "D", "E"], ["B"]], [["A", "D"], ["B", "C"]], [["A", "D", "E"], ["C"]], [["B", "C", "D"], ["E"]]], "keys": [["A"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["B"], ["E", "F"]], [["B", "C", "E", "F"], ["A", "D"]], [["C"], ["B", "F"]]], "keys": [["C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["C"]], [["A", "B", "C", "E"], ["D"]], [["B", "C", "D", "E"], ["A"]], [["B", "C", "E"], ["A"]], [["C", "D"], ["A", "B"]]], "keys": [["A", "B", "E"], ["A", "D", "E"], ["B", "C", "E"], ["C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]], [["A", "C", "D"], ["B"]], [["C", "D"], ["A", "B"]]], "keys": [["A", "B", "C"], ["C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["C"]], [["A", "B"], ["C", "D"]], [["A", "B", "E"], ["D"]], [["A", "C", "D", "E"], ["B"]], [["B", "C", "D"], ["E"]], [["B", "D"], ["C"]]], "keys": [["A", "B"], ["A", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "E"], ["B"]], [["B", "E"], ["A", "D"]]], "keys": [["A", "C", "E"], ["B", "C", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "F"], ["D"]], [["B", "E", "F"], ["C", "D"]]], "keys": [["A", "B", "E", "F"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]], [["B"], ["A"]], [["B"], ["A", "D"]], [["B", "C", "D"], ["A"]], [["D"], ["A"]]], "keys": [["B", "C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["C"]]], "keys": [["A", "B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["B"], ["A", "C"]], [["B", "C"], ["A"]]], "keys": [["B"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]]], "keys": [["A"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["B"], ["A", "D"]], [["B", "C"], ["A", "D"]]], "keys": [["B", "C", "E"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["B", "D"]], [["A", "B", "C", "D"], ["E"]], [["A", "B", "C", "E"], ["D"]], [["A", "B", "E"], ["D"]], [["A", "C"], ["B", "D"]], [["D", "E"], ["B"]]], "keys": [["A", "C"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "C", "D"], ["F"]], [["A", "C", "D", "E"], ["B"]], [["C"], ["E", "F"]], [["C", "E"], ["A"]], [["C", "E"], ["B"]], [["F"], ["E"]]], "keys": [["C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "C", "D", "E"], ["B"]], [["C", "D", "E"], ["A", "B"]]], "keys": [["C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]], [["A", "B", "D"], ["C"]]], "keys": [["A", "B", "C"], ["A", "B", "D"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A", "B"], ["C"]], [["B"], ["A"]], [["B", "C"], ["A"]], [["C"], ["B"]]], "keys": [["A"], ["B"], ["C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]]], "keys": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["B", "E"]], [["A", "B", "D"], ["C", "E"]], [["A", "B", "E"], ["D"]], [["A", "D", "E"], ["B"]], [["D"], ["E"]]], "keys": [["A"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["B"]], [["A"], ["C"]], [["A", "B", "C"], ["D"]], [["A", "B", "D"], ["C"]]], "keys": [["A"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "E"], ["F"]], [["A", "C", "D", "E", "F"], ["B"]], [["A", "C", "D", "F"], ["B", "E"]], [["B", "C", "D", "E", "F"], ["A"]], [["B", "C", "E"], ["A", "F"]]], "keys": [["A", "C", "D", "F"], ["B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "C"], ["B"]], [["B"], ["A", "C"]], [["B"], ["C"]], [["C"], ["B"]]], "keys": [["B"], ["C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["B", "D"]], [["A", "B"], ["D"]], [["A", "B", "C"], ["D"]], [["B", "C", "D"], ["A"]], [["B", "D"], ["C"]], [["D"], ["B"]]], "keys": [["A"], ["D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "D"], ["C"]], [["B", "E"], ["A", "D"]], [["C", "D", "E"], ["A"]]], "keys": [["B", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "D", "F"], ["C"]], [["A", "B", "D", "F"], ["C", "E"]], [["A", "B", "F"], ["D"]], [["F"], ["C"]]], "keys": [["A", "B", "F"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B"], ["C", "E"]], [["A", "B", "D"], ["C"]], [["A", "B", "D", "E", "F"], ["C"]], [["B", "E", "F"], ["A", "D"]], [["C", "D"], ["A", "E"]], [["C", "D", "E", "F"], ["B"]]], "keys": [["A", "B", "F"], ["B", "E", "F"], ["C", "D", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["C"]], [["A", "B", "C"], ["D"]], [["A", "B", "D"], ["C"]], [["A", "C", "D"], ["B"]], [["C"], ["A"]]], "keys": [["A", "B"], ["A", "D"], ["B", "C"], ["C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B"], ["C", "E"]], [["A", "C"], ["B"]], [["A", "C"], ["D", "E"]], [["B", "C", "D", "F"], ["A"]]], "keys": [["A", "B", "F"], ["A", "C", "F"], ["B", "C", "D", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["C"]], [["A", "B", "C"], ["D"]], [["B", "C", "D"], ["A"]], [["B", "D"], ["C"]], [["C", "D"], ["A", "B"]]], "keys": [["A", "B"], ["A", "D"], ["B", "D"], ["C", "D"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["C"]], [["A", "B"], ["C"]], [["B"], ["A"]], [["B", "C"], ["A"]], [["C"], ["A", "B"]]], "keys": [["A"], ["B"], ["C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["C", "D"], ["A"]], [["C", "E"], ["A", "B"]], [["E"], ["B"]]], "keys": [["C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["B", "D"]]], "keys": [["A", "C", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "C", "D", "E", "F"], ["B"]], [["B", "C", "D", "E"], ["A", "F"]], [["B", "C", "E"], ["A", "D"]], [["B", "D", "F"], ["C", "E"]], [["D", "E"], ["F"]], [["E"], ["D", "F"]]], "keys": [["A", "C", "E"], ["B", "D", "F"], ["B", "E"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C"], ["E"]], [["A", "B", "C", "E"], ["D"]], [["A", "B", "D", "E"], ["C"]], [["A", "C"], ["B"]], [["A", "D", "E"], ["C"]], [["B", "E"], ["A"]]], "keys": [["A", "C"], ["A", "D", "E"], ["B", "C", "E"], ["B", "D", "E"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["C"]], [["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B"], ["C"]], [["B", "C"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]]], "keys": [["A"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["C", "D"]], [["A", "B"], ["C", "D"]], [["A", "B", "C"], ["D"]]], "keys": [["A", "B"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]]], "keys": [["A"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A", "C"], ["B"]], [["B", "C"], ["A"]]], "keys": [["A"], ["B", "C"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A", "C"], ["B"]], [["B"], ["A"]], [["B", "C"], ["A"]]], "keys": [["A"], ["B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B"], ["A"]], [["C"], ["B"]]], "keys": [["B"], ["C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["B", "C"]], [["A", "B", "D"], ["C"]], [["A", "D"], ["B"]], [["B", "C"], ["D"]], [["B", "D"], ["A"]]], "keys": [["A"], ["B", "C"], ["B", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["D"]], [["A", "C", "D"], ["B"]], [["B"], ["D"]], [["B", "C", "D"], ["A"]], [["C"], ["A", "D"]]], "keys": [["C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["D"]], [["A", "C", "D"], ["B"]], [["B", "C"], ["D"]], [["B", "C", "D"], ["A"]], [["D"], ["A", "C"]]], "keys": [["A"], ["B", "C"], ["D"]]}], "bernstein": [{"attrs": ["A", "B"], "fds": [[["A"], ["B"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["C"]], [["B"], ["A"]], [["B", "D", "E"], ["C"]]], "bernstein": [["A", "B"], ["A", "C"], ["B", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "E", "F"], ["C", "D"]], [["A", "C"], ["B"]], [["A", "C", "E", "F"], ["B"]], [["B"], ["A", "D"]], [["D", "F"], ["B", "E"]]], "bernstein": [["A", "B", "C"], ["A", "B", "D"], ["B", "C", "F"], ["B", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["B", "C"]], [["A", "B"], ["C", "D"]], [["A", "D"], ["B", "C"]], [["B", "C", "D"], ["A"]], [["D"], ["B", "C"]]], "bernstein": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["C", "D"]], [["A", "B"], ["D"]], [["A", "B", "C"], ["D"]], [["A", "C"], ["B", "D"]], [["C"], ["B"]], [["C", "D"], ["A", "B"]]], "bernstein": [["B", "C"], ["A", "C", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "C", "D"], ["B"]]], "bernstein": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C"], "fds": [[["C"], ["A"]]], "bernstein": [["A", "C"], ["B", "C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["B", "C"], ["A", "D"]], [["B", "C", "D"], ["A"]], [["C", "D"], ["A", "B"]], [["D"], ["A", "B"]], [["D"], ["A", "C"]]], "bernstein": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["C"]], [["A", "B"], ["C"]], [["C"], ["A", "B"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["B", "C"]], [["A", "B", "D"], ["C"]], [["A", "C", "D"], ["B"]], [["B"], ["A", "D"]], [["B"], ["C", "D"]], [["C"], ["A", "B"]]], "bernstein": [["A", "B", "C"], ["B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["B", "C", "D"], ["A"]], [["B", "D"], ["A", "C"]]], "bernstein": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "D", "E"], ["F"]], [["A", "E", "F"], ["C"]], [["B", "D"], ["F"]]], "bernstein": [["B", "D", "F"], ["A", "B", "D", "E"], ["A", "C", "E", "F"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "C"], ["B"]], [["B"], ["A", "C"]], [["B", "C"], ["A"]], [["C"], ["A", "B"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B"]], [["A", "C"], ["B"]], [["B", "C"], ["A"]], [["C"], ["A", "B"]]], "bernstein": [["A", "B"], ["A", "C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "D"], ["E"]], [["A", "B", "D"], ["C", "E"]], [["A", "C", "E"], ["D"]], [["B", "C", "E"], ["A"]], [["C", "E"], ["B"]], [["D"], ["A", "B"]]], "bernstein": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B"], "fds": [[["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A"], ["D"]], [["A", "B", "D", "E"], ["C", "F"]]], "bernstein": [["A", "D"], ["A", "B", "C", "E", "F"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["C"]], [["B"], ["A", "C"]], [["C"], ["A", "B"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B"], ["C", "D"]], [["B", "D"], ["A", "C"]], [["B", "D"], ["C"]]], "bernstein": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["B", "C", "E"], ["D"]], [["C", "D", "E"], ["A", "B"]]], "bernstein": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "D", "E", "F"], ["C"]]], "bernstein": [["A", "B", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B"], ["C"]], [["A", "B", "D"], ["C"]], [["B"], ["A", "D"]], [["C"], ["A", "B"]], [["C"], ["B"]]], "bernstein": [["A", "B", "C"], ["B", "C", "D"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "E", "F"], ["C", "D"]], [["B", "D", "E"], ["C"]], [["C", "D"], ["B", "F"]], [["D"], ["A", "B"]]], "bernstein": [["C", "D", "E"], ["C", "D", "F"], ["A", "B", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "C", "D", "E", "F"], ["B"]], [["B", "C", "E"], ["F"]]], "bernstein": [["A", "B", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "C"], ["B"]], [["B", "C"], ["A"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B"], ["D"]], [["A", "D", "E"], ["B", "C"]], [["B"], ["D"]], [["B", "E"], ["C"]], [["B", "E"], ["D"]], [["C", "E"], ["A"]]], "bernstein": [["A", "C", "E"], ["B", "C", "E"], ["A", "B", "D", "E"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B", "C"], ["A"]], [["C"], ["A", "B"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "E"], ["F"]], [["A", "C", "D", "E", "F"], ["B"]], [["B", "C"], ["D"]], [["B", "D"], ["E"]], [["B", "D"], ["E", "F"]]], "bernstein": [["A", "B", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B"], ["C", "D"]], [["C"], ["D"]], [["D"], ["B"]]], "bernstein": [["B", "D"], ["C", "D"], ["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "F"], ["C"]], [["B", "C", "D", "E", "F"], ["A"]], [["B", "C", "F"], ["A", "D"]], [["B", "C", "F"], ["D"]], [["B", "E"], ["D"]], [["B", "E"], ["F"]]], "bernstein": [["A", "B", "E"], ["B", "D", "E", "F"], ["A", "B", "C", "D", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["B", "C"]], [["A", "B"], ["C", "D"]], [["A", "C", "D"], ["B"]], [["B"], ["A"]], [["B"], ["C", "D"]]], "bernstein": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "D"], ["C", "F"]], [["A", "C", "E", "F"], ["B", "D"]], [["B"], ["D"]], [["B", "C", "D", "E", "F"], ["A"]], [["B", "C", "E"], ["A", "F"]], [["C", "D", "E", "F"], ["B"]]], "bernstein": [["A", "B", "C", "D", "E", "F"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A"], ["C"]], [["B"], ["A", "C"]], [["B", "C"], ["A"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["B", "C"], ["A"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C"], ["D"]]], "bernstein": [["A", "B", "C", "D"], ["A", "B", "C", "E", "F"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["B", "D"], ["C", "E"]], [["B", "D", "E"], ["C"]]], "bernstein": [["A", "B", "D"], ["B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "C", "D", "E"], ["F"]], [["D"], ["B", "E"]]], "bernstein": [["B", "D", "E"], ["A", "C", "D", "F"]]}, {"attrs": ["A", "B"], "fds": [[["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["B", "C", "D"], ["A", "F"]]], "bernstein": [["B", "C", "D", "E"], ["A", "B", "C", "D", "F"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["B", "C"], ["A"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["B", "C"], ["A"]], [["C"], ["A"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C"], ["E"]], [["B", "C", "D"], ["A", "E"]], [["B", "C", "E"], ["D"]], [["C", "D"], ["B", "E"]]], "bernstein": [["A", "B", "C", "D"], ["A", "B", "C", "E"], ["B", "C", "D", "E"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "C", "D"], ["E"]], [["A", "C", "D", "E"], ["B"]], [["B", "C", "D", "E"], ["A"]]], "bernstein": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B"], "fds": [[["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B"], ["C"]]], "bernstein": [["A", "B", "C"], ["A", "B", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "D", "E"], ["F"]], [["A", "C"], ["B"]], [["A", "C", "D", "E", "F"], ["B"]], [["B", "C", "D", "E"], ["F"]], [["C", "E"], ["A", "D"]], [["C", "E", "F"], ["B"]]], "bernstein": [["A", "B", "C"], ["A", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "D", "E"], ["C"]], [["A", "C"], ["B", "E"]], [["D", "E"], ["A"]], [["D", "E"], ["A", "C"]], [["E"], ["B", "D"]]], "bernstein": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B", "C"], ["A"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["B", "C", "D"], ["A", "E"]]], "bernstein": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "D"], ["E"]], [["A", "D", "E"], ["B"]], [["A", "D", "E"], ["B", "C"]], [["B"], ["E"]], [["D", "E"], ["A", "C"]], [["E"], ["B", "D"]]], "bernstein": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "D", "E"], ["F"]], [["A", "D"], ["E"]], [["B", "C", "E", "F"], ["A", "D"]]], "bernstein": [["A", "B", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A"], ["F"]], [["A", "B", "E", "F"], ["C", "D"]], [["B", "D"], ["A"]]], "bernstein": [["A", "F"], ["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B"]], [["A", "C"], ["B"]], [["C"], ["A", "B"]], [["C"], ["B"]]], "bernstein": [["A", "B"], ["A", "C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["C", "D"]], [["A", "B", "C"], ["D"]], [["B"], ["C"]], [["B"], ["D"]], [["B", "C"], ["D"]]], "bernstein": [["A", "B"], ["A", "C", "D"], ["B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "D", "F"], ["C", "E"]], [["A", "C", "D", "E", "F"], ["B"]], [["A", "C", "D", "F"], ["B", "E"]], [["A", "C", "E"], ["B", "D"]]], "bernstein": [["A", "B", "C", "D", "E"], ["A", "B", "C", "D", "F"], ["A", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A"], ["F"]], [["A", "B", "C", "D", "E"], ["F"]], [["A", "B", "C", "D", "F"], ["E"]]], "bernstein": [["A", "F"], ["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B"]]], "bernstein": [["A", "B"], ["A", "C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A"], ["C", "D"]], [["A", "B", "C", "E", "F"], ["D"]], [["A", "C", "D", "E", "F"], ["B"]]], "bernstein": [["A", "C", "D"], ["A", "B", "E", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "C", "D"], ["B"]], [["A", "D"], ["C"]], [["B", "C", "D"], ["A"]], [["D"], ["B"]]], "bernstein": [["B", "D"], ["A", "C", "D"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "D", "E"], ["C"]], [["A", "C", "D"], ["B"]], [["A", "C", "D", "E"], ["B"]], [["C"], ["B"]], [["D"], ["E"]]], "bernstein": [["D", "E"], ["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A"], ["B", "E"]], [["A", "B", "C", "D", "F"], ["E"]], [["A", "B", "D", "E"], ["C", "F"]], [["C", "E"], ["D", "F"]], [["D", "F"], ["A"]]], "bernstein": [["A", "B", "E"], ["A", "C", "D"], ["A", "D", "F"], ["C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]], [["B", "C"], ["A"]], [["B", "D"], ["A"]]], "bernstein": [["A", "B", "D"], ["B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "F"], ["D", "E"]], [["A", "C", "D", "E", "F"], ["B"]], [["C", "D"], ["A", "E"]]], "bernstein": [["A", "C", "D", "E"], ["A", "B", "C", "D", "F"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B"], ["A", "C"]], [["B", "C"], ["A"]], [["C"], ["A", "B"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["C", "D"]], [["A", "B", "C"], ["D"]], [["A", "C"], ["D"]], [["B"], ["A", "C"]], [["B", "C"], ["D"]], [["C"], ["B"]]], "bernstein": [["A", "B"], ["A", "C"], ["B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["C", "D"]], [["A", "C"], ["B", "D"]], [["A", "D"], ["B"]], [["B", "D"], ["C"]]], "bernstein": [["A", "B", "D"], ["B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "D"], ["B", "C"]]], "bernstein": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "C"], ["D"]], [["B", "D"], ["A", "E"]], [["B", "D", "E"], ["A", "C"]], [["B", "E"], ["D"]], [["D"], ["B", "C"]]], "bernstein": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "C", "D"], ["E"]], [["A", "D", "E"], ["B", "C"]], [["B"], ["D", "E"]], [["B", "C", "D"], ["A", "E"]], [["B", "E"], ["D"]]], "bernstein": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "E", "F"], ["D"]], [["A", "C", "E"], ["B"]], [["A", "D", "F"], ["B", "E"]], [["B", "C", "D", "E", "F"], ["A"]], [["C"], ["F"]], [["D", "E"], ["C"]]], "bernstein": [["C", "F"], ["A", "C", "D", "E"], ["A", "B", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]], [["A", "C"], ["D"]], [["C", "D"], ["B"]], [["D"], ["B", "C"]]], "bernstein": [["A", "C", "D"], ["B", "C", "D"]]}, {"attrs": ["A", "B"], "fds": [[["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C"], ["D", "F"]], [["A", "B", "D", "E", "F"], ["C"]], [["B", "C", "D", "E", "F"], ["A"]], [["B", "D", "E", "F"], ["A"]]], "bernstein": [["A", "B", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]], [["A", "C"], ["B"]], [["A", "D"], ["B", "C"]], [["C"], ["A", "B"]], [["D"], ["A"]]], "bernstein": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B"]], [["B", "C"], ["A"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "D", "E", "F"], ["C"]], [["A", "B", "D", "F"], ["C", "E"]], [["B"], ["E"]]], "bernstein": [["B", "E"], ["A", "B", "C", "D", "F"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["B", "C", "D"], ["A", "E"]], [["B", "C", "D", "E"], ["A"]], [["C", "D", "E"], ["A", "B"]]], "bernstein": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B"], ["A"]], [["B"], ["A", "C"]], [["B", "C"], ["A"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["B", "C"], ["A", "D"]], [["B", "C", "D"], ["A"]], [["B", "D"], ["C"]]], "bernstein": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["C"]], [["A", "B"], ["C"]], [["B"], ["C"]]], "bernstein": [["A", "B"], ["A", "C"], ["B", "C"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A"], ["C"]], [["A"], ["D", "F"]], [["B", "C", "D", "E", "F"], ["A"]], [["D", "F"], ["C"]]], "bernstein": [["C", "D", "F"], ["A", "B", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "C", "D"], ["B"]], [["A", "D"], ["B", "C"]], [["B"], ["D"]], [["B", "C"], ["A"]], [["B", "D"], ["A"]]], "bernstein": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]], [["B"], ["C"]], [["B"], ["D"]]], "bernstein": [["A", "B"], ["B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["C", "E"], ["A", "B"]]], "bernstein": [["C", "D", "E"], ["A", "B", "C", "E"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C"], ["E"]], [["A", "B", "D", "E"], ["C"]], [["B", "E"], ["D"]]], "bernstein": [["B", "D", "E"], ["A", "B", "C", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A"], ["B", "E"]], [["A", "E"], ["F"]], [["B", "C", "E", "F"], ["A", "D"]], [["D"], ["A"]]], "bernstein": [["A", "D"], ["A", "B", "E", "F"], ["B", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["D"], ["B"]]], "bernstein": [["B", "D"], ["A", "C", "D"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["C"]], [["A", "B"], ["C"]], [["B", "C"], ["A"]], [["C"], ["A", "B"]], [["C"], ["B"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]]], "bernstein": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["E"]], [["A", "B"], ["E"]], [["A", "C", "D"], ["B", "E"]], [["A", "C", "D", "E"], ["B"]], [["D"], ["A"]], [["E"], ["B", "C"]]], "bernstein": [["A", "D"], ["A", "E"], ["B", "C", "E"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "D"], ["E"]]], "bernstein": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["C"]], [["B", "C", "D"], ["E"]], [["C"], ["B", "D"]]], "bernstein": [["A", "C"], ["B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C"], ["E"]], [["A", "B", "C", "E"], ["D"]], [["B"], ["A"]]], "bernstein": [["A", "B"], ["B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "D"], ["C"]], [["A", "C"], ["B"]], [["B"], ["C", "D"]], [["B", "C"], ["A", "D"]], [["D"], ["C"]]], "bernstein": [["C", "D"], ["A", "B", "C"], ["A", "B", "D"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["B", "C"]], [["A", "B", "C"], ["D"]], [["A", "C"], ["B", "D"]], [["B"], ["A", "D"]], [["C", "D"], ["B"]]], "bernstein": [["A", "B"], ["A", "C", "D"], ["B", "C", "D"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A", "C"], ["B"]], [["B", "C"], ["A"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "E", "F"], ["D"]], [["A", "B", "F"], ["D", "E"]]], "bernstein": [["A", "B", "C", "F"], ["A", "B", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["B", "C"]], [["A", "B", "C"], ["D"]], [["A", "B", "D"], ["C"]], [["D"], ["B"]]], "bernstein": [["B", "D"], ["A", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "D"], ["E"]]], "bernstein": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "C", "E", "F"], ["D"]], [["B", "C", "D", "E", "F"], ["A"]], [["B", "E", "F"], ["C", "D"]], [["C", "E"], ["A"]]], "bernstein": [["A", "C", "E"], ["B", "C", "E", "F"], ["C", "D", "E", "F"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B"], "fds": [[["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["E"]], [["C", "D", "E"], ["A", "B"]]], "bernstein": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "C", "D", "E", "F"], ["B"]]], "bernstein": [["A", "B", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "C"], ["B"]], [["B"], ["A", "C"]], [["B"], ["C"]], [["C"], ["A", "B"]], [["C"], ["B"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "E"], ["D", "F"]], [["A", "C", "D", "E", "F"], ["B"]], [["A", "C", "D", "F"], ["E"]], [["C"], ["B"]], [["C", "F"], ["D"]], [["D", "F"], ["C"]]], "bernstein": [["B", "C"], ["C", "D", "F"], ["A", "C", "E", "F"], ["A", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "D", "F"], ["E"]]], "bernstein": [["A", "B", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "D"], ["E"]], [["B", "E"], ["A", "C"]], [["C"], ["B", "D"]]], "bernstein": [["B", "C", "D"], ["A", "B", "C", "E"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "D"], ["E"]], [["A", "B", "C", "E"], ["D"]], [["A", "C", "D"], ["B"]], [["A", "C", "E"], ["B"]], [["D"], ["A"]], [["D"], ["B"]]], "bernstein": [["A", "B", "D"], ["A", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["B"], ["C", "D"]], [["B", "C"], ["A", "D"]], [["C"], ["A", "B"]], [["C", "D"], ["A", "B"]]], "bernstein": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "C", "F"], ["D"]], [["B", "C", "D", "E", "F"], ["A"]], [["B", "D"], ["A", "C"]], [["B", "E", "F"], ["A", "C"]]], "bernstein": [["A", "B", "C", "D"], ["A", "C", "D", "F"], ["A", "B", "C", "E", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "C", "D"], ["B"]]], "bernstein": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]], [["A", "B", "D"], ["C"]], [["A", "C"], ["B", "D"]], [["A", "C", "D"], ["B"]], [["B", "C", "D"], ["A"]]], "bernstein": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "D", "E"], ["F"]], [["A", "B", "F"], ["C", "E"]], [["A", "C", "D", "F"], ["B", "E"]], [["B", "C", "D", "E", "F"], ["A"]]], "bernstein": [["A", "B", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "D", "E"], ["F"]], [["A", "F"], ["E"]], [["C"], ["A"]], [["C"], ["F"]], [["D"], ["B", "C"]]], "bernstein": [["A", "C", "F"], ["A", "E", "F"], ["B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "D", "E"], ["C"]], [["A", "C", "D", "E"], ["B"]], [["A", "C", "E"], ["D"]], [["B", "C", "D"], ["A", "E"]], [["D"], ["E"]]], "bernstein": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]], [["A", "C", "D"], ["B"]]], "bernstein": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B"]], [["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B", "C"], ["A"]], [["C"], ["A"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "D"], ["E", "F"]]], "bernstein": [["A", "B", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["B"], ["A"]], [["B", "C"], ["A"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "E"], ["D"]], [["A", "C", "D", "E"], ["B"]], [["B", "C"], ["D", "E"]]], "bernstein": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "E"], ["D", "F"]]], "bernstein": [["A", "B", "C", "E"], ["A", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "D"], ["E"]], [["A", "C", "E"], ["D"]], [["B", "C", "D", "E"], ["A"]], [["B", "D", "E"], ["A", "C"]], [["B", "D", "E"], ["C"]], [["C", "D", "E"], ["A"]]], "bernstein": [["A", "B", "D", "E"], ["A", "C", "D", "E"], ["B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B", "C"], ["A"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C"], ["D", "E"]], [["A", "B", "C", "D"], ["E"]], [["B", "C", "D", "E"], ["A"]]], "bernstein": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "D"], ["C"]]], "bernstein": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "D", "E"], ["F"]], [["B", "C", "D", "E"], ["F"]], [["B", "D", "E", "F"], ["A", "C"]]], "bernstein": [["A", "B", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "C"], ["B"]], [["C"], ["A", "B"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "D"], ["E"]], [["A", "B", "C", "D"], ["E", "F"]], [["A", "B", "C", "D", "E"], ["F"]], [["A", "F"], ["C"]], [["C", "D"], ["E", "F"]]], "bernstein": [["A", "C", "F"], ["A", "B", "C", "D"], ["C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A"], ["C"]], [["B"], ["A", "C"]], [["B", "C"], ["A"]], [["C"], ["B"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["A", "C"], ["B"]]], "bernstein": [["A", "B", "C"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "bernstein": [["A", "B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B"], ["A"]]], "bernstein": [["A", "B", "C"]]}], "bcnf": [{"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "D"], ["E", "F"]], [["A", "B", "C", "E", "F"], ["D"]], [["A", "B", "E", "F"], ["D"]], [["A", "D"], ["C", "F"]], [["B", "E"], ["C", "F"]], [["E"], ["A", "B"]]], "leaves": [["A", "C", "D", "F"], ["A", "B", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "C", "D"], ["B"]], [["B", "D"], ["A", "E"]], [["C"], ["D", "E"]], [["C", "D", "E"], ["B"]], [["D"], ["A", "B"]], [["E"], ["A", "B"]]], "leaves": [["A", "B", "E"], ["D", "E"], ["B", "D"], ["C", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]], [["A", "D"], ["C"]]], "leaves": [["A", "C", "D"], ["A", "B", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "C", "D"], ["B"]]], "leaves": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["C", "D"]], [["A"], ["D"]], [["A", "B", "C"], ["D"]]], "leaves": [["A", "C", "D"], ["A", "B"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B"], ["C", "D"]], [["A", "B", "C"], ["D"]], [["A", "C"], ["D"]], [["A", "C", "D"], ["B"]], [["C"], ["D"]]], "leaves": [["C", "D"], ["A", "B", "C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["B", "C"], ["A"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B"], "fds": [[["B"], ["A"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["C"]], [["A", "C"], ["B"]], [["B", "C"], ["A"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["C"]], [["B", "C", "D", "E"], ["A"]]], "leaves": [["A", "C"], ["A", "B", "D", "E"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B"], ["C", "D"]], [["A", "B", "C"], ["D"]]], "leaves": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B"]], [["A"], ["C"]], [["B"], ["A"]], [["C"], ["A", "B"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["D"]], [["A", "B", "C", "D"], ["E"]], [["A", "D", "E"], ["B"]], [["B", "C", "D", "E"], ["A"]], [["B", "D", "E"], ["A", "C"]], [["D", "E"], ["C"]]], "leaves": [["A", "D"], ["A", "B", "C", "E"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A"], ["C"]], [["A", "B"], ["C"]], [["B"], ["C"]]], "leaves": [["B", "C"], ["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "D", "E"], ["C"]], [["A", "C", "E"], ["D"]], [["A", "D", "E"], ["C"]], [["C", "D"], ["A"]], [["D"], ["C"]], [["E"], ["B", "C"]]], "leaves": [["A", "C", "D"], ["C", "D"], ["B", "E"], ["D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "D", "E"], ["F"]], [["A", "B", "C", "E", "F"], ["D"]], [["A", "B", "D", "E", "F"], ["C"]], [["B", "C", "F"], ["A"]]], "leaves": [["A", "B", "C", "F"], ["B", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "D", "E", "F"], ["C"]], [["A", "C", "D", "E", "F"], ["B"]], [["A", "C", "E"], ["B", "D"]], [["B", "D"], ["A"]]], "leaves": [["A", "B", "D"], ["B", "C", "D", "E"], ["A", "C", "E", "F"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "D"], ["C", "E"]], [["B", "D", "E"], ["A", "C"]], [["C", "D"], ["B", "E"]], [["D", "E"], ["A"]]], "leaves": [["A", "D", "E"], ["B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "E"], ["D"]], [["A", "C", "D"], ["B", "E"]], [["A", "C", "D", "E"], ["B"]], [["A", "E"], ["B", "C"]], [["C", "D", "E"], ["A"]]], "leaves": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]], [["B", "C", "D"], ["A"]], [["C"], ["B"]]], "leaves": [["B", "C"], ["A", "C", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B"], ["C", "D"]], [["A", "C"], ["B", "D"]], [["A", "C", "D"], ["B"]], [["B", "C"], ["A", "D"]], [["B", "D"], ["C"]]], "leaves": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B"]], [["A"], ["B", "C"]], [["B"], ["C"]]], "leaves": [["B", "C"], ["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["C", "D", "F"], ["B", "E"]], [["E"], ["B"]]], "leaves": [["B", "E"], ["C", "D", "E", "F"], ["A", "C", "D", "F"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B"], ["A", "C"]], [["B", "C"], ["A"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B"], ["C"]], [["C"], ["B"]]], "leaves": [["B", "C"], ["A", "B"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "C", "D", "E"], ["B"]]], "leaves": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "D", "E"], ["F"]], [["A", "E"], ["C", "F"]], [["A", "E"], ["F"]]], "leaves": [["A", "C", "E", "F"], ["A", "B", "D", "E"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B"]], [["B"], ["A", "C"]], [["B"], ["C"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "D", "E"], ["B", "C"]]], "leaves": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["D"], ["B", "E"]]], "leaves": [["B", "D", "E"], ["A", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["B", "C"]], [["A", "B", "C"], ["D", "E"]], [["A", "C", "E"], ["D"]], [["A", "D", "E"], ["B"]], [["E"], ["B"]]], "leaves": [["B", "E"], ["A", "C", "D", "E"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "C"], ["B"]], [["B"], ["C"]], [["B", "C"], ["A"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["B", "C"]], [["A", "B", "C"], ["D"]], [["A", "C", "D"], ["B"]], [["B", "C", "D"], ["A"]], [["C", "D"], ["A", "B"]]], "leaves": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "D"], ["C"]], [["B", "D"], ["A", "C"]]], "leaves": [["A", "C", "D"], ["A", "B", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "C"], ["B"]], [["B", "C", "D"], ["A"]], [["D"], ["A", "C"]]], "leaves": [["A", "B", "C"], ["A", "C", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["C"]], [["B"], ["A"]]], "leaves": [["A", "C"], ["A", "B"], ["B", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "E", "F"], ["D"]], [["B", "E"], ["A", "D"]], [["C", "E", "F"], ["A", "D"]], [["D"], ["F"]]], "leaves": [["D", "F"], ["A", "B", "D", "E"], ["B", "C", "E"]]}, {"attrs": ["A", "B", "C"], "fds": [[["B"], ["A", "C"]], [["B"], ["C"]], [["B", "C"], ["A"]], [["C"], ["A", "B"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "D", "F"], ["E"]], [["A", "B", "D", "E", "F"], ["C"]], [["A", "C", "D", "F"], ["B"]]], "leaves": [["A", "B", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "E"], ["F"]], [["A", "B", "D", "E"], ["C", "F"]], [["A", "C", "E", "F"], ["B"]], [["B", "C"], ["D"]], [["B", "D", "E"], ["C", "F"]], [["D"], ["F"]]], "leaves": [["D", "F"], ["B", "C", "D"], ["A", "B", "C", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "F"], ["C"]], [["A", "F"], ["C"]], [["D"], ["B"]]], "leaves": [["A", "C", "F"], ["A", "B", "F"], ["B", "D"], ["A", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "D", "E", "F"], ["C"]], [["A", "C", "D", "E", "F"], ["B"]], [["B", "D"], ["A", "E"]], [["E", "F"], ["B", "D"]]], "leaves": [["A", "B", "D", "E"], ["B", "C", "D", "F"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["B"], ["E"]], [["B", "C"], ["D"]], [["B", "C", "D", "E"], ["A"]], [["C"], ["A", "E"]]], "leaves": [["B", "E"], ["A", "C"], ["B", "C", "D"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "C"], ["B"]], [["B"], ["A"]], [["C"], ["A", "B"]], [["C"], ["B"]]], "leaves": [["A", "B"], ["B", "C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["B", "D"]], [["A", "B", "C"], ["D"]], [["A", "B", "D"], ["C"]], [["A", "C", "D"], ["B"]], [["B", "C"], ["D"]]], "leaves": [["B", "C", "D"], ["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B"], ["F"]]], "leaves": [["A", "B", "F"], ["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "E", "F"], ["D"]], [["A", "B", "D", "E", "F"], ["C"]], [["A", "C", "D", "E", "F"], ["B"]], [["A", "D"], ["F"]], [["B", "C", "D", "E", "F"], ["A"]]], "leaves": [["A", "D", "F"], ["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["B", "C", "D", "F"], ["A"]]], "leaves": [["A", "B", "C", "D", "F"], ["B", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["B"], ["A", "C"]], [["B", "C"], ["A"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "C", "E"], ["B", "D"]], [["B", "C"], ["A", "E"]], [["B", "C", "D"], ["A", "E"]], [["B", "E"], ["C"]]], "leaves": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]], [["A", "B", "D"], ["C"]], [["B"], ["D"]], [["B", "D"], ["C"]]], "leaves": [["B", "C", "D"], ["A", "B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A"], ["C"]], [["A", "B"], ["C"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["C", "D"]], [["A"], ["D"]], [["A", "B", "D"], ["C"]], [["B"], ["D"]]], "leaves": [["A", "C", "D"], ["A", "B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A", "B"], ["C"]], [["B", "C"], ["A"]], [["C"], ["A", "B"]], [["C"], ["B"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "E"], ["D"]], [["A", "D"], ["E"]], [["B"], ["A", "D"]]], "leaves": [["A", "D", "E"], ["A", "B", "D"], ["B", "C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["C"]], [["C"], ["A"]]], "leaves": [["A", "C"], ["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A"], ["D"]], [["A"], ["D", "F"]], [["B", "C", "D"], ["E", "F"]], [["C", "D", "E", "F"], ["A"]]], "leaves": [["A", "D", "F"], ["A", "B", "C", "E"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["E"]], [["A", "B", "C"], ["E"]], [["B", "C"], ["D"]], [["C", "D", "E"], ["A"]], [["E"], ["A"]], [["E"], ["B", "D"]]], "leaves": [["A", "B", "D", "E"], ["A", "C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A"], ["C"]], [["B"], ["A", "C"]], [["C"], ["A"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A"], ["C"]], [["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B", "C"], ["A"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B"], ["C", "D"]], [["C", "D"], ["B"]]], "leaves": [["B", "C", "D"], ["A", "C", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B"], ["C", "D"]], [["A", "B", "D"], ["C"]], [["A", "C", "D"], ["B"]], [["B", "C", "D"], ["A"]], [["C", "D"], ["A", "B"]]], "leaves": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "E", "F"], ["C", "D"]], [["B", "C", "E"], ["A"]], [["C", "E"], ["A", "F"]]], "leaves": [["A", "C", "D", "E", "F"], ["A", "B", "E", "F"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "D", "E"], ["F"]], [["A", "B", "C", "E", "F"], ["D"]], [["B"], ["D"]]], "leaves": [["B", "D"], ["A", "B", "C", "E", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["B"], ["A", "D"]]], "leaves": [["A", "B", "D"], ["B", "C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "C"], ["B"]], [["B"], ["A", "C"]], [["B", "C"], ["A"]], [["C"], ["A", "B"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B", "C"], ["A"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B"]], [["A"], ["B", "C"]], [["A"], ["C"]], [["A", "B"], ["C"]], [["C"], ["A", "B"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["C"]], [["C"], ["A", "B"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["C", "D", "F"], ["A", "E"]], [["D"], ["C", "E"]], [["D", "E", "F"], ["C"]]], "leaves": [["C", "D", "E"], ["A", "D", "F"], ["C", "D"], ["B", "D", "F"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["C"], ["D", "E"]], [["D"], ["F"]]], "leaves": [["D", "F"], ["C", "D", "E"], ["A", "B", "C"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A", "B"], ["C"]], [["B"], ["A"]], [["B"], ["C"]], [["C"], ["A", "B"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A"], ["B", "F"]], [["A", "B", "C", "D", "F"], ["E"]], [["B", "D", "F"], ["A", "E"]], [["F"], ["A", "B"]]], "leaves": [["A", "B", "F"], ["A", "D", "E"], ["A", "C", "D"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B"], ["C"]]], "leaves": [["B", "C"], ["A", "B"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A"], ["B", "E"]], [["A", "C", "D", "E", "F"], ["B"]], [["B", "C", "D", "E", "F"], ["A"]], [["C", "E"], ["D"]], [["E"], ["D"]], [["F"], ["B", "C"]]], "leaves": [["D", "E"], ["A", "B", "E"], ["C", "F"], ["A", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B"], ["C", "D"]]], "leaves": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["C"], ["A"]]], "leaves": [["A", "C"], ["B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["C"]], [["A"], ["D", "E"]], [["A", "B"], ["C", "D"]], [["A", "B", "C", "D"], ["E"]]], "leaves": [["A", "C", "D", "E"], ["A", "B"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["D"], ["A", "B"]]], "leaves": [["A", "B", "D"], ["C", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "D"], ["C"]], [["A", "C"], ["B", "D"]], [["D"], ["B", "C"]]], "leaves": [["B", "C", "D"], ["A", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]], [["B", "C"], ["A", "D"]], [["B", "D"], ["A"]], [["C"], ["B", "D"]]], "leaves": [["A", "B", "D"], ["B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C"], ["D", "E"]], [["A", "B", "C", "D"], ["E"]], [["A", "E"], ["C"]], [["B", "C", "D"], ["E"]]], "leaves": [["A", "C", "E"], ["A", "B", "D", "E"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]], [["A", "D"], ["B", "C"]], [["B"], ["A"]], [["B", "C", "D"], ["A"]]], "leaves": [["A", "B"], ["B", "C", "D"]]}, {"attrs": ["A", "B"], "fds": [[["B"], ["A"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B"], ["A"]], [["B"], ["A", "C"]], [["C"], ["A"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "D", "F"], ["E"]], [["A", "D"], ["B"]], [["B", "C", "D", "F"], ["A"]], [["B", "C", "F"], ["A"]]], "leaves": [["A", "B", "D"], ["A", "C", "D", "E", "F"]]}, {"attrs": ["A", "B"], "fds": [[["B"], ["A"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["B"], ["A"]]], "leaves": [["A", "B"], ["B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["D"], ["B"]]], "leaves": [["B", "D"], ["A", "C", "D", "E", "F"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "E", "F"], ["D"]], [["B", "C", "D", "F"], ["A"]], [["B", "D", "F"], ["C"]], [["D"], ["A", "F"]]], "leaves": [["A", "D", "F"], ["B", "C", "D"], ["D", "F"], ["B", "C", "D"], ["B", "D", "E"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B"], ["A"]], [["B", "C"], ["A"]], [["C"], ["A", "B"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "D", "F"], ["B", "C"]], [["B", "C", "D", "E"], ["A"]], [["B", "C", "D", "F"], ["A"]]], "leaves": [["A", "B", "C", "D", "F"], ["A", "D", "E", "F"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "D", "E"], ["C"]], [["B", "D", "E"], ["C"]]], "leaves": [["B", "C", "D", "E"], ["A", "B", "D", "E"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "C", "D"], ["B"]]], "leaves": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "D", "E"], ["F"]], [["A", "B", "C", "D", "F"], ["E"]], [["A", "B", "D", "E", "F"], ["C"]], [["B", "C", "D", "E"], ["A", "F"]], [["B", "C", "F"], ["D"]], [["D"], ["B", "E"]]], "leaves": [["B", "D", "E"], ["A", "C", "D", "F"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "C"], ["B"]], [["B", "C"], ["A"]], [["C"], ["A", "B"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "D"], ["C"]], [["C", "D"], ["A", "B"]]], "leaves": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["B"], ["A", "F"]], [["C"], ["A", "E"]]], "leaves": [["A", "B", "F"], ["C", "E"], ["B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "C", "D", "E"], ["B", "F"]], [["B", "E"], ["A", "C"]], [["C", "E"], ["A", "B"]], [["C", "E"], ["B"]], [["D", "E", "F"], ["B", "C"]]], "leaves": [["A", "B", "C", "E"], ["B", "D", "E", "F"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["C"]], [["A", "C"], ["B"]], [["B", "C"], ["A"]], [["C"], ["A"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "D"], ["B", "C"]], [["B"], ["A"]], [["B", "C", "D"], ["A"]], [["B", "D"], ["A", "C"]], [["D"], ["C"]]], "leaves": [["A", "B"], ["C", "D"], ["B", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "C"], ["F"]], [["A", "C", "D", "E"], ["F"]], [["A", "C", "D", "F"], ["B"]], [["C", "E", "F"], ["B", "D"]], [["F"], ["A", "B"]]], "leaves": [["A", "B", "F"], ["C", "F"], ["A", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "D"], ["B"]], [["B", "D"], ["E"]]], "leaves": [["B", "D", "E"], ["A", "B", "D"], ["A", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B"], ["C", "D"]], [["A", "B", "C", "D", "E"], ["F"]], [["A", "B", "C", "F"], ["D", "E"]], [["A", "C", "D", "E", "F"], ["B"]], [["B"], ["F"]], [["B", "C", "D", "F"], ["E"]]], "leaves": [["B", "F"], ["B", "C", "D", "E"], ["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A", "C"], ["B"]], [["B", "C"], ["A"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["B", "C"], ["A", "D"]], [["E"], ["B", "D"]]], "leaves": [["A", "B", "C", "D"], ["B", "E"], ["C", "E"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B"]], [["A", "C"], ["B"]], [["B"], ["A"]], [["B", "C"], ["A"]]], "leaves": [["A", "B"], ["A", "C"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["B", "C"], ["E"]]], "leaves": [["B", "C", "E"], ["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]]], "leaves": [["A", "B", "C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["B", "D"]], [["A", "B"], ["C", "D"]], [["B", "D"], ["A", "C"]]], "leaves": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "D"], ["C"]], [["A", "D"], ["C"]], [["B", "D"], ["A", "C"]], [["D"], ["A", "C"]], [["D"], ["B"]]], "leaves": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "D"], ["E"]], [["A", "C"], ["D", "E"]], [["A", "C", "D", "E"], ["B"]], [["C"], ["A"]]], "leaves": [["A", "B", "D", "E"], ["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]], [["C"], ["A"]], [["C"], ["A", "B"]]], "leaves": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]], [["B"], ["D"]], [["D"], ["C"]]], "leaves": [["C", "D"], ["B", "D"], ["A", "B"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["B", "C", "D"], ["E"]]], "leaves": [["B", "C", "D", "E"], ["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B"]], [["B"], ["A"]], [["B", "C"], ["A"]]], "leaves": [["A", "B"], ["A", "C"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["C", "D"]], [["A", "B"], ["C", "D"]], [["B", "C"], ["A", "D"]], [["D"], ["A", "B"]]], "leaves": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A"], ["D"]], [["A", "B", "D", "E", "F"], ["C"]]], "leaves": [["A", "D"], ["A", "B", "C", "E", "F"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "D"], ["C"]], [["B"], ["C"]], [["B"], ["C", "D"]], [["C"], ["D"]]], "leaves": [["C", "D"], ["B", "C"], ["A", "B"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "E"], ["D"]], [["A", "B", "E"], ["C", "D"]], [["B", "C", "D"], ["A", "E"]], [["D"], ["A", "B"]], [["D", "E"], ["A", "C"]]], "leaves": [["A", "B", "D"], ["C", "D", "E"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "C", "D"], ["B"]], [["A", "D"], ["B"]]], "leaves": [["A", "B", "D"], ["A", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "D"], ["E"]], [["A", "C"], ["B", "D"]], [["B", "C"], ["A", "D"]], [["B", "D"], ["C", "E"]], [["D"], ["A", "B"]]], "leaves": [["A", "B", "C", "D", "E"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "F"], ["D"]]], "leaves": [["A", "B", "C", "D", "F"], ["A", "B", "C", "E", "F"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]], [["B"], ["A"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B"], "fds": [[["A"], ["B"]]], "leaves": [["A", "B"]]}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "C"], ["B", "D"]], [["B", "C", "D"], ["A"]], [["B", "D"], ["A", "C"]]], "leaves": [["A", "B", "C", "D"]]}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["B", "C", "D"], ["A", "F"]], [["C"], ["A", "B"]], [["C"], ["B"]], [["C", "D", "E", "F"], ["A"]]], "leaves": [["A", "B", "C"], ["C", "D", "F"], ["B", "C"], ["C", "D", "E"]]}, {"attrs": ["A", "B", "C"], "fds": [[["B"], ["A", "C"]]], "leaves": [["A", "B", "C"]]}], "chase": [{"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "D"], ["C"]], [["C"], ["A", "D"]], [["C", "D"], ["A", "B"]]], "components": [["A", "B", "C"], ["B", "D"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C"], ["D"]], [["A", "B", "D", "E"], ["C"]], [["A", "D"], ["B", "E"]], [["A", "D", "E"], ["B", "C"]]], "components": [["A", "E"], ["B", "C", "D", "E"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "E"], ["D"]], [["B"], ["D", "E"]], [["D", "E"], ["A", "B"]]], "components": [["A", "B", "C", "D"], ["A", "C", "D", "E", "F"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["C", "D"]], [["A", "D", "E"], ["B"]], [["C"], ["A"]], [["C"], ["A", "B"]]], "components": [["A", "B", "C", "E"], ["B", "D", "E"]], "implied": false}, {"attrs": ["A", "B", "C"], "fds": [[["C"], ["B"]]], "components": [["A", "C"], ["B", "C"]], "implied": true}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "D"], ["B", "C"]]], "components": [["A", "B", "D"], ["B", "C", "D"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B"], ["C", "D"]], [["A", "D"], ["B"]], [["B"], ["A"]], [["B", "C", "D", "E"], ["A"]], [["C", "D", "E"], ["A"]], [["D"], ["A"]]], "components": [["A", "B", "C", "E"], ["A", "D", "E"]], "implied": false}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]], [["A", "B", "D"], ["C"]], [["A", "C"], ["B"]], [["A", "C"], ["B", "D"]]], "components": [["A", "B"], ["A", "C", "D"]], "implied": false}, {"attrs": ["A", "B", "C", "D"], "fds": [[["C", "D"], ["A", "B"]]], "components": [["A", "B", "C"], ["B", "D"]], "implied": false}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A", "B"], ["C"]], [["C"], ["B"]]], "components": [["A", "B"], ["A", "C"]], "implied": true}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "F"], ["D", "E"]], [["D"], ["A"]]], "components": [["A", "B"], ["B", "C", "D", "E", "F"]], "implied": false}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B"], ["C", "D"]]], "components": [["A", "B", "C"], ["B", "C", "D"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "F"], ["C"]], [["A", "E", "F"], ["B", "D"]], [["B", "F"], ["D"]], [["C", "E", "F"], ["B", "D"]]], "components": [["A", "E"], ["B", "C", "D", "E", "F"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B"], ["D", "E"]], [["A", "B", "D", "E"], ["C"]], [["A", "C", "D"], ["B", "E"]], [["A", "C", "D", "E"], ["B"]], [["C", "D"], ["E"]], [["C", "D", "E"], ["A"]]], "components": [["A", "B", "C"], ["A", "B", "D", "E"]], "implied": true}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "C", "D"], ["B"]]], "components": [["A", "B", "C"], ["C", "D"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "C"], ["E", "F"]], [["A", "C", "D", "E", "F"], ["B"]], [["B", "C", "D", "F"], ["A", "E"]], [["C"], ["E", "F"]], [["C", "D"], ["A"]]], "components": [["A", "B", "C", "D"], ["B", "E", "F"]], "implied": false}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["B", "C"], ["A"]], [["C"], ["A", "B"]], [["C"], ["B"]]], "components": [["A", "B"], ["A", "C"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["E"], ["D", "F"]]], "components": [["A", "B", "C", "D", "E"], ["D", "F"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "D", "E"], ["C"]], [["B", "C"], ["A", "D"]]], "components": [["A", "B", "C", "D"], ["B", "C", "D", "E"]], "implied": true}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "D", "E"], ["C", "F"]], [["C"], ["A", "B"]], [["D"], ["A", "B"]], [["D"], ["E"]], [["E"], ["A"]]], "components": [["A", "B", "C", "D", "E"], ["C", "F"]], "implied": false}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["C"]], [["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B"], ["C"]], [["B", "C"], ["A"]]], "components": [["A", "C"], ["B", "C"]], "implied": false}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]]], "components": [["A", "C"], ["B", "C", "D"]], "implied": false}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["C", "D"]], [["A", "B", "D"], ["C"]]], "components": [["A", "B"], ["B", "C", "D"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["D", "F"], ["B"]], [["D", "F"], ["E"]]], "components": [["A", "B", "C", "D", "E"], ["E", "F"]], "implied": false}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["B", "D"]], [["A", "B", "C"], ["D"]], [["B", "C"], ["A"]], [["B", "C", "D"], ["A"]]], "components": [["A", "B"], ["B", "C", "D"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B"], ["D", "F"]], [["A", "E"], ["B", "C"]], [["D"], ["E"]], [["D"], ["F"]], [["D", "E", "F"], ["B"]]], "components": [["A", "B", "C", "F"], ["A", "C", "D", "E", "F"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["B", "C"]], [["A", "C"], ["B"]], [["A", "D", "E"], ["C"]], [["B", "E"], ["C"]], [["E"], ["A", "B"]]], "components": [["A", "B", "C", "D"], ["B", "D", "E"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["B"]]], "components": [["A", "B", "C"], ["C", "D", "E"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "C", "D", "E", "F"], ["B"]], [["A", "E"], ["F"]], [["B"], ["D"]]], "components": [["A", "B", "F"], ["A", "C", "D", "E", "F"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["B", "C", "D", "E"], ["A"]], [["B", "E"], ["C", "D"]]], "components": [["A", "B", "C", "E"], ["A", "B", "D", "E"]], "implied": true}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["B", "C", "E"], ["A", "D"]], [["B", "D"], ["A", "E"]]], "components": [["A", "B", "C"], ["C", "D", "E"]], "implied": false}, {"attrs": ["A", "B", "C", "D"], "fds": [[["D"], ["B"]]], "components": [["A", "B"], ["B", "C", "D"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "D"], ["B", "C"]], [["E", "F"], ["A"]]], "components": [["A", "B", "D"], ["C", "D", "E", "F"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["B", "D", "E"], ["C"]]], "components": [["A", "B", "C", "D"], ["A", "C", "E"]], "implied": false}, {"attrs": ["A", "B", "C"], "fds": [[["A", "C"], ["B"]]], "components": [["A", "B"], ["A", "C"]], "implied": false}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "C"], ["B", "D"]], [["A", "C", "D"], ["B"]], [["B", "C", "D"], ["A"]], [["C"], ["A", "D"]], [["D"], ["A", "C"]]], "components": [["A", "B", "C"], ["B", "C", "D"]], "implied": true}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "E"], ["D", "F"]], [["A", "B", "C", "E", "F"], ["D"]], [["B"], ["C"]], [["B", "C", "D", "E"], ["F"]]], "components": [["A", "B", "C"], ["A", "D", "E", "F"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["B", "C"], ["D", "F"]]], "components": [["A", "B", "C", "D", "E"], ["A", "C", "D", "E", "F"]], "implied": false}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["C"]], [["A", "C"], ["B"]], [["B"], ["C"]], [["C"], ["A", "B"]]], "components": [["A", "B"], ["A", "C"]], "implied": true}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "C", "D", "E", "F"], ["B"]], [["B", "C", "D"], ["A", "F"]], [["B", "D", "F"], ["A"]], [["B", "F"], ["A", "D"]], [["E"], ["A", "F"]]], "components": [["A", "B", "C", "D"], ["A", "C", "D", "E", "F"]], "implied": false}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]]], "components": [["A", "B"], ["B", "C"]], "implied": false}, {"attrs": ["A", "B", "C"], "fds": [[["A", "C"], ["B"]], [["B", "C"], ["A"]], [["C"], ["A"]]], "components": [["A", "C"], ["B", "C"]], "implied": true}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["C"], ["A", "D"]]], "components": [["A", "D"], ["B", "C", "D", "E", "F"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "D"], ["C", "E"]], [["B", "E"], ["C", "D"]], [["C"], ["A"]], [["C", "D", "E"], ["A"]], [["C", "E"], ["A"]], [["C", "E"], ["B"]]], "components": [["A", "B", "C"], ["A", "B", "D", "E"]], "implied": false}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "C"], ["D"]], [["B", "C"], ["A", "D"]]], "components": [["A", "B", "C"], ["A", "D"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "E", "F"], ["D"]], [["A", "B", "D", "E"], ["C"]], [["B", "C", "E", "F"], ["A"]], [["C", "D", "E", "F"], ["A", "B"]], [["D"], ["F"]]], "components": [["A", "B", "C", "D"], ["A", "B", "E", "F"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["C"]], [["A", "B", "D", "E"], ["C"]], [["B", "C", "D"], ["A"]], [["E"], ["A", "C"]]], "components": [["A", "B"], ["A", "C", "D", "E"]], "implied": false}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "D"], ["C"]]], "components": [["A", "B", "C"], ["B", "C", "D"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "D"], ["E"]], [["A", "B", "D", "E"], ["C"]], [["A", "B", "E"], ["C"]], [["B"], ["C", "D"]], [["B", "C", "E"], ["A", "D"]], [["D"], ["B", "E"]]], "components": [["A", "B", "C"], ["B", "C", "D", "E"]], "implied": true}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "E"], ["C", "D"]], [["A", "C", "D"], ["E"]], [["B", "C", "D"], ["A"]], [["B", "D", "E"], ["A"]]], "components": [["A", "B"], ["A", "C", "D", "E"]], "implied": false}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "C", "D"], ["B"]], [["B", "C", "D"], ["A"]]], "components": [["A", "B", "C"], ["A", "B", "D"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "E"], ["D"]], [["B", "C", "D", "E"], ["A"]], [["C"], ["E"]], [["C", "E"], ["B", "D"]], [["E"], ["A"]]], "components": [["A", "B", "C"], ["A", "C", "D", "E"]], "implied": true}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["B", "C"], ["A"]]], "components": [["A", "B"], ["B", "C"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "D", "E"], ["C"]], [["B", "D"], ["C"]], [["C", "D", "E"], ["A", "B"]]], "components": [["A", "B", "E"], ["C", "D", "E"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["C", "D"], ["B"]]], "components": [["A", "B", "C"], ["A", "C", "D", "E"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "E"], ["D"]], [["A", "E"], ["B"]]], "components": [["A", "B", "C", "D"], ["A", "B", "C", "E"]], "implied": false}, {"attrs": ["A", "B", "C"], "fds": [[["A", "C"], ["B"]], [["B", "C"], ["A"]]], "components": [["A", "C"], ["B", "C"]], "implied": false}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "D"], ["C"]], [["B"], ["C", "D"]]], "components": [["A", "B"], ["B", "C", "D"]], "implied": true}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["C"]]], "components": [["A", "C"], ["B", "C"]], "implied": false}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B", "C"], ["A"]]], "components": [["A", "B"], ["A", "C"]], "implied": true}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B"], ["E"]], [["A", "B", "C", "E", "F"], ["D"]], [["B", "C", "F"], ["A"]], [["C"], ["D", "E"]], [["F"], ["A", "B"]]], "components": [["A", "B", "C", "E"], ["B", "D", "E", "F"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["D", "E"], ["A"]]], "components": [["A", "B", "C"], ["C", "D", "E"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["B"], ["A", "E"]], [["E"], ["D"]]], "components": [["A", "B", "C", "D"], ["A", "C", "D", "E"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C", "F"], ["D", "E"]], [["B", "C", "D", "E", "F"], ["A"]], [["C", "D"], ["A", "E"]]], "components": [["A", "B", "C", "D", "E"], ["B", "E", "F"]], "implied": false}, {"attrs": ["A", "B", "C", "D"], "fds": [[["B", "C", "D"], ["A"]]], "components": [["A", "B"], ["B", "C", "D"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B"], ["C", "D"]], [["A", "B", "C", "D"], ["E"]], [["A", "B", "D", "E"], ["C"]], [["A", "C", "D", "E"], ["B"]], [["C"], ["D", "E"]], [["C", "D"], ["E"]]], "components": [["A", "D"], ["B", "C", "D", "E"]], "implied": false}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B"]], [["A", "C"], ["B"]], [["B"], ["A"]]], "components": [["A", "B"], ["A", "C"]], "implied": true}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A"], ["C", "D"]], [["A", "B"], ["C"]], [["A", "B"], ["C", "D"]], [["A", "C", "D"], ["B"]]], "components": [["A", "B", "C"], ["A", "C", "D"]], "implied": true}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B"]], [["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B"], ["A", "C"]]], "components": [["A", "B"], ["B", "C"]], "implied": true}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "D", "E"], ["C", "F"]], [["A", "D", "F"], ["B", "C"]], [["B", "C", "D", "E"], ["F"]], [["B", "F"], ["E"]], [["C", "D"], ["F"]]], "components": [["A", "B", "C", "D", "E"], ["A", "B", "C", "E", "F"]], "implied": false}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]]], "components": [["A", "B"], ["B", "C"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A"], ["B"]], [["A", "B", "E"], ["C", "D"]], [["A", "C", "D"], ["B", "E"]], [["B", "C", "D"], ["A", "E"]], [["B", "E"], ["A", "D"]], [["C"], ["E"]]], "components": [["A", "B", "D"], ["A", "C", "D", "E"]], "implied": true}, {"attrs": ["A", "B", "C", "D", "E"], "fds": [[["A", "B", "C", "E"], ["D"]], [["B", "C", "D"], ["A"]], [["B", "C", "E"], ["A", "D"]], [["D", "E"], ["A", "B"]]], "components": [["A", "B", "C", "D"], ["C", "E"]], "implied": false}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B"]], [["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B", "C"], ["A"]], [["C"], ["A"]]], "components": [["A", "B"], ["B", "C"]], "implied": false}, {"attrs": ["A", "B", "C", "D"], "fds": [[["A", "B", "D"], ["C"]], [["A", "C"], ["B", "D"]]], "components": [["A", "C"], ["B", "C", "D"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A", "B", "C"], ["E", "F"]], [["A", "B", "D"], ["C"]], [["A", "B", "F"], ["D", "E"]], [["A", "C", "E", "F"], ["D"]], [["F"], ["B", "E"]]], "components": [["A", "B", "E"], ["A", "C", "D", "E", "F"]], "implied": false}, {"attrs": ["A", "B", "C"], "fds": [[["A"], ["B", "C"]], [["A", "C"], ["B"]], [["B", "C"], ["A"]]], "components": [["A", "B"], ["B", "C"]], "implied": false}, {"attrs": ["A", "B", "C", "D", "E", "F"], "fds": [[["A"], ["B", "F"]], [["A", "D", "E"], ["B", "F"]], [["B", "D", "E", "F"], ["A"]]], "components": [["A", "B", "F"], ["B", "C", "D", "E", "F"]], "implied": false}, {"attrs": ["A", "B", "C"], "fds": [[["A", "B"], ["C"]], [["A", "C"], ["B"]], [["B"], ["A", "C"]], [["B"], ["C"]], [["B", "C"], ["A"]], [["C"], ["A", "B"]]], "components": [["A", "C"], ["B", "C"]], "implied": true}]}

"##;
