//! ETNF, RFNF, SKNF and DKNF against the `nf.classical.*` contracts, and BCNF
//! decomposition against brute-force closure.

use normal_forms::relational::decomposition::is_lossless_decomposition;
use normal_forms::relational::extensions::{
    check_etnf, check_rfnf, check_sknf, decompose_bcnf_tree, screen_dknf, NfDecision,
};
use normal_forms::relational::schema::{
    attr_set, AttrSet, FunctionalDependency, JoinDependency, RelationalError, RelationalSchema,
};

fn set(names: &str) -> AttrSet {
    attr_set(names.chars().map(String::from))
}

fn schema(heading: &str, fds: &[(&str, &str)]) -> RelationalSchema {
    RelationalSchema::new(
        set(heading),
        fds.iter()
            .map(|(x, y)| FunctionalDependency::new(set(x), set(y)).unwrap())
            .collect(),
    )
}

fn jd(heading: &str, components: &[&str]) -> JoinDependency {
    JoinDependency::new(set(heading), components.iter().map(|c| set(c)).collect()).unwrap()
}

fn violated(decision: &NfDecision) -> bool {
    matches!(decision, NfDecision::Violated(_))
}

fn undecided(decision: &NfDecision) -> bool {
    matches!(decision, NfDecision::Undecided(_))
}

#[test]
fn every_form_requires_bcnf() {
    // 3NF and not BCNF: C is prime, and C -> B has a non-superkey determinant.
    let s = schema("ABC", &[("AB", "C"), ("C", "B")]);
    assert!(violated(&check_etnf(&s, &[]).unwrap()));
    assert!(violated(&check_rfnf(&s, Some(&[])).unwrap()));
    assert!(violated(&check_rfnf(&s, None).unwrap()));
    assert!(violated(&check_sknf(&s, None).unwrap()));
    assert!(violated(&screen_dknf(&s, &[])));
}

#[test]
fn etnf_needs_one_superkey_component_and_rfnf_a_superkey_cover() {
    // Keys AB. The first JD has the superkey component ABC, which misses D.
    let s = schema("ABCD", &[("AB", "CD")]);
    let partial = [jd("ABCD", &["ABC", "CD"])];
    assert_eq!(check_etnf(&s, &partial).unwrap(), NfDecision::Holds);
    assert!(violated(&check_rfnf(&s, Some(&partial)).unwrap()));

    let covering = [jd("ABCD", &["ABC", "ABD"])];
    assert_eq!(check_rfnf(&s, Some(&covering)).unwrap(), NfDecision::Holds);

    let none = [jd("ABCD", &["AC", "BD"])];
    assert!(violated(&check_etnf(&s, &none).unwrap()));
    assert!(violated(&check_rfnf(&s, Some(&none)).unwrap()));
}

#[test]
fn undeclared_theories_are_not_decisions() {
    let s = schema("ABC", &[("A", "BC")]);
    assert!(undecided(&check_rfnf(&s, None).unwrap()));
    assert_eq!(check_rfnf(&s, Some(&[])).unwrap(), NfDecision::Holds);
    assert_eq!(check_sknf(&s, None).unwrap(), NfDecision::Holds);
    // BC is not a superkey, but the JD is reducible to (AB, AC), so it does
    // not refute SKNF.
    let reducible = [jd("ABC", &["AB", "AC", "BC"])];
    assert!(undecided(&check_sknf(&s, Some(&reducible)).unwrap()));
    assert!(undecided(&screen_dknf(&s, &["quantity >= 0"])));
    assert!(violated(&screen_dknf(&s, &["Totals AGGREGATE per day"])));
}

#[test]
fn join_dependencies_over_another_heading_are_refused() {
    let s = schema("ABC", &[("A", "BC")]);
    let other = [jd("AB", &["A", "B"])];
    let mismatch = |r: Result<NfDecision, RelationalError>| {
        matches!(r, Err(RelationalError::HeadingMismatch { .. }))
    };
    assert!(mismatch(check_etnf(&s, &other)));
    assert!(mismatch(check_rfnf(&s, Some(&other))));
    assert!(mismatch(check_sknf(&s, Some(&other))));
}

fn subsets(heading: &AttrSet) -> Vec<AttrSet> {
    let names: Vec<_> = heading.iter().cloned().collect();
    (0..1u32 << names.len())
        .map(|bits| {
            names
                .iter()
                .enumerate()
                .filter(|(i, _)| bits >> i & 1 == 1)
                .map(|(_, n)| n.clone())
                .collect()
        })
        .collect()
}

/// BCNF of a projection, from the definition and the original FDs.
fn projection_is_bcnf(original: &RelationalSchema, part: &AttrSet) -> bool {
    subsets(part).iter().all(|x| {
        let closure = original.attribute_closure(x);
        let inside: AttrSet = closure.intersection(part).cloned().collect();
        inside == *x || inside == *part
    })
}

#[test]
fn bcnf_leaves_see_dependencies_implied_through_removed_attributes() {
    // A -> C is implied through B. Splitting off AB leaves ACD, where A -> C
    // still has a non-superkey determinant.
    let s = schema("ABCD", &[("A", "B"), ("B", "C")]);
    let leaves = decompose_bcnf_tree(&s);
    assert!(!projection_is_bcnf(&s, &set("ACD")));
    assert!(leaves.iter().all(|l| projection_is_bcnf(&s, &l.attributes)));
}

#[test]
fn bcnf_decomposition_is_bcnf_and_lossless_on_every_small_schema() {
    // Every set of at most three FDs X -> a over four attributes.
    let heading = set("ABCD");
    let fds: Vec<FunctionalDependency> = subsets(&heading)
        .into_iter()
        .filter(|x| !x.is_empty())
        .flat_map(|x| {
            let rest: Vec<String> = heading.difference(&x).cloned().collect();
            rest.into_iter()
                .map(move |a| FunctionalDependency::new(x.clone(), attr_set([a])).unwrap())
        })
        .collect();
    assert_eq!(fds.len(), 28);
    let mut split = 0;
    for i in 0..fds.len() {
        for j in i..fds.len() {
            for k in j..fds.len() {
                let chosen = [&fds[i], &fds[j], &fds[k]];
                let s =
                    RelationalSchema::new(heading.clone(), chosen.into_iter().cloned().collect());
                let parts: Vec<AttrSet> = decompose_bcnf_tree(&s)
                    .into_iter()
                    .map(|l| l.attributes)
                    .collect();
                assert!(
                    parts.iter().all(|p| projection_is_bcnf(&s, p)),
                    "{s:?} {parts:?}"
                );
                if parts.len() > 1 {
                    split += 1;
                    assert!(
                        is_lossless_decomposition(&s, &parts).unwrap(),
                        "{s:?} {parts:?}"
                    );
                }
            }
        }
    }
    assert!(split > 1000, "{split}");
}
