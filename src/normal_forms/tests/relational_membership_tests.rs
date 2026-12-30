//! ETNF, RFNF, SKNF and DKNF against the `nf.classical.*` contracts, and BCNF
//! decomposition against brute-force closure.

use normal_forms::relational::decomposition::is_lossless_decomposition;
use normal_forms::relational::extensions::{
    check_etnf, check_rfnf, check_sknf, decompose_bcnf_tree, screen_dknf, NfDecision,
};
use normal_forms::relational::schema::{
    attr_set, AttrSet, FunctionalDependency, JoinDependency, RelationalError, RelationalSchema,
};
use std::collections::BTreeMap;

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
    // Key AB. The JD has the superkey component AB, which misses C, and the
    // two dependencies together imply no further FD.
    let s = schema("ABC", &[("AB", "C")]);
    let partial = [jd("ABC", &["AB", "BC", "AC"])];
    assert_eq!(check_etnf(&s, &partial).unwrap(), NfDecision::Holds);
    assert!(violated(&check_rfnf(&s, Some(&partial)).unwrap()));

    let s = schema("ABCD", &[("AB", "CD")]);
    let covering = [jd("ABCD", &["ABC", "ABD"])];
    assert_eq!(check_etnf(&s, &covering).unwrap(), NfDecision::Holds);
    assert_eq!(check_rfnf(&s, Some(&covering)).unwrap(), NfDecision::Holds);
}

#[test]
fn bcnf_is_read_from_the_fds_and_jds_together() {
    // Joining two tuples that share C keeps AB and swaps D, so AB -> CD
    // forces C -> D, and C is not a superkey.
    let s = schema("ABCD", &[("AB", "CD")]);
    let jds = [jd("ABCD", &["ABC", "CD"])];
    assert!(violated(&check_etnf(&s, &jds).unwrap()));
    assert!(violated(&check_rfnf(&s, Some(&jds)).unwrap()));
    assert!(violated(&check_sknf(&s, Some(&jds)).unwrap()));
    assert_eq!(check_etnf(&s, &[]).unwrap(), NfDecision::Holds);
}

#[test]
fn a_combined_theory_beyond_the_attribute_bound_is_undecided() {
    let s = schema("ABCDEFGHIJKLM", &[("A", "BCDEFGHIJKLM")]);
    let jds = [jd("ABCDEFGHIJKLM", &["ABCDEFG", "AHIJKLM"])];
    assert!(undecided(&check_etnf(&s, &jds).unwrap()));
    assert!(undecided(&check_rfnf(&s, Some(&jds)).unwrap()));
    assert!(undecided(&check_sknf(&s, Some(&jds)).unwrap()));
}

/// Verdicts from the definitions, over every relation on ABC with values
/// {0, 1}. Two tuples refute an FD, so two values per attribute are enough.
#[test]
fn etnf_and_rfnf_match_brute_force_on_three_attributes() {
    let heading = set("ABC");
    let bits = |x: &AttrSet| {
        x.iter()
            .map(|n| 1u32 << (n.as_bytes()[0] - b'A'))
            .sum::<u32>()
    };
    let tuples = |r: u32| (0..8u32).filter(move |t| r >> t & 1 == 1);
    let satisfies_fd = |r: u32, x: u32, y: u32| {
        tuples(r).all(|t| tuples(r).all(|u| (t ^ u) & x != 0 || (t ^ u) & y == 0))
    };
    let satisfies_jd = |r: u32, parts: &[u32]| {
        (0..8u32).all(|t| {
            r >> t & 1 == 1 || !parts.iter().all(|c| tuples(r).any(|u| (t ^ u) & c == 0))
        })
    };
    let fds: Vec<FunctionalDependency> = subsets(&heading)
        .into_iter()
        .filter(|x| !x.is_empty())
        .flat_map(|x| {
            let rest: Vec<String> = heading.difference(&x).cloned().collect();
            rest.into_iter()
                .map(move |a| FunctionalDependency::new(x.clone(), attr_set([a])).unwrap())
        })
        .collect();
    let jds: Vec<_> = (0..64u32)
        .filter_map(|pick| {
            let parts = subsets(&heading)[1..7]
                .iter()
                .enumerate()
                .filter(|(i, _)| pick >> i & 1 == 1)
                .map(|(_, c)| c.clone())
                .collect();
            let jd = JoinDependency::new(heading.clone(), parts).ok()?;
            let parts: Vec<u32> = jd.components.iter().map(&bits).collect();
            let legal: Vec<bool> = (0..256).map(|r| satisfies_jd(r, &parts)).collect();
            Some((jd, parts, legal))
        })
        .collect();
    let relations = |test: &dyn Fn(u32) -> bool| (0..256u32).map(test).collect::<Vec<bool>>();
    let fd_holds: Vec<Vec<Vec<bool>>> = (0..8)
        .map(|x| (0..8).map(|y| relations(&|r| satisfies_fd(r, x, y))).collect())
        .collect();
    let mut seen = [0usize; 4];
    for pick in 0..1u32 << fds.len() {
        let chosen: Vec<_> = fds
            .iter()
            .enumerate()
            .filter(|(i, _)| pick >> i & 1 == 1)
            .map(|(_, fd)| fd.clone())
            .collect();
        let s = RelationalSchema::new(heading.clone(), chosen.iter().cloned().collect());
        let fd_legal = relations(&|r| {
            chosen.iter().all(|fd| {
                fd_holds[bits(&fd.determinant) as usize][bits(&fd.dependent) as usize][r as usize]
            })
        });
        for (jd, parts, jd_legal) in &jds {
            let legal: Vec<usize> = (0..256).filter(|r| fd_legal[*r] && jd_legal[*r]).collect();
            let implied =
                |x: u32, y: u32| legal.iter().all(|r| fd_holds[x as usize][y as usize][*r]);
            let bcnf = (0..8u32).all(|x| {
                implied(x, 7) || (0..3).all(|a| x >> a & 1 == 1 || !implied(x, 1 << a))
            });
            let covered = parts
                .iter()
                .filter(|c| implied(**c, 7))
                .fold(0, |acc, c| acc | c);
            let etnf = bcnf && parts.iter().any(|c| implied(*c, 7));
            let rfnf = bcnf && covered == 7;
            let jds = std::slice::from_ref(jd);
            let holds = |d: NfDecision| {
                assert!(!undecided(&d), "{s:?} {jd:?}");
                d == NfDecision::Holds
            };
            assert_eq!(holds(check_etnf(&s, jds).unwrap()), etnf, "{s:?} {jd:?}");
            assert_eq!(
                holds(check_rfnf(&s, Some(jds)).unwrap()),
                rfnf,
                "{s:?} {jd:?}"
            );
            seen[usize::from(etnf) + 2 * usize::from(rfnf)] += 1;
        }
    }
    // Neither, ETNF only, both. RFNF implies ETNF.
    assert!(seen[0] > 0 && seen[1] > 0 && seen[3] > 0, "{seen:?}");
    assert_eq!(seen[2], 0);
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
    // A keyword does not show that domains and keys fail to imply it.
    assert!(undecided(&screen_dknf(&s, &["aggregate_count >= 0"])));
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
fn bcnf_leaves_keep_the_domains_of_their_attributes() {
    let base = schema("ABCD", &[("A", "B"), ("B", "C")]);
    let domains: BTreeMap<String, String> = [("A", "int"), ("B", "text"), ("C", "date"), ("D", "int")]
        .map(|(a, d)| (a.to_string(), d.to_string()))
        .into();
    let s = RelationalSchema::with_domains(base.attributes, base.dependencies, domains.clone());
    let leaves = decompose_bcnf_tree(&s);
    assert!(leaves.len() > 1);
    for leaf in leaves {
        let kept = leaf.attribute_domains.expect("domains are declared");
        assert!(kept.keys().eq(leaf.attributes.iter()));
        assert!(kept.iter().all(|(a, d)| domains[a] == *d));
    }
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
