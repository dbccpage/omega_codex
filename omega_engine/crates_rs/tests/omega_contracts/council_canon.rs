//! Council canon gate: the live canon passes, and each injected defect is refused by name.
//! AuthorityEffect: None.

use omega_contracts::council_canon::{check, CanonRefusal};

const SPEC: &str = include_str!(
    "../../../../omega_engine_governance/infrastructure/council/council_relations.v1.yaml"
);
const CANON: &str = include_str!(
    "../../../../omega_engine_governance/anomalon_councils/documentation/councils.yaml"
);

fn refusals(spec: &str, canon: &str) -> Vec<CanonRefusal> {
    check(spec, canon).expect_err("injected defect must be refused")
}

#[test]
fn live_canon_satisfies_declared_keys_fds_and_bcnf() {
    let report = check(SPEC, CANON).expect("live canon");
    let rows: Vec<_> = report
        .relations
        .iter()
        .map(|(n, c)| (n.as_str(), *c))
        .collect();
    assert_eq!(
        rows,
        [
            ("levels", 5),
            ("roles", 7),
            ("councils", 79),
            ("members", 313)
        ]
    );
    assert_eq!(report.foreign_keys_checked, 4);
}

#[test]
fn duplicate_council_id_is_refused_naming_the_id() {
    // Restore the historical defect: panepistimion back on id 10.
    let injected = CANON.replacen(
        "- id: panepistimion\n  council_id: 116\n",
        "- id: panepistimion\n  council_id: 10\n",
        1,
    );
    assert_ne!(injected, CANON);
    let r = refusals(SPEC, &injected);
    assert!(
        r.iter().any(
            |x| matches!(x, CanonRefusal::DuplicateKey { relation, key, value }
            if relation == "councils" && key == "council_id" && value == "10")
        ),
        "{r:?}"
    );
    assert!(r.iter().any(|x| x
        .to_string()
        .contains("DUPLICATE_KEY: councils.council_id = 10")));
}

#[test]
fn bcnf_violation_is_refused_naming_the_dependency() {
    // Keep voting_weight in members: role -> voting_weight has a non-superkey determinant.
    let spec = SPEC
        .replace(
            "columns: {member_id: member_id, council_id: council_id, role: role, handle: handle, curator_archetype: curator_archetype}",
            "columns: {member_id: member_id, council_id: council_id, role: role, handle: handle, curator_archetype: curator_archetype, voting_weight: voting_weight}",
        )
        .replace(
            "      - {determinant: [council_id, role], dependent: [member_id]}\n    excluded_attributes:",
            "      - {determinant: [council_id, role], dependent: [member_id]}\n      - {determinant: [role], dependent: [voting_weight]}\n    excluded_attributes:",
        );
    let r = refusals(&spec, CANON);
    assert!(
        r.iter()
            .any(|x| matches!(x, CanonRefusal::BcnfViolation { relation, fd }
            if relation == "members" && fd == "role -> voting_weight")),
        "{r:?}"
    );
}

#[test]
fn declared_dependency_that_the_instance_breaks_is_named() {
    // Declare handle -> slug, then give two councils the same handle.
    let spec = SPEC.replacen(
        "      - {determinant: [slug], dependent: [council_id]}\n    excluded_attributes:\n      level:",
        "      - {determinant: [slug], dependent: [council_id]}\n      - {determinant: [handle], dependent: [slug]}\n    excluded_attributes:\n      level:",
        1,
    );
    assert_ne!(spec, SPEC);
    assert!(
        check(&spec, CANON).is_ok(),
        "handle -> slug holds in the live canon"
    );
    let injected = CANON.replacen(
        "  handle: procurator-pc\n  level: 3",
        "  handle: procurator-ec\n  level: 3",
        1,
    );
    assert_ne!(injected, CANON);
    let r = refusals(&spec, &injected);
    assert!(
        r.iter().any(|x| matches!(x, CanonRefusal::FdViolatedByInstance { relation, fd, determinant_value }
            if relation == "councils" && fd == "handle -> slug" && determinant_value == "procurator-ec")),
        "{r:?}"
    );
}

#[test]
fn dangling_member_council_is_refused() {
    let injected = CANON.replacen(
        "- member_id: 116_procurator\n  council_id: 116\n",
        "- member_id: 116_procurator\n  council_id: 9999\n",
        1,
    );
    assert_ne!(injected, CANON);
    let r = refusals(SPEC, &injected);
    assert!(
        r.iter().any(
            |x| matches!(x, CanonRefusal::DanglingForeignKey { relation, value, .. }
        if relation == "members" && value == "9999")
        ),
        "{r:?}"
    );
}

#[test]
fn key_not_implied_by_fds_is_refused() {
    let spec = SPEC.replace(
        "      - {determinant: [slug], dependent: [council_id]}\n    excluded_attributes:\n      level:",
        "    excluded_attributes:\n      level:",
    );
    // slug is declared a key but no FD makes it one.
    let r = refusals(&spec, CANON);
    assert!(
        r.iter().any(
            |x| matches!(x, CanonRefusal::KeyNotImpliedByFds { relation, key }
        if relation == "councils" && key == "slug")
        ),
        "{r:?}"
    );
}
