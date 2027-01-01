//! The same observation is counted once (port of omega_codex DER-13001).
//!
//! Defect caught: a second name, digest or session for one observation, a relay,
//! or a report about another predicate passing a two-witness contract.
//! The fixtures are those of `lean4/Reasoning/ObservationIdentity.lean`. The
//! exhaustive test runs every list of up to three reports drawn from 48 shapes
//! (112,945 lists) and checks the count against an oracle written here, and the
//! Lean laws: tags, duplicates and relays of bound reports change nothing, and
//! the count is at most the number of bound reports.
//! AuthorityEffect: None.

use omega_woland::observation_identity::{
    bind, bound_count, two_witnesses, witness_count, Report, Unbound,
};

fn rep(tag: &str, predicate: &str, span: Option<(u64, u64)>, lineage: &[&str]) -> Report {
    Report {
        tag: tag.into(),
        subject: "s1".into(),
        predicate: predicate.into(),
        span,
        lineage: lineage.iter().map(|s| s.to_string()).collect(),
    }
}

fn from_origin(tag: &str, origin: &str) -> Report {
    rep(tag, "p2", Some((0, 10)), &[origin])
}

#[test]
fn lean_fixtures() {
    let six: Vec<Report> = (0..6)
        .map(|t| from_origin(&format!("session-{t}"), "o7"))
        .collect();
    assert_eq!(
        (
            witness_count("s1", "p2", &six),
            bound_count("s1", "p2", &six)
        ),
        (1, 6)
    );
    assert!(!two_witnesses("s1", "p2", &six));
    let two = [
        from_origin("a", "o7"),
        from_origin("b", "o8"),
        from_origin("c", "o7"),
    ];
    assert_eq!(witness_count("s1", "p2", &two), 2);
    assert!(two_witnesses("s1", "p2", &two));
    assert_eq!(
        witness_count(
            "s1",
            "p2",
            &[
                from_origin("a", "o7"),
                rep("b", "p3", Some((0, 10)), &["o8"])
            ]
        ),
        1
    );
    let unbound = [
        from_origin("a", "o7"),
        rep("b", "p2", None, &["o8"]),
        rep("c", "p2", Some((5, 5)), &["o9"]),
        rep("d", "p2", Some((0, 10)), &[]),
    ];
    assert_eq!(witness_count("s1", "p2", &unbound), 1);
    let codes: Vec<&str> = unbound[1..]
        .iter()
        .map(|r| bind(r).unwrap_err().code())
        .collect();
    assert_eq!(
        codes,
        ["REPORT_NO_SPAN", "REPORT_EMPTY_SPAN", "REPORT_NO_LINEAGE"]
    );
    let spans = [
        rep("a", "p2", Some((0, 5)), &["o7"]),
        rep("b", "p2", Some((5, 10)), &["o7"]),
    ];
    assert_eq!(witness_count("s1", "p2", &spans), 1);
    let relayed = [
        from_origin("a", "o7").relayed_by("r3"),
        from_origin("b", "o7").relayed_by("r3").relayed_by("r4"),
        from_origin("c", "o8"),
    ];
    assert_eq!(witness_count("s1", "p2", &relayed), 2);
    // relay_unbound_counterexample: an unbound report, relayed, would make the relay an origin.
    let orphan = rep("a", "p2", Some((0, 10)), &[]);
    assert_eq!(bind(&orphan), Err(Unbound::NoLineage));
    assert_eq!(witness_count("s1", "p2", std::slice::from_ref(&orphan)), 0);
    assert_eq!(witness_count("s1", "p2", &[orphan.relayed_by("r3")]), 1);
}

/// The 48 shapes: 2 tags x 2 predicates x 3 spans x 4 lineages.
fn shapes() -> Vec<Report> {
    let spans = [None, Some((3, 3)), Some((0, 4))];
    let lineages: [&[&str]; 4] = [&[], &["o1"], &["o2"], &["r9", "o1"]];
    let mut out = Vec::new();
    for tag in ["t0", "t1"] {
        for p in ["p2", "p3"] {
            for span in spans {
                for l in lineages {
                    out.push(rep(tag, p, span, l));
                }
            }
        }
    }
    out
}

/// Oracle: origins of reports about (s1, p2) with a span of positive length and a
/// non-empty lineage, sorted and deduplicated.
fn oracle(rs: &[Report]) -> usize {
    let mut o: Vec<String> = rs
        .iter()
        .filter(|r| r.subject == "s1" && r.predicate == "p2")
        .filter(|r| matches!(r.span, Some((a, b)) if a < b))
        .filter_map(|r| r.lineage.last().cloned())
        .collect();
    o.sort();
    o.dedup();
    o.len()
}

#[test]
fn every_short_list_agrees_with_the_oracle_and_the_laws() {
    let sh = shapes();
    assert_eq!(sh.len(), 48);
    let mut lists: Vec<Vec<Report>> = vec![vec![]];
    for a in &sh {
        lists.push(vec![a.clone()]);
        for b in &sh {
            lists.push(vec![a.clone(), b.clone()]);
            for c in &sh {
                lists.push(vec![a.clone(), b.clone(), c.clone()]);
            }
        }
    }
    assert_eq!(lists.len(), 1 + 48 + 48 * 48 + 48 * 48 * 48);
    let mut two = 0usize;
    for rs in &lists {
        let n = witness_count("s1", "p2", rs);
        assert_eq!(n, oracle(rs), "{rs:?}");
        assert!(n <= bound_count("s1", "p2", rs));
        // tag_invariant
        let retagged: Vec<Report> = rs
            .iter()
            .map(|r| Report {
                tag: format!("x-{}", r.tag),
                ..r.clone()
            })
            .collect();
        assert_eq!(witness_count("s1", "p2", &retagged), n);
        if let Some(first) = rs.first() {
            // duplicate_invariant
            let mut dup = rs.clone();
            dup.push(first.clone());
            assert_eq!(witness_count("s1", "p2", &dup), n);
            // relay_invariant, for a report with a lineage
            if !first.lineage.is_empty() {
                let mut rel = rs.clone();
                rel[0] = first.relayed_by("r5");
                assert_eq!(witness_count("s1", "p2", &rel), n);
            }
        }
        two += two_witnesses("s1", "p2", rs) as usize;
    }
    // Two witnesses need a bound p2 report from o1 (4 shapes) and one from o2 (2 shapes):
    // 2 * 4 * 2 pairs, and 48^3 + 42^3 - 44^3 - 46^3 triples.
    assert_eq!(
        two,
        2 * 4 * 2 + (48 * 48 * 48 + 42 * 42 * 42 - 44 * 44 * 44 - 46 * 46 * 46)
    );
    assert_eq!(two, 2176);
}
