//! Mathematical acquisition and training admission (ALEPHIR phase 10.1D/E):
//! the pure half. What a discovered duplicate relationship is called, how
//! families are formed, how records are grouped against split leakage, how a
//! record is assigned to a split, and which admission state it gets.
//!
//! A relationship is not its evidence: `relation` names what holds,
//! `evidence` (in the record) names what checked it. A verified relationship
//! is not by that fact a training example: admission is a separate decision
//! with its own checks.
//!
//! AuthorityEffect: None.

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

pub const RELATIONSHIP_SCHEMA: &str = "aleph_ir.acquired-relationship/v1";
pub const FAMILY_SCHEMA: &str = "aleph_ir.acquired-family/v1";
pub const ACQUISITION_MANIFEST_SCHEMA: &str = "aleph_ir.acquisition-manifest/v1";
pub const DATASET_MANIFEST_SCHEMA: &str = "aleph_ir.dataset-manifest/v1";
pub const ADMISSION_POLICY: &str = "aleph_ir.training-admission/v1";

/// Relationship taxonomy (phase 10.1D table, reduced to what this corpus's
/// evidence can produce; the remaining names are reserved and never emitted
/// without their own checker).
pub mod relation {
    /// Types kernel-definitionally equal (declaration-wide `rfl` replayed by
    /// the bound verifier) in one named Lean environment.
    pub const DEFINITIONALLY_EQUIVALENT_TYPE: &str = "DEFINITIONALLY_EQUIVALENT_TYPE";
    /// Equal normalized statement keys, not (yet) checked by the kernel.
    pub const STRUCTURAL_CANDIDATE: &str = "STRUCTURAL_CANDIDATE";
    /// A verifier row with a separating counterexample.
    pub const REFUTED_RELATIONSHIP: &str = "REFUTED_RELATIONSHIP";
    /// Checked but neither established nor refuted.
    pub const UNRESOLVED: &str = "UNRESOLVED";
    /// A kernel-definitional pair whose statements are the same expression
    /// (equal content address) with the same universe parameter list.
    pub const EXACT_STATEMENT: &str = "EXACT_STATEMENT";
    /// One side is a definition whose value is the other constant
    /// (`abbrev X := Y`): a compatibility presentation.
    pub const COMPATIBILITY_ALIAS: &str = "COMPATIBILITY_ALIAS";
    /// Reserved: no checker in this phase emits them.
    pub const RESERVED: [&str; 6] = [
        "PROPOSITIONAL_EQUIVALENCE",
        "IMPLICATION",
        "SPECIALIZATION",
        "GENERALIZATION",
        "EQUIVALENT_VALUE",
        "PROOF_REUSE",
    ];
}

/// Admission states (phase 10.1E). One per record; the order is not a ladder.
pub mod state {
    pub const DISCOVERED: &str = "DISCOVERED";
    pub const SEARCH_ONLY: &str = "SEARCH_ONLY";
    pub const VERIFICATION_PENDING: &str = "VERIFICATION_PENDING";
    pub const VERIFIED_RELATIONSHIP: &str = "VERIFIED_RELATIONSHIP";
    pub const TRAINING_ELIGIBLE: &str = "TRAINING_ELIGIBLE";
    pub const QUARANTINED: &str = "QUARANTINED";
    pub const REVOKED: &str = "REVOKED";
}

/// What a verdict row of `aleph-ir audit` establishes for one pair.
/// `bound`: the pair's replay binding held. Only a promoted, bound,
/// kernel-definitional row verifies; a row that was not replayed leaves the
/// pair a candidate pending verification.
pub fn relation_of(verdict_class: &str, promoted: bool, bound: bool) -> (&'static str, &'static str) {
    match (verdict_class, promoted, bound) {
        ("kernel-definitional", true, true) => (relation::DEFINITIONALLY_EQUIVALENT_TYPE, state::VERIFIED_RELATIONSHIP),
        ("verified-separating-counterexample", _, true) => (relation::REFUTED_RELATIONSHIP, state::VERIFIED_RELATIONSHIP),
        ("not-replayed", _, _) | (_, _, false) => (relation::STRUCTURAL_CANDIDATE, state::VERIFICATION_PENDING),
        _ => (relation::UNRESOLVED, state::VERIFICATION_PENDING),
    }
}

/// Disjoint-set over names (leakage groups).
#[derive(Default)]
pub struct Groups {
    parent: BTreeMap<String, String>,
}

impl Groups {
    fn find(&mut self, x: &str) -> String {
        let mut cur = x.to_owned();
        let mut path = Vec::new();
        loop {
            let p = self.parent.entry(cur.clone()).or_insert_with(|| cur.clone()).clone();
            if p == cur {
                break;
            }
            path.push(cur);
            cur = p;
        }
        for q in path {
            self.parent.insert(q, cur.clone());
        }
        cur
    }
    pub fn union(&mut self, a: &str, b: &str) {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra != rb {
            // smallest name is the root: deterministic group ids
            let (lo, hi) = if ra < rb { (ra, rb) } else { (rb, ra) };
            self.parent.insert(hi, lo);
        }
    }
    pub fn add(&mut self, a: &str) {
        self.find(a);
    }
    /// Group id (its smallest member name) of every name seen.
    pub fn assignment(&mut self) -> BTreeMap<String, String> {
        let names: Vec<String> = self.parent.keys().cloned().collect();
        names.into_iter().map(|n| {
            let r = self.find(&n);
            (n, r)
        }).collect()
    }
}

/// One declaration's leakage keys: every pair of declarations sharing any key
/// is put in one group (same family, same statement digest, same normalized
/// statement key). This controls KNOWN leakage only; it does not establish
/// semantic non-leakage (a renamed restatement with a different normal form
/// is not caught).
pub struct LeakKeys<'a> {
    pub name: &'a str,
    pub family: Option<&'a str>,
    pub type_sha256: &'a str,
    pub l2a_key: Option<&'a str>,
}

pub fn leakage_groups(items: &[LeakKeys<'_>]) -> BTreeMap<String, String> {
    let mut g = Groups::default();
    let mut first: BTreeMap<String, &str> = BTreeMap::new();
    for it in items {
        g.add(it.name);
        // an absent statement reference is no key: it must not join records
        let mut keys = if it.type_sha256.is_empty() { Vec::new() } else { vec![format!("t:{}", it.type_sha256)] };
        if let Some(f) = it.family {
            keys.push(format!("f:{f}"));
        }
        if let Some(k) = it.l2a_key {
            keys.push(format!("k:{k}"));
        }
        for k in keys {
            match first.get(&k) {
                Some(other) => g.union(it.name, other),
                None => {
                    first.insert(k, it.name);
                }
            }
        }
    }
    g.assignment()
}

/// Split of a group: SHA-256 of `seed` and the group id, reduced mod 100;
/// 0..80 train, 80..90 validation, 90..100 test. Every member of a group gets
/// the same split; the assignment depends on nothing else.
pub fn split_of(seed: &str, group: &str) -> &'static str {
    let d = crate::domain::accounting::sha256_hex(format!("split/v1\u{0}{seed}\u{0}{group}").as_bytes());
    let v = u64::from_str_radix(&d[..8], 16).unwrap_or(0) % 100;
    match v {
        0..=79 => "train",
        80..=89 => "validation",
        _ => "test",
    }
}

/// Inputs of the admission decision for one task record.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct AdmissionFacts {
    pub relationship_state: String,
    pub task_target_checked: bool,
    pub provenance_complete: bool,
    pub license_allowed: bool,
    pub axioms_standard: bool,
    pub environment_bound: bool,
    pub split_assigned: bool,
    pub leakage_free: bool,
    pub dependencies_available: bool,
    pub evidence_fresh: bool,
    pub revoked: bool,
}

/// Whether a failure log establishes an obstruction row's operation and
/// category. Closed table: each category names the Lean (or closure tool)
/// diagnostic that shows it; any other category is not established. The
/// operation `build M` must name the module, by its last component, in the
/// log. Returns the reason when not established.
pub fn obstruction_established(operation: &str, category: &str, log: &str) -> Result<(), &'static str> {
    let module = operation.strip_prefix("build ").ok_or("operation is not `build <module>`")?;
    let last = module.rsplit_once('.').map_or(module, |(_, l)| l);
    // `Aleph.«0.2.4.0.13.Name»`: the guillemet-quoted last component
    let last = match (module.find('«'), module.rfind('»')) {
        (Some(i), Some(j)) if i < j => &module[i + '«'.len_utf8()..j],
        _ => last,
    };
    if last.is_empty() || !log.contains(last) {
        return Err("log does not name the operation's module");
    }
    let lower = log.to_lowercase();
    let shows = match category {
        "missing-module" => lower.contains("unknown module prefix") || lower.contains("unknown module") || (lower.contains("object file") && lower.contains("does not exist")),
        "missing-module:transitive" => lower.contains(" missing ["),
        "missing-import" => lower.contains("unknown namespace") || lower.contains("unknown identifier") || lower.contains("` is unknown"),
        "elaboration-failure:statement-drift" | "type-mismatch" => lower.contains("type mismatch"),
        _ => return Err("category has no diagnostic rule"),
    };
    if shows {
        Ok(())
    } else {
        Err("log does not show the category's diagnostic")
    }
}

/// Admission state and the checks that failed (empty when eligible).
/// `REVOKED` wins; a relationship not verified is `QUARANTINED` with its
/// reason; a verified one with any failed check is `QUARANTINED` too.
pub fn admit(f: &AdmissionFacts) -> (&'static str, Vec<&'static str>) {
    if f.revoked {
        return (state::REVOKED, vec!["revoked"]);
    }
    let mut failed = Vec::new();
    if f.relationship_state != state::VERIFIED_RELATIONSHIP {
        failed.push("relationship-not-verified");
    }
    for (ok, why) in [
        (f.task_target_checked, "task-target-not-checked"),
        (f.provenance_complete, "provenance-incomplete"),
        (f.license_allowed, "license-not-allowed"),
        (f.axioms_standard, "axiom-policy"),
        (f.environment_bound, "environment-not-bound"),
        (f.split_assigned, "no-split"),
        (f.leakage_free, "split-leakage"),
        (f.dependencies_available, "dependencies-unavailable"),
        (f.evidence_fresh, "evidence-stale"),
    ] {
        if !ok {
            failed.push(why);
        }
    }
    if failed.is_empty() {
        (state::TRAINING_ELIGIBLE, failed)
    } else {
        (state::QUARANTINED, failed)
    }
}

/// Edges a representative-based family needs versus all pairs: `n - 1` and
/// `n (n - 1) / 2`.
pub fn family_edge_counts(n: usize) -> (usize, usize) {
    (n.saturating_sub(1), n * n.saturating_sub(1) / 2)
}

/// Standard axioms of the admission policy.
pub const STANDARD_AXIOMS: [&str; 3] = ["Classical.choice", "Quot.sound", "propext"];

pub fn axioms_standard(axioms: &[String]) -> bool {
    axioms.iter().all(|a| STANDARD_AXIOMS.contains(&a.as_str()))
}

#[cfg(test)]
mod tests {
    #[test]
    fn obstruction_category_must_be_shown_by_the_log() {
        let log = "0.2.4.0.21.TransportObstruction.lean:21:5: error: unknown namespace `OmegaCore`";
        let op = "build Aleph.«0.2.4.0.21.TransportObstruction»";
        assert_eq!(obstruction_established(op, "missing-import", log), Ok(()));
        assert!(obstruction_established(op, "type-mismatch", log).is_err(), "relabelled row");
        assert!(obstruction_established(op, "made-up", log).is_err(), "unknown category");
        assert!(obstruction_established("build Aleph.«0.2.4.0.22.Other»", "missing-import", log).is_err(), "another module's log");
        assert!(obstruction_established("run X", "missing-import", log).is_err());
    }

    use super::*;

    #[test]
    fn verdicts_map_to_relations() {
        assert_eq!(relation_of("kernel-definitional", true, true).0, relation::DEFINITIONALLY_EQUIVALENT_TYPE);
        assert_eq!(relation_of("kernel-definitional", true, false).0, relation::STRUCTURAL_CANDIDATE, "unbound never verifies");
        assert_eq!(relation_of("not-replayed", false, true).1, state::VERIFICATION_PENDING);
        assert_eq!(relation_of("kernel-definitional", false, true).0, relation::UNRESOLVED);
        assert_eq!(relation_of("verified-separating-counterexample", false, true).0, relation::REFUTED_RELATIONSHIP);
    }

    #[test]
    fn leakage_groups_join_families_statements_and_keys() {
        let items = [
            LeakKeys { name: "a", family: Some("F"), type_sha256: "t1", l2a_key: None },
            LeakKeys { name: "b", family: Some("F"), type_sha256: "t2", l2a_key: None },
            LeakKeys { name: "c", family: None, type_sha256: "t2", l2a_key: None }, // same statement as b
            LeakKeys { name: "d", family: None, type_sha256: "t3", l2a_key: Some("k") },
            LeakKeys { name: "e", family: None, type_sha256: "t4", l2a_key: Some("k") }, // same normal form as d
            LeakKeys { name: "z", family: None, type_sha256: "t9", l2a_key: None },
        ];
        let g = leakage_groups(&items);
        assert_eq!(g["a"], "a");
        assert_eq!(g["c"], "a");
        assert_eq!(g["e"], "d");
        assert_eq!(g["z"], "z");
        // split depends on the group only
        assert_eq!(split_of("s", &g["a"]), split_of("s", &g["c"]));
    }

    #[test]
    fn split_is_deterministic_and_roughly_proportional() {
        let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
        for i in 0..2000 {
            *counts.entry(split_of("seed", &format!("g{i}"))).or_default() += 1;
        }
        assert!(counts["train"] > 1500 && counts["validation"] > 120 && counts["test"] > 120, "{counts:?}");
        assert_eq!(split_of("seed", "g7"), split_of("seed", "g7"));
    }

    #[test]
    fn admission_needs_every_check() {
        let ok = AdmissionFacts {
            relationship_state: state::VERIFIED_RELATIONSHIP.into(),
            task_target_checked: true,
            provenance_complete: true,
            license_allowed: true,
            axioms_standard: true,
            environment_bound: true,
            split_assigned: true,
            leakage_free: true,
            dependencies_available: true,
            evidence_fresh: true,
            revoked: false,
        };
        assert_eq!(admit(&ok), (state::TRAINING_ELIGIBLE, vec![]));
        let mut f = ok.clone();
        f.relationship_state = state::VERIFICATION_PENDING.into();
        assert_eq!(admit(&f).0, state::QUARANTINED);
        let mut f = ok.clone();
        f.license_allowed = false;
        assert_eq!(admit(&f), (state::QUARANTINED, vec!["license-not-allowed"]));
        let mut f = ok.clone();
        f.evidence_fresh = false;
        f.revoked = true;
        assert_eq!(admit(&f).0, state::REVOKED);
        // every single failed check quarantines
        for k in 0..9 {
            let mut f = ok.clone();
            match k {
                0 => f.task_target_checked = false,
                1 => f.provenance_complete = false,
                2 => f.license_allowed = false,
                3 => f.axioms_standard = false,
                4 => f.environment_bound = false,
                5 => f.split_assigned = false,
                6 => f.leakage_free = false,
                7 => f.dependencies_available = false,
                _ => f.evidence_fresh = false,
            }
            assert_eq!(admit(&f).0, state::QUARANTINED, "check {k}");
        }
    }

    #[test]
    fn family_edges() {
        assert_eq!(family_edge_counts(5), (4, 10));
        assert_eq!(family_edge_counts(1), (0, 0));
        assert!(axioms_standard(&["propext".into()]) && !axioms_standard(&["sorryAx".into()]));
    }
}
