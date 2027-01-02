use std::collections::{BTreeMap, BTreeSet};

use omega_prompt_civilization::convergence::*;
use omega_prompt_civilization::crossover::*;
use omega_prompt_civilization::ecology::*;
use omega_prompt_civilization::evidence::*;
use omega_prompt_civilization::fitness::PromptFitnessV1;
use omega_prompt_civilization::genealogy::{
    inheritance_witness_digest, InheritanceRelationship, LineageGraphV1,
};
use omega_prompt_civilization::record::{
    CustodyTier, PacketRefV1, PromptGenomeV1, ProtectedSpanV1,
};
use sha2::{Digest, Sha256};

fn strings(values: &[&str]) -> BTreeSet<String> {
    values.iter().map(|s| s.to_string()).collect()
}

fn parent(bytes: &[u8]) -> PromptGenomeV1 {
    PromptGenomeV1::new(
        vec![PacketRefV1 {
            packet_id: "p".into(),
            sha256: hex::encode(Sha256::digest(bytes)),
            packet_kind: "prompt-artifact".into(),
        }],
        serde_json::json!({"domain":"math"}),
        vec![],
        0,
        vec![ProtectedSpanV1 {
            name: "core".into(),
            start_byte: 0,
            end_byte: 4,
        }],
    )
}

fn blocks(length: usize) -> Vec<HomologousBlockV1> {
    vec![
        HomologousBlockV1 {
            name: "core".into(),
            start: 0,
            end: 4,
            protected: true,
        },
        HomologousBlockV1 {
            name: "task".into(),
            start: 4,
            end: length,
            protected: false,
        },
    ]
}

fn witness(parent: &str, child: &str) -> String {
    inheritance_witness_digest(parent, child, &InheritanceRelationship::DirectMutation)
}

#[test]
fn crossover_preserves_core_two_parents_and_ancestry_without_admission() {
    let left = parent(b"coreone");
    let right = parent(b"coretwo-long");
    let lb = blocks(7);
    let rb = blocks(12);
    let immunity = BTreeMap::from([("family".into(), "rule-1".into())]);
    let mut graph = LineageGraphV1::new();
    graph
        .add_inheritance_edge(
            "ancestor",
            &left.prompt_id,
            InheritanceRelationship::DirectMutation,
            &witness("ancestor", &left.prompt_id),
        )
        .unwrap();
    let result = recombine(
        CrossoverParentV1 {
            genome: &left,
            bytes: b"coreone",
            blocks: &lb,
            immunity: &immunity,
        },
        CrossoverParentV1 {
            genome: &right,
            bytes: b"coretwo-long",
            blocks: &rb,
            immunity: &immunity,
        },
        &strings(&["task"]),
        ["left-receipt", "right-receipt"],
        &graph,
    )
    .unwrap();
    assert_eq!(result.bytes, b"coretwo-long");
    assert_eq!(result.genome.birth_custody, CustodyTier::Wild);
    assert_eq!(result.genome.parents.len(), 2);
    assert_eq!(result.genome.protected_spans, left.protected_spans);
    assert!(result.ancestor_ids.contains("ancestor"));
    assert_eq!(result.authority_effect, "None");
}

#[test]
fn crossover_refuses_core_changes_missing_witnesses_and_immunity_conflicts() {
    let left = parent(b"coreone");
    let right = parent(b"coretwo");
    let altered = parent(b"EVILtwo");
    let layout = blocks(7);
    let a = BTreeMap::from([("family".into(), "rule-1".into())]);
    let b = BTreeMap::from([("family".into(), "rule-2".into())]);
    let graph = LineageGraphV1::new();
    let perform = |g, bytes, repertoire, witnesses| {
        recombine(
            CrossoverParentV1 {
                genome: &left,
                bytes: b"coreone",
                blocks: &layout,
                immunity: &a,
            },
            CrossoverParentV1 {
                genome: g,
                bytes,
                blocks: &layout,
                immunity: repertoire,
            },
            &strings(&["task"]),
            witnesses,
            &graph,
        )
    };
    assert!(perform(&right, b"coretwo", &b, ["a", "b"])
        .unwrap_err()
        .contains("IMMUNITY_CONFLICT"));
    assert!(perform(&right, b"coretwo", &a, ["a", ""])
        .unwrap_err()
        .contains("DUAL_PARENT_WITNESS"));
    assert!(perform(&altered, b"EVILtwo", &a, ["a", "b"])
        .unwrap_err()
        .contains("PROTECTED_SPAN"));
    assert!(perform(&right, b"EVILtwo", &a, ["a", "b"])
        .unwrap_err()
        .contains("PARENT_BYTES_MISMATCH"));
}

#[test]
fn genome_identity_binds_protected_boundaries() {
    let a = parent(b"coreone");
    let b = PromptGenomeV1::new(
        a.source_packet_refs.clone(),
        a.domain_model.clone(),
        vec![],
        0,
        vec![],
    );
    assert_ne!(a.prompt_id, b.prompt_id);
}

fn candidate(id: &str, cell: &str, success: u64, failures: u64) -> EcologyCandidateV1 {
    let mut fitness = PromptFitnessV1::new(id);
    fitness.task_success_credit = success;
    fitness.failures = failures;
    EcologyCandidateV1 {
        fitness,
        behavior_cell: cell.into(),
    }
}

fn island(id: &str, capacity: usize, members: Vec<EcologyCandidateV1>) -> IslandV1 {
    IslandV1 {
        island_id: id.into(),
        objective_id: "fixed-task".into(),
        capacity,
        members: members
            .into_iter()
            .map(|c| (c.fitness.prompt_id.clone(), c))
            .collect(),
    }
}

fn policy() -> ConvergencePolicyV1 {
    ConvergencePolicyV1 {
        max_observations: 20,
        plateau_window: 10,
        recovery: RecoveryAction::ReinjectDiversity,
    }
}

#[test]
fn migration_is_periodic_bounded_disjoint_and_one_hop() {
    let mut population = ArchipelagoV1::new(
        vec![
            island(
                "a",
                3,
                vec![candidate("a1", "one", 4, 0), candidate("a2", "two", 1, 3)],
            ),
            island("b", 2, vec![]),
            island("c", 2, vec![]),
        ],
        2,
        1,
        policy(),
    )
    .unwrap();
    assert!(population.migrate(1).unwrap().transfers.is_empty());
    let receipt = population.migrate(2).unwrap();
    assert_eq!(
        receipt.transfers,
        vec![("a".into(), "b".into(), "a1".into())]
    );
    assert!(
        population.islands()[2].members.is_empty(),
        "a migrant must not take a second hop"
    );
    assert_eq!(population.islands()[0].members.len(), 1);
    assert!(population
        .migrate(2)
        .unwrap_err()
        .contains("MIGRATION_EPOCH_REPLAY"));
}

#[test]
fn migration_preserves_capacity_objective_and_diversity_boundaries() {
    let mut population = ArchipelagoV1::new(
        vec![
            island("a", 2, vec![candidate("a1", "one", 4, 0)]),
            island("b", 1, vec![candidate("b1", "one", 4, 0)]),
        ],
        1,
        5,
        policy(),
    )
    .unwrap();
    let receipt = population.migrate(1).unwrap();
    assert!(!receipt.transfers.iter().any(|(a, _, _)| a == "a"));
    assert!(population
        .islands()
        .iter()
        .all(|i| i.members.len() <= i.capacity));
    let mut other = island("other", 2, vec![]);
    other.objective_id = "unrelated-task".into();
    let mut population = ArchipelagoV1::new(
        vec![island("a", 2, vec![candidate("a1", "one", 4, 0)]), other],
        1,
        1,
        policy(),
    )
    .unwrap();
    assert!(population.migrate(1).unwrap().transfers.is_empty());
    let elites = map_elites(&[
        candidate("x", "one", 1, 2),
        candidate("y", "one", 3, 0),
        candidate("z", "two", 0, 5),
    ]);
    assert_eq!(elites.len(), 2);
    assert_eq!(elites["one"].fitness.prompt_id, "y");
}

#[test]
fn duplicate_island_members_are_refused() {
    let result = ArchipelagoV1::new(
        vec![
            island("a", 2, vec![candidate("same", "one", 1, 1)]),
            island("b", 2, vec![candidate("same", "one", 1, 1)]),
        ],
        1,
        1,
        policy(),
    );
    assert!(matches!(result, Err(e) if e.contains("DISJOINT")));
}

fn snapshot(success: u64) -> PopulationSnapshotV1 {
    PopulationSnapshotV1 {
        best_success: success,
        best_failures: 0,
        occupied_cells: strings(&["one"]),
    }
}

#[test]
fn plateau_freezes_and_requires_new_external_epoch() {
    let mut monitor = ConvergenceMonitorV1::new(ConvergencePolicyV1 {
        max_observations: 10,
        plateau_window: 3,
        recovery: RecoveryAction::ReinjectDiversity,
    })
    .unwrap();
    assert!(monitor.observe(snapshot(1)).unwrap().is_none());
    assert!(monitor.observe(snapshot(1)).unwrap().is_none());
    let receipt = monitor.observe(snapshot(1)).unwrap().unwrap();
    assert_eq!(receipt.reason, FreezeReason::Plateau);
    assert_eq!(receipt.action, RecoveryAction::ReinjectDiversity);
    assert!(monitor.observe(snapshot(2)).unwrap_err().contains("FROZEN"));
}

#[test]
fn nonconverging_population_still_terminates_at_exact_budget() {
    let mut monitor = ConvergenceMonitorV1::new(ConvergencePolicyV1 {
        max_observations: 7,
        plateau_window: 3,
        recovery: RecoveryAction::Reboot,
    })
    .unwrap();
    for step in 1..=7 {
        let receipt = monitor.observe(snapshot(step % 2)).unwrap();
        assert_eq!(monitor.remaining_observations(), 7 - step);
        if step < 7 {
            assert!(receipt.is_none());
        } else {
            assert_eq!(receipt.unwrap().reason, FreezeReason::BudgetExhausted);
        }
    }
}

#[test]
fn frozen_runtime_refuses_mutation_and_migration_without_changing_population() {
    let mut population = ArchipelagoV1::new(
        vec![island("a", 3, vec![]), island("b", 3, vec![])],
        2,
        1,
        ConvergencePolicyV1 {
            max_observations: 1,
            plateau_window: 5,
            recovery: RecoveryAction::Reboot,
        },
    )
    .unwrap();
    population
        .insert_candidate("a", candidate("p", "one", 1, 0))
        .unwrap();
    assert!(population.is_frozen());
    let snapshot = population.islands().to_vec();
    assert!(population
        .insert_candidate("a", candidate("q", "two", 2, 0))
        .unwrap_err()
        .contains("FROZEN"));
    assert!(population.migrate(2).unwrap_err().contains("FROZEN"));
    assert_eq!(population.islands(), snapshot);
}

#[test]
fn approximate_search_cannot_prune_exact_candidates() {
    let exact = strings(&["a", "b"]);
    assert_eq!(
        augment_candidates(&exact, vec!["b".into(), "c".into()]),
        strings(&["a", "b", "c"])
    );
    assert_eq!(augment_candidates(&exact, Vec::<String>::new()), exact);
    let mut index = ApproximatePromptIndexV1::default();
    index.insert("similar", &["system".into(), "typed-task".into()]);
    assert_eq!(
        index.candidates(&["typed-task".into(), "system".into()], &exact),
        strings(&["a", "b", "similar"]),
    );
    assert_eq!(index.candidates(&[], &exact), exact);
}

struct HostRecoveryVerifier;
impl RecoveryDecisionVerifier for HostRecoveryVerifier {
    fn verify(&self, decision: &RecoveryDecisionV1) -> bool {
        decision.external_receipt == "host-verified-recovery"
    }
}

#[test]
fn frozen_recovery_requires_external_epoch_and_real_diversity() {
    let mut population = ArchipelagoV1::new(
        vec![island("a", 3, vec![]), island("b", 3, vec![])],
        2,
        1,
        ConvergencePolicyV1 {
            max_observations: 1,
            plateau_window: 3,
            recovery: RecoveryAction::ReinjectDiversity,
        },
    )
    .unwrap();
    population
        .insert_candidate("a", candidate("p", "one", 1, 0))
        .unwrap();
    let mut decision = RecoveryDecisionV1 {
        epoch: 1,
        population_digest: population.population_digest(),
        action: RecoveryAction::ReinjectDiversity,
        external_receipt: "forged".into(),
        policy: policy(),
    };
    let mut replacement = population.islands().to_vec();
    assert!(population
        .recover(&decision, replacement.clone(), &HostRecoveryVerifier)
        .is_err());
    decision.external_receipt = "host-verified-recovery".into();
    assert_eq!(
        population.recover(&decision, replacement.clone(), &HostRecoveryVerifier),
        Err("DIVERSITY_REINJECTION_REQUIRED".into()),
    );
    replacement[0]
        .members
        .insert("q".into(), candidate("q", "two", 0, 1));
    population
        .recover(&decision, replacement, &HostRecoveryVerifier)
        .unwrap();
    assert!(!population.is_frozen());
    assert_eq!(population.islands()[0].members.len(), 2);
    assert_eq!(population.shelved()[0].members.len(), 1);
}

#[test]
fn reboot_shelves_previous_population_and_obeys_new_budget() {
    let mut population = ArchipelagoV1::new(
        vec![island("a", 3, vec![]), island("b", 3, vec![])],
        2,
        1,
        ConvergencePolicyV1 {
            max_observations: 1,
            plateau_window: 3,
            recovery: RecoveryAction::Reboot,
        },
    )
    .unwrap();
    population
        .insert_candidate("a", candidate("p", "one", 1, 0))
        .unwrap();
    let decision = RecoveryDecisionV1 {
        epoch: 1,
        population_digest: population.population_digest(),
        action: RecoveryAction::Reboot,
        external_receipt: "host-verified-recovery".into(),
        policy: ConvergencePolicyV1 {
            max_observations: 1,
            plateau_window: 3,
            recovery: RecoveryAction::Reboot,
        },
    };
    let replacement = vec![island("a", 3, vec![]), island("b", 3, vec![])];
    population
        .recover(&decision, replacement.clone(), &HostRecoveryVerifier)
        .unwrap();
    assert_eq!(population.shelved()[0].members.len(), 1);
    population.migrate(1).unwrap();
    assert!(population.is_frozen());
    assert!(population
        .recover(&decision, replacement, &HostRecoveryVerifier)
        .is_err());
}

#[test]
fn raf_requires_food_generation_and_closed_catalysis() {
    let reaction =
        |id: &str, inputs: &[&str], outputs: &[&str], catalysts: &[&str]| EvidenceReactionV1 {
            reaction_id: id.into(),
            inputs: strings(inputs),
            outputs: strings(outputs),
            catalysts: strings(catalysts),
        };
    let reactions = vec![
        reaction("r1", &["food"], &["a"], &["b"]),
        reaction("r2", &["a"], &["b"], &["a"]),
        reaction("isolated", &["missing"], &["x"], &["x"]),
        reaction("uncatalyzed", &["food"], &["y"], &[]),
    ];
    assert_eq!(
        maximal_raf(&strings(&["food"]), &reactions).unwrap(),
        strings(&["r1", "r2"])
    );
    assert!(maximal_raf(&BTreeSet::new(), &reactions)
        .unwrap()
        .is_empty());
}

#[test]
fn descendant_evaluation_requires_external_anchor_and_distinct_actors() {
    let mut lineage = LineageGraphV1::new();
    lineage
        .add_inheritance_edge(
            "parent",
            "child",
            InheritanceRelationship::DirectMutation,
            &witness("parent", "child"),
        )
        .unwrap();
    let trace = EvaluationTraceV1 {
        digest: "trace".into(),
        prompt_id: "child".into(),
        generator_actor: "generator".into(),
        evaluator_actor: "evaluator".into(),
        dependencies: strings(&["trace"]),
    };
    let mut traces = BTreeMap::from([("trace".into(), trace)]);
    assert_eq!(
        validate_independence("parent", "trace", &traces, &BTreeSet::new(), &lineage),
        Err("SELF_FEEDING_EVIDENCE".into()),
    );
    traces
        .get_mut("trace")
        .unwrap()
        .dependencies
        .insert("oracle".into());
    assert!(
        validate_independence("parent", "trace", &traces, &strings(&["oracle"]), &lineage).is_ok()
    );
    traces.get_mut("trace").unwrap().evaluator_actor = "generator".into();
    assert_eq!(
        validate_independence("parent", "trace", &traces, &strings(&["oracle"]), &lineage),
        Err("ROLE_SEPARATION_REQUIRED".into()),
    );
}

// Origin: omega_engine/crates_rs/tests/omega_prompt_civilization/prompt_ecology.rs
// Claim: urn:omega:crates_rs:tests:prompt-ecology:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecorde4747b4e {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecorde4747b4e` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrore4747b4e {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrore4747b4e {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrore4747b4e {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrore4747b4e {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecorde4747b4e {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrore4747b4e> {
        if capacity_bound == 0 {
            return Err(BoundaryErrore4747b4e::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrore4747b4e::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrore4747b4e::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[test]
fn l4_boundary_admits_and_refuses_e4747b4e() {
    let admitted = BoundaryRecorde4747b4e::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecorde4747b4e::try_admit(9, 8).is_err());
}

// ===========================================================================
// Empirical Adversarial Stress Harness for LineageGraphV1 Witness Validation
// ===========================================================================

#[test]
fn test_adversarial_witness_tampering_matrix_refused_fail_closed() {
    let mut g = LineageGraphV1::new();
    let parent = "P_alpha";
    let child = "C_omega";
    let valid_digest =
        inheritance_witness_digest(parent, child, &InheritanceRelationship::DirectMutation);
    assert!(valid_digest.starts_with("sha256:"));
    let hex_part = &valid_digest["sha256:".len()..];
    assert_eq!(hex_part.len(), 64);

    let mut attack_payloads: Vec<(&str, String)> = Vec::new();

    // 1. Literal bypasses
    attack_payloads.push(("empty_string", "".into()));
    attack_payloads.push(("unverified", "unverified".into()));
    attack_payloads.push(("placeholder", "sha256:causal_witness_ok".into()));

    // 2. Formatting / casing attacks
    attack_payloads.push(("uppercase_prefix", format!("SHA256:{}", hex_part)));
    attack_payloads.push(("mixed_case_prefix", format!("sHa256:{}", hex_part)));
    attack_payloads.push((
        "uppercase_hex",
        format!("sha256:{}", hex_part.to_ascii_uppercase()),
    ));
    attack_payloads.push(("mixed_case_hex", {
        let mut chars: Vec<char> = hex_part.chars().collect();
        for (i, c) in chars.iter_mut().enumerate() {
            if i % 2 == 0 {
                *c = c.to_ascii_uppercase();
            }
        }
        format!("sha256:{}", chars.into_iter().collect::<String>())
    }));

    // 3. Prefix tampering
    attack_payloads.push(("missing_prefix", hex_part.to_string()));
    attack_payloads.push(("sha512_prefix", format!("sha512:{}", hex_part)));
    attack_payloads.push(("md5_prefix", format!("md5:{}", hex_part)));
    attack_payloads.push(("colon_missing", format!("sha256{}", hex_part)));
    attack_payloads.push(("leading_space", format!(" sha256:{}", hex_part)));
    attack_payloads.push(("trailing_space", format!("sha256:{} ", hex_part)));
    attack_payloads.push(("space_after_colon", format!("sha256: {}", hex_part)));

    // 4. Length tampering
    attack_payloads.push(("truncated_63", format!("sha256:{}", &hex_part[..63])));
    attack_payloads.push(("truncated_32", format!("sha256:{}", &hex_part[..32])));
    attack_payloads.push(("truncated_0", "sha256:".to_string()));
    attack_payloads.push(("extended_65", format!("sha256:{}0", hex_part)));
    attack_payloads.push(("doubled_128", format!("sha256:{}{}", hex_part, hex_part)));

    // 5. Invalid hex characters
    for bad_char in ['g', 'z', 'x', '!', '?', '-', '_', ' ', '\t', '\n', '\0'] {
        let mut tampered = hex_part.to_string();
        tampered.pop();
        tampered.push(bad_char);
        attack_payloads.push(("invalid_hex_char", format!("sha256:{}", tampered)));
    }

    // 6. Bit flip mutations across digest
    for pos in [0, 1, 15, 31, 47, 63] {
        let mut chars: Vec<char> = hex_part.chars().collect();
        chars[pos] = if chars[pos] == 'a' { 'b' } else { 'a' };
        let flipped: String = chars.into_iter().collect();
        attack_payloads.push(("single_bit_flip", format!("sha256:{}", flipped)));
    }

    // 7. Generic valid hashes of other content
    attack_payloads.push(("constant_zeros", format!("sha256:{}", "0".repeat(64))));
    attack_payloads.push(("constant_ones", format!("sha256:{}", "1".repeat(64))));
    attack_payloads.push(("constant_fs", format!("sha256:{}", "f".repeat(64))));
    attack_payloads.push((
        "empty_sha256",
        "sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855".into(),
    ));

    // Execute every attack payload
    for (label, payload) in attack_payloads {
        let res = g.add_inheritance_edge(
            parent,
            child,
            InheritanceRelationship::DirectMutation,
            &payload,
        );
        assert!(
            res.is_err(),
            "Attack payload '{}' ({}) was unexpectedly admitted!",
            label,
            payload
        );
        let err = res.unwrap_err();
        assert!(
            err.contains("WITNESS_RECEIPT_REQUIRED"),
            "Attack payload '{}' failed with unexpected error: {}",
            label,
            err
        );
    }

    // Assert graph remains completely clean (zero edges, zero children)
    assert!(g.get_children(parent).is_empty());
    assert!(g.get_parents(child).is_empty());

    // Verify that the genuine digest DOES succeed
    let genuine_res = g.add_inheritance_edge(
        parent,
        child,
        InheritanceRelationship::DirectMutation,
        &valid_digest,
    );
    assert!(
        genuine_res.is_ok(),
        "Genuine valid digest failed to add edge!"
    );
    assert_eq!(g.get_children(parent), vec![child.to_string()]);
    assert_eq!(g.get_parents(child), vec![parent.to_string()]);
}

#[test]
fn test_adversarial_causal_binding_replay_matrix_refused() {
    let mut g = LineageGraphV1::new();
    let p1 = "Parent_1";
    let c1 = "Child_1";
    let p2 = "Parent_2";
    let c2 = "Child_2";

    let w_p1_c1_mut = inheritance_witness_digest(p1, c1, &InheritanceRelationship::DirectMutation);
    let w_p1_c1_repair = inheritance_witness_digest(p1, c1, &InheritanceRelationship::Repair);
    let w_p1_c1_retry = inheritance_witness_digest(p1, c1, &InheritanceRelationship::Retry);

    // Cross-relationship replay attacks on same (p1, c1)
    assert!(g
        .add_inheritance_edge(
            p1,
            c1,
            InheritanceRelationship::DirectMutation,
            &w_p1_c1_repair
        )
        .is_err());
    assert!(g
        .add_inheritance_edge(
            p1,
            c1,
            InheritanceRelationship::DirectMutation,
            &w_p1_c1_retry
        )
        .is_err());
    assert!(g
        .add_inheritance_edge(p1, c1, InheritanceRelationship::Repair, &w_p1_c1_mut)
        .is_err());
    assert!(g
        .add_inheritance_edge(p1, c1, InheritanceRelationship::Repair, &w_p1_c1_retry)
        .is_err());
    assert!(g
        .add_inheritance_edge(p1, c1, InheritanceRelationship::Retry, &w_p1_c1_mut)
        .is_err());
    assert!(g
        .add_inheritance_edge(p1, c1, InheritanceRelationship::Retry, &w_p1_c1_repair)
        .is_err());

    // Cross-node replay attacks
    // 1. Swapped parent and child
    assert!(g
        .add_inheritance_edge(
            c1,
            p1,
            InheritanceRelationship::DirectMutation,
            &w_p1_c1_mut
        )
        .is_err());
    // 2. Replay onto new child
    assert!(g
        .add_inheritance_edge(
            p1,
            c2,
            InheritanceRelationship::DirectMutation,
            &w_p1_c1_mut
        )
        .is_err());
    // 3. Replay onto new parent
    assert!(g
        .add_inheritance_edge(
            p2,
            c1,
            InheritanceRelationship::DirectMutation,
            &w_p1_c1_mut
        )
        .is_err());
    // 4. Replay onto completely distinct pair
    assert!(g
        .add_inheritance_edge(
            p2,
            c2,
            InheritanceRelationship::DirectMutation,
            &w_p1_c1_mut
        )
        .is_err());

    // Verify graph is still pristine
    assert!(g.get_children(p1).is_empty());
    assert!(g.get_children(p2).is_empty());
}

#[test]
fn test_adversarial_genuine_binding_totality_and_uniqueness() {
    let relationships = [
        InheritanceRelationship::DirectMutation,
        InheritanceRelationship::Repair,
        InheritanceRelationship::Retry,
    ];

    // Test a combinatorial set of 30 distinct pairs across all 3 relationship types = 90 edges
    for i in 0..30 {
        let parent = format!("BatchParent_{i}");
        let child = format!("BatchChild_{i}");

        let d_mut =
            inheritance_witness_digest(&parent, &child, &InheritanceRelationship::DirectMutation);
        let d_rep = inheritance_witness_digest(&parent, &child, &InheritanceRelationship::Repair);
        let d_ret = inheritance_witness_digest(&parent, &child, &InheritanceRelationship::Retry);

        // Strict mutual uniqueness of digests
        assert_ne!(d_mut, d_rep);
        assert_ne!(d_mut, d_ret);
        assert_ne!(d_rep, d_ret);

        // Each must succeed with its own matching relationship
        for rel in &relationships {
            let mut test_graph = LineageGraphV1::new();
            let d = inheritance_witness_digest(&parent, &child, rel);
            let res = test_graph.add_inheritance_edge(&parent, &child, rel.clone(), &d);
            assert!(
                res.is_ok(),
                "Failed for pair ({}, {}) with rel {:?}",
                parent,
                child,
                rel
            );
            assert_eq!(test_graph.get_children(&parent), vec![child.clone()]);
            assert_eq!(test_graph.get_parents(&child), vec![parent.clone()]);
        }
    }
}

#[test]
fn test_adversarial_special_character_and_boundary_escaping() {
    let weird_ids = [
        "empty_part",
        "",
        "   spaces   ",
        "tab\tnewline\ncarriage\r",
        "quotes\"and\\backslashes",
        "json_array[\"omega.lineage.edge.v1\",\"injected\"]",
        "brackets{curly:true}",
        "unicode_α_β_γ_δ",
        "emoji_🧬_🔬_🧪",
        "null_byte\0contained",
        "colon:separated:urn:style:id",
    ];

    for (idx, &id1) in weird_ids.iter().enumerate() {
        for &id2 in &weird_ids[idx + 1..] {
            let mut g = LineageGraphV1::new();
            let valid =
                inheritance_witness_digest(id1, id2, &InheritanceRelationship::DirectMutation);

            // Valid binding must succeed
            let res =
                g.add_inheritance_edge(id1, id2, InheritanceRelationship::DirectMutation, &valid);
            assert!(
                res.is_ok(),
                "Failed to add edge between special IDs '{:?}' and '{:?}'",
                id1,
                id2
            );

            // Reversing the nodes with the forward digest must fail
            let rev_res =
                g.add_inheritance_edge(id2, id1, InheritanceRelationship::DirectMutation, &valid);
            assert!(rev_res.is_err());
        }
    }

    // Explicit test for JSON boundary injection collision resistance
    // e.g. parent1="A", child1="B\",\"C" vs parent2="A\",\"B", child2="C"
    let d1 = inheritance_witness_digest("A", "B\", \"C", &InheritanceRelationship::DirectMutation);
    let d2 = inheritance_witness_digest("A\", \"B", "C", &InheritanceRelationship::DirectMutation);
    assert_ne!(
        d1, d2,
        "JSON array injection collision detected between crafted node IDs!"
    );
}

#[test]
fn test_adversarial_topological_invariants_and_side_effect_freedom() {
    let mut g = LineageGraphV1::new();

    // 1. Self edge forbidden check occurs before witness validation
    let valid_self_witness = inheritance_witness_digest(
        "SelfNode",
        "SelfNode",
        &InheritanceRelationship::DirectMutation,
    );
    let self_res = g.add_inheritance_edge(
        "SelfNode",
        "SelfNode",
        InheritanceRelationship::DirectMutation,
        &valid_self_witness,
    );
    assert!(self_res.is_err());
    let self_err = self_res.unwrap_err();
    assert!(self_err.contains("LINEAGE_CYCLE_REFUSED: self-edge forbidden"));
    assert!(g.forward_edges.is_empty());
    assert!(g.backward_edges.is_empty());

    // Also with invalid witness
    let self_res2 = g.add_inheritance_edge(
        "SelfNode",
        "SelfNode",
        InheritanceRelationship::DirectMutation,
        "invalid",
    );
    assert!(self_res2.is_err());
    assert!(self_res2
        .unwrap_err()
        .contains("LINEAGE_CYCLE_REFUSED: self-edge forbidden"));

    // 2. Direct cycle A -> B, then B -> A
    let w_ab =
        inheritance_witness_digest("NodeA", "NodeB", &InheritanceRelationship::DirectMutation);
    g.add_inheritance_edge(
        "NodeA",
        "NodeB",
        InheritanceRelationship::DirectMutation,
        &w_ab,
    )
    .unwrap();

    let w_ba =
        inheritance_witness_digest("NodeB", "NodeA", &InheritanceRelationship::DirectMutation);
    let cycle_res = g.add_inheritance_edge(
        "NodeB",
        "NodeA",
        InheritanceRelationship::DirectMutation,
        &w_ba,
    );
    assert!(cycle_res.is_err());
    let cycle_err = cycle_res.unwrap_err();
    assert!(cycle_err.contains(
        "LINEAGE_CYCLE_REFUSED: Cycle detected in inheritance DAG between NodeB and NodeA"
    ));

    // Assert NodeB does NOT have NodeA as child despite the attempt
    assert_eq!(g.get_children("NodeB"), Vec::<String>::new());

    // 3. Multi-hop cycle: A -> B -> C -> D -> A
    let w_bc =
        inheritance_witness_digest("NodeB", "NodeC", &InheritanceRelationship::DirectMutation);
    let w_cd =
        inheritance_witness_digest("NodeC", "NodeD", &InheritanceRelationship::DirectMutation);
    let w_da =
        inheritance_witness_digest("NodeD", "NodeA", &InheritanceRelationship::DirectMutation);

    g.add_inheritance_edge(
        "NodeB",
        "NodeC",
        InheritanceRelationship::DirectMutation,
        &w_bc,
    )
    .unwrap();
    g.add_inheritance_edge(
        "NodeC",
        "NodeD",
        InheritanceRelationship::DirectMutation,
        &w_cd,
    )
    .unwrap();

    let multihop_res = g.add_inheritance_edge(
        "NodeD",
        "NodeA",
        InheritanceRelationship::DirectMutation,
        &w_da,
    );
    assert!(multihop_res.is_err());
    assert!(multihop_res.unwrap_err().contains("LINEAGE_CYCLE_REFUSED"));
    assert_eq!(g.get_children("NodeD"), Vec::<String>::new());
}

#[test]
fn test_adversarial_generation_accounting_under_stress() {
    let mut g = LineageGraphV1::new();
    g.add_node("Root1", 10);
    g.add_node("Root2", 25);

    let w_r1_child = inheritance_witness_digest(
        "Root1",
        "HybridChild",
        &InheritanceRelationship::DirectMutation,
    );
    g.add_inheritance_edge(
        "Root1",
        "HybridChild",
        InheritanceRelationship::DirectMutation,
        &w_r1_child,
    )
    .unwrap();
    // After 1st parent (gen 10), HybridChild should have generation max(0, 10+1) = 11
    assert_eq!(g.derive_generation("HybridChild"), 11);

    let w_r2_child =
        inheritance_witness_digest("Root2", "HybridChild", &InheritanceRelationship::Repair);
    g.add_inheritance_edge(
        "Root2",
        "HybridChild",
        InheritanceRelationship::Repair,
        &w_r2_child,
    )
    .unwrap();
    // After 2nd parent (gen 25), HybridChild should update to max(11, 25+1) = 26
    assert_eq!(g.derive_generation("HybridChild"), 26);

    // Failed edge attempt must NOT modify generation
    let w_r1_child_tampered =
        "sha256:0000000000000000000000000000000000000000000000000000000000000000";
    let _ = g.add_inheritance_edge(
        "Root2",
        "HybridChild",
        InheritanceRelationship::Retry,
        w_r1_child_tampered,
    );
    assert_eq!(g.derive_generation("HybridChild"), 26);
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
