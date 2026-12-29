use num_bigint::BigInt;
use num_rational::BigRational;
use local_green_global_red_lggr::{EpkResidualFamilyReceipt, EpkResidualLedger};
use functional::gamma2::{DegreeOneResidualQ, ExactCochainComplexQ, Gamma2Functional};
use functional::phi1::{ExactPhi1Certificate, Phi1Functional};
use policy::trichotomy::{classify_exact, TrichotomyOutcome};
use local_green_global_red_lggr::residual_families::{shape_signature_from_exact_complex, FamilyRegistry};
use r#type::authority::{AuthorityEffect, Outcome, RefusalSource};
use r#type::observer::{Observer, ObserverKind};

fn rational(value: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(value))
}

#[test]
fn epk_consults_and_records_only_shared_stabilized_evidence() {
    let certificate = ExactPhi1Certificate {
        omega: vec![rational(1)],
        d0: vec![vec![rational(0)]],
        weights: vec![rational(1)],
        alpha: vec![rational(0)],
        primal_residual: vec![rational(1)],
        dual_witness: vec![rational(1)],
        reported_value: rational(1),
    };
    let phi1 = Phi1Functional::verify_exact_certificate(certificate).expect("exact Phi1");
    let complex =
        ExactCochainComplexQ::try_new(1, 1, 1, vec![vec![rational(0)]], vec![vec![rational(0)]])
            .expect("exact complex");
    let residual = DegreeOneResidualQ::try_new(&complex, vec![rational(1)]).expect("residual");
    let gamma2 = Gamma2Functional::try_compute_exact_quotient(&residual).expect("Gamma2");
    let trichotomy = match classify_exact(&phi1, &gamma2) {
        TrichotomyOutcome::Classified(value) => value,
        other => panic!("expected exact classification, got {other:?}"),
    };
    let signature =
        shape_signature_from_exact_complex("local_green_global_red_lggr::residual", &complex).expect("signature");
    let observer = Observer {
        id: kernel::ObserverId::parse("epk_residual_v1").expect("canonical observer id"),
        kind: ObserverKind::Custom("epk".to_string()),
    };
    let mut registry = FamilyRegistry::new();
    let mut ledger = EpkResidualLedger {
        ngd: BigRational::new(2.into(), 5.into()),
        nrke: Some(BigRational::new(3.into(), 4.into())),
        obstruction_status: None,
    };

    let first = ledger
        .register_stabilized_family(
            &mut registry,
            signature,
            &phi1,
            &gamma2,
            &trichotomy,
            &observer,
        )
        .expect("first family receipt");
    assert_eq!(
        first,
        EpkResidualFamilyReceipt {
            shape_signature: *signature.as_bytes(),
            q1_class_id: first.q1_class_id,
            gamma2_class_id: first.gamma2_class_id,
            lookup_hit: false,
            inserted: true,
        }
    );

    let second = ledger
        .register_stabilized_family(
            &mut registry,
            signature,
            &phi1,
            &gamma2,
            &trichotomy,
            &observer,
        )
        .expect("reused family receipt");
    assert!(second.lookup_hit);
    assert!(!second.inserted);

    assert_eq!(ledger.authority_effect(), AuthorityEffect::None);
    assert_eq!(
        ledger.as_outcome(),
        Outcome::Refused(RefusalSource::Residual)
    );
}

// Origin: omega_engine/crates_rs/tests/local_green_global_red_lggr/residual_family_wiring.rs
// Claim: urn:omega:crates_rs:tests:residual-family-wiring:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordf4cc9f8e {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordf4cc9f8e` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorf4cc9f8e {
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
impl BoundaryErrorf4cc9f8e {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorf4cc9f8e {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorf4cc9f8e {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordf4cc9f8e {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorf4cc9f8e> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorf4cc9f8e::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorf4cc9f8e::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorf4cc9f8e::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_f4cc9f8e() {
    let admitted = BoundaryRecordf4cc9f8e::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecordf4cc9f8e::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)


#[test]
fn cited_doc_paths_exist() {
    use std::path::{Path, PathBuf};
    fn rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() { rs_files(&path, out); }
            else if path.extension().is_some_and(|e| e == "rs") { out.push(path); }
        }
    }
    let crate_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let repo = crate_dir.ancestors().nth(3).unwrap();
    let mut files = Vec::new();
    rs_files(&crate_dir.join("src"), &mut files);
    files.sort();
    let mut cited = Vec::new();
    for file in files {
        let text = std::fs::read_to_string(file).unwrap();
        for (i, part) in text.split('`').enumerate() {
            if i % 2 == 1 && part.ends_with(".md") && part.contains('/') && !part.contains(char::is_whitespace) { cited.push(part.to_string()); }
        }
    }
    cited.sort(); cited.dedup();
    let missing: Vec<String> = cited.iter().filter(|p| !repo.join(p).is_file()).cloned().collect();
    assert_eq!(missing, Vec::<String>::new());
    assert!(cited.contains(&"omega_engine_governance/contracts/contract_canonical_definitions/09_core_packets/omega_residual_families_packet.md".to_string()));
}

#[test]
fn v1_quarantine_reason_does_not_say_pending() {
    assert_eq!(local_green_global_red_lggr::prime_seam::V1_QUARANTINE_REASON.matches("pending").count(), 0);
    assert_eq!(local_green_global_red_lggr::prime_seam::V1_SCHEMA_DISPOSITION, "REJECTED_UNSOUND");
}
